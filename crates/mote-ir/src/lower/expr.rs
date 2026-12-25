//! Expressions, places and control flow.

use std::sync::Arc;

use mote_base::StableHasher;
use mote_types::body::{
    BinaryOp, Condition, ExprId, ExprKind, Literal, LocalId, LoopId, PatId, Stmt, UnaryOp,
};
use mote_types::{Ty, adt_instance};

use super::ops::Class;
use super::{Diverged, LoopCtx, Lowered, Lowerer, Storage, Val};
use crate::interp::string_object;
use crate::ir::{
    BinOp, BlockId, FaultKind, FieldKind, Global, GlobalId, GlobalKind, IntPred, Op, Type, ValueId,
};

/// A piece of storage an expression names.
pub(crate) enum Place {
    Zst,
    /// A part of a local that is an SSA variable, by the fields to go through.
    Var {
        local: LocalId,
        path: Vec<u32>,
    },
    Mem {
        addr: ValueId,
        ty: Ty,
    },
}

impl Lowerer<'_, '_> {
    pub(crate) fn lower_expr(&mut self, id: ExprId) -> Lowered {
        let value = self.expr_inner(id)?;
        if self.b.current().is_none() {
            return Err(Diverged);
        }
        if self.ty_of(id) == Ty::Never {
            self.b.emit(Op::Unreachable, &[], None);
            return Err(Diverged);
        }
        Ok(value)
    }

    fn expr_inner(&mut self, id: ExprId) -> Lowered {
        let typed = self.typed();
        let expr = typed.typed.expr(id);
        let span = expr.span;
        match &expr.kind {
            ExprKind::Error => mote_base::ice!("an expression with an error reached lowering"),
            ExprKind::Literal(literal) => Ok(self.literal(literal, expr.ty)),
            ExprKind::Local(local) => {
                if self.in_default {
                    mote_base::ice!("a default value names a local");
                }
                Ok(self.read_local(*local))
            }
            ExprKind::Construct {
                variant,
                fields,
                base,
                ..
            } => self.construct(expr.ty, *variant, fields, *base, span),
            ExprKind::Field { base, field } => {
                if self.is_place(*base) {
                    let place = self.lower_place(id)?;
                    Ok(self.read_place(&place))
                } else {
                    let value = self.lower_expr(*base)?;
                    Ok(self.field_of(value, 0, *field, expr.ty))
                }
            }
            ExprKind::Call {
                callee,
                receiver,
                args,
            } => self.lower_call(id, callee, *receiver, args),
            ExprKind::Closure { index } => self.closure_value(id, *index),
            ExprKind::CallValue {
                callee,
                args,
                spread,
            } => self.call_value(id, *callee, args, *spread),
            ExprKind::FnValue(closure) => self.function_of(id, *closure),
            ExprKind::Index { base, index } => {
                let place = if self.is_place(*base) {
                    self.lower_place(id)?
                } else {
                    let base_ty = self.ty_of(*base);
                    let spilled = self.spill(*base)?;
                    self.element_place(&spilled, base_ty, *index, span)?
                };
                Ok(self.read_place(&place))
            }
            ExprKind::Array { elements } => self.array(expr.ty, elements),
            ExprKind::Repeat { value } => self.repeat(expr.ty, *value),
            ExprKind::Len(base) => {
                let (_, length) = self.types.array(self.ty_of(*base)).unwrap_or_else(|| {
                    mote_base::ice!("the length of a value that is not an array")
                });
                if self.is_place(*base) {
                    self.lower_place(*base)?;
                } else {
                    self.lower_expr(*base)?;
                }
                Ok(Some(self.b.iconst(Type::I64, u128::from(length))))
            }
            ExprKind::Unary { op, operand } => self.unary(*op, *operand, expr.ty, span),
            ExprKind::Binary { op, lhs, rhs } => self.binary(id, *op, *lhs, *rhs, span),
            ExprKind::Assign { op, place, value } => {
                self.assign(*op, *place, *value, span)?;
                Ok(None)
            }
            ExprKind::Wrapping { op, lhs, rhs } => self.wrapping(*op, *lhs, *rhs),
            ExprKind::Cast(operand) => {
                let from = self.ty_of(*operand);
                let value = self.lower_expr(*operand)?;
                self.cast(value, from, expr.ty)
            }
            ExprKind::Borrow(inner) => self.borrow(*inner),
            ExprKind::Block { stmts, tail } => self.block(stmts, *tail),
            ExprKind::If {
                conditions,
                then,
                otherwise,
            } => self.if_expr(id, conditions, *then, *otherwise),
            ExprKind::Match {
                scrutinee,
                in_place,
                arms,
            } => self.match_expr(id, *scrutinee, *in_place, arms),
            ExprKind::Loop { id: loop_id, body } => self.loop_expr(id, *loop_id, *body),
            ExprKind::While {
                id: loop_id,
                conditions,
                body,
            } => self.while_expr(*loop_id, conditions, *body),
            ExprKind::ForEach {
                id: loop_id,
                iter,
                init,
                next,
                some,
                body,
                ..
            } => self.for_each(*loop_id, *iter, *init, *next, *some, *body),
            ExprKind::For {
                id: loop_id,
                pat,
                start,
                end,
                inclusive,
                body,
            } => self.for_expr(*loop_id, *pat, *start, *end, *inclusive, *body),
            ExprKind::Break { target, value } => {
                let value = match value {
                    Some(value) => self.lower_expr(*value)?,
                    None => None,
                };
                let Some(exit) = self
                    .loops
                    .iter()
                    .rev()
                    .find(|l| l.id == *target)
                    .map(|l| l.exit)
                else {
                    mote_base::ice!("a break outside its loop");
                };
                let args: Vec<ValueId> = if self.b.f.blocks[exit.index()].params.is_empty() {
                    Vec::new()
                } else {
                    value.into_iter().collect()
                };
                self.b.br(exit, &args);
                Err(Diverged)
            }
            ExprKind::Continue { target } => {
                let Some(cont) = self
                    .loops
                    .iter()
                    .rev()
                    .find(|l| l.id == *target)
                    .map(|l| l.cont)
                else {
                    mote_base::ice!("a continue outside its loop");
                };
                self.b.br(cont, &[]);
                Err(Diverged)
            }
            ExprKind::Intrinsic { which, types } => self.intrinsic(*which, *types, expr.ty, span),
            ExprKind::Const(value) => self.materialize(value, expr.ty, span),
            ExprKind::Comptime { value, .. } => {
                if self.refs.is_some() {
                    self.lower_expr(*value)
                } else {
                    self.computed(id, expr.ty, span)
                }
            }
            ExprKind::Unroll {
                id: loop_id,
                copies,
            } => self.unrolled(*loop_id, copies),
            ExprKind::UnwrappedNull => {
                let loc = self.loc(span);
                let block = self.fault_block(FaultKind::UnwrapNull, loc, &[]);
                self.b.br(block, &[]);
                Err(Diverged)
            }
            ExprKind::Return(value) => {
                let value = match value {
                    Some(value) => self.lower_expr(*value)?,
                    None => None,
                };
                self.b.emit(Op::Ret(value.into_iter().collect()), &[], None);
                Err(Diverged)
            }
        }
    }

    // Values ----------------------------------------------------------------

    fn literal(&mut self, literal: &Literal, ty: Ty) -> Val {
        match literal {
            Literal::Null => None,
            Literal::Bool(b) => Some(self.b.iconst(Type::I8, u128::from(*b))),
            Literal::Char(c) => Some(self.b.iconst(Type::I32, u128::from(u32::from(*c)))),
            Literal::Int(value) => match self.class(ty) {
                Class::Float(t) => Some(self.float_const(t, *value as f64)),
                _ => {
                    let t = self.value_type(ty)?;
                    Some(self.b.iconst(t, *value))
                }
            },
            Literal::Float(bits) => {
                let t = self.value_type(ty)?;
                Some(self.float_const(t, f64::from_bits(*bits)))
            }
            Literal::String(text) => {
                let global = self.string_global(text);
                Some(self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None))
            }
        }
    }

    fn float_const(&mut self, ty: Type, value: f64) -> ValueId {
        let bits = if ty == Type::F32 {
            u64::from((value as f32).to_bits())
        } else {
            value.to_bits()
        };
        self.b.emit1(Op::Fconst(bits), ty, None)
    }

    /// The object of a string literal: a header, the length, the capacity and
    /// the bytes.
    pub(crate) fn string_global(&mut self, text: &Arc<str>) -> GlobalId {
        if let Some(&at) = self.strings.get(text) {
            return GlobalId(at);
        }
        let mut hasher = StableHasher::new();
        hasher.write_bytes(text.as_bytes());
        let hash = hasher.finish();
        let bytes = string_object(text);
        self.b.f.globals.push(Global {
            symbol: format!(".str{:016x}", hash.low64()),
            kind: GlobalKind::StringLiteral,
            align: 16,
            bytes,
        });
        let at = self.b.f.globals.len() as u32 - 1;
        self.strings.insert(Arc::clone(text), at);
        GlobalId(at)
    }

    pub(crate) fn pointer_offset(&mut self, bytes: u64) -> ValueId {
        let ty = self.b.f.pointer_int();
        self.b.iconst(ty, u128::from(bytes))
    }

    /// The length of a `String` and the address of its bytes.
    pub(crate) fn string_parts(&mut self, handle: ValueId) -> (ValueId, ValueId) {
        let offset = self.pointer_offset(16);
        let length_at = self.b.emit1(
            Op::PtrAdd {
                ptr: handle,
                offset,
                inbounds: true,
            },
            Type::Ptr,
            None,
        );
        let length = self.b.emit1(
            Op::Load {
                ptr: length_at,
                align: 8,
            },
            Type::I64,
            None,
        );
        let offset = self.pointer_offset(32);
        let data = self.b.emit1(
            Op::PtrAdd {
                ptr: handle,
                offset,
                inbounds: true,
            },
            Type::Ptr,
            None,
        );
        (length, data)
    }

    /// A `String` seen as a `StrSlice`.
    fn borrow(&mut self, inner: ExprId) -> Lowered {
        let typed = self.typed();
        let Some(slice) = self.types.agg(&mut self.b.f, Ty::StrSlice) else {
            mote_base::ice!("a string slice has no layout");
        };
        let (len, data) =
            if let ExprKind::Literal(Literal::String(text)) = &typed.typed.expr(inner).kind {
                let global = self.string_global(text);
                let base = self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None);
                let offset = self.pointer_offset(32);
                let data = self.b.emit1(
                    Op::PtrAdd {
                        ptr: base,
                        offset,
                        inbounds: true,
                    },
                    Type::Ptr,
                    None,
                );
                (self.b.iconst(Type::I64, text.len() as u128), data)
            } else {
                let handle = self.lower_expr(inner)?;
                let Some(handle) = handle else {
                    mote_base::ice!("a string without a handle");
                };
                self.string_parts(handle)
            };
        let value = self.b.emit1(
            Op::Make {
                agg: slice,
                fields: vec![len, data],
            },
            Type::Agg(slice),
            None,
        );
        Ok(Some(value))
    }

    fn construct(
        &mut self,
        ty: Ty,
        variant: u32,
        fields: &[(u32, ExprId)],
        base: Option<ExprId>,
        span: mote_base::Span,
    ) -> Lowered {
        let Ty::Adt(adt, args) = ty else {
            mote_base::ice!("a construction of {ty:?}");
        };
        let Some(sig) = adt_instance(self.cx, (adt, args)) else {
            mote_base::ice!("a construction of something that is not a struct or enum");
        };
        let count = sig.variants[variant as usize].fields.len();
        let mut values: Vec<Option<Val>> = vec![None; count];
        for &(index, expr) in fields {
            values[index as usize] = Some(self.lower_expr(expr)?);
        }
        if let Some(base) = base {
            let base_value = self.lower_expr(base)?;
            for (index, slot) in values.iter_mut().enumerate() {
                if slot.is_none() {
                    let field_ty = sig.variants[variant as usize].fields[index].ty;
                    *slot = Some(self.field_of(base_value, 0, index as u32, field_ty));
                }
            }
        }
        // A literal without a base takes the defaults of the fields it omits.
        for (index, slot) in values.iter_mut().enumerate() {
            if slot.is_none() {
                let field_ty = sig.variants[variant as usize].fields[index].ty;
                let key = (adt, (args, index as u32));
                *slot = Some(self.field_default(key, field_ty, span)?);
            }
        }
        let Some(agg) = self.types.agg(&mut self.b.f, ty) else {
            return Ok(None);
        };
        let operands: Vec<ValueId> = values.into_iter().flatten().flatten().collect();
        let op = if sig.is_enum {
            Op::VariantMake {
                agg,
                variant,
                fields: operands,
            }
        } else {
            Op::Make {
                agg,
                fields: operands,
            }
        };
        Ok(Some(self.b.emit1(op, Type::Agg(agg), None)))
    }

    fn unary(&mut self, op: UnaryOp, operand: ExprId, ty: Ty, span: mote_base::Span) -> Lowered {
        let typed = self.typed();
        if op == UnaryOp::Negate
            && let ExprKind::Literal(Literal::Int(value)) = &typed.typed.expr(operand).kind
            && let Some(t) = self.value_type(ty)
        {
            return Ok(Some(self.b.iconst(t, 0u128.wrapping_sub(*value))));
        }
        let Some(value) = self.lower_expr(operand)? else {
            mote_base::ice!("an operator on a value without bytes");
        };
        match op {
            UnaryOp::Negate => self.negate(value, ty, span),
            UnaryOp::Not => {
                let one = self.b.iconst(Type::I8, 1);
                Ok(Some(self.b.emit1(
                    Op::Binary(BinOp::Xor, value, one),
                    Type::I8,
                    None,
                )))
            }
            UnaryOp::BitNot => {
                let t = self.b.ty(value);
                Ok(Some(self.b.emit1(
                    Op::Unary(crate::ir::UnOp::Not, value),
                    t,
                    None,
                )))
            }
        }
    }

    fn binary(
        &mut self,
        id: ExprId,
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
        span: mote_base::Span,
    ) -> Lowered {
        if matches!(op, BinaryOp::And | BinaryOp::Or) {
            return self.short_circuit(id);
        }
        let ty = self.ty_of(lhs);
        let a = self.lower_expr(lhs)?;
        let b = self.lower_expr(rhs)?;
        let (Some(a), Some(b)) = (a, b) else {
            mote_base::ice!("an operator on a value without bytes");
        };
        self.operate(op, a, b, ty, span)
    }

    /// An operator on two values; `ty` is the type of the left operand.
    fn operate(
        &mut self,
        op: BinaryOp,
        a: ValueId,
        b: ValueId,
        ty: Ty,
        span: mote_base::Span,
    ) -> Lowered {
        if matches!(op, BinaryOp::ShiftLeft | BinaryOp::ShiftRight) {
            self.shift(op, a, b, ty, span)
        } else {
            self.arith(op, a, b, ty, span)
        }
    }

    /// `&&` and `||` as a value: branches that give 1 or 0.
    fn short_circuit(&mut self, id: ExprId) -> Lowered {
        let yes = self.b.create_block();
        let no = self.b.create_block();
        let join = self.b.create_block();
        let result = self.b.f.add_param(join, Type::I8);
        self.branch(id, yes, no)?;
        self.b.seal(yes);
        self.b.seal(no);
        self.b.switch_to(yes);
        let one = self.b.iconst(Type::I8, 1);
        self.b.br(join, &[one]);
        self.b.switch_to(no);
        let zero = self.b.iconst(Type::I8, 0);
        self.b.br(join, &[zero]);
        self.b.seal(join);
        self.b.switch_to(join);
        Ok(Some(result))
    }

    /// Branches to `yes` or `no` by the value of a condition.
    pub(crate) fn branch(&mut self, id: ExprId, yes: BlockId, no: BlockId) -> Result<(), Diverged> {
        let typed = self.typed();
        let expr = typed.typed.expr(id);
        match &expr.kind {
            ExprKind::Literal(Literal::Bool(value)) => {
                self.b.br(if *value { yes } else { no }, &[]);
            }
            ExprKind::Unary {
                op: UnaryOp::Not,
                operand,
            } => return self.branch(*operand, no, yes),
            ExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => {
                let middle = self.b.create_block();
                self.branch(*lhs, middle, no)?;
                self.b.seal(middle);
                self.b.switch_to(middle);
                return self.branch(*rhs, yes, no);
            }
            ExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => {
                let middle = self.b.create_block();
                self.branch(*lhs, yes, middle)?;
                self.b.seal(middle);
                self.b.switch_to(middle);
                return self.branch(*rhs, yes, no);
            }
            ExprKind::Binary {
                op:
                    op @ (BinaryOp::Equal
                    | BinaryOp::NotEqual
                    | BinaryOp::Less
                    | BinaryOp::LessEqual
                    | BinaryOp::Greater
                    | BinaryOp::GreaterEqual),
                lhs,
                rhs,
            } => {
                let ty = self.ty_of(*lhs);
                let a = self.lower_expr(*lhs)?;
                let b = self.lower_expr(*rhs)?;
                let (Some(a), Some(b)) = (a, b) else {
                    mote_base::ice!("a comparison of values without bytes");
                };
                let cond = self.compare(*op, a, b, ty);
                self.b.cond_br(cond, yes, no);
            }
            _ => {
                let Some(value) = self.lower_expr(id)? else {
                    mote_base::ice!("a condition without a value");
                };
                let zero = self.b.iconst(Type::I8, 0);
                let cond = self.b.icmp(IntPred::Ne, value, zero);
                self.b.cond_br(cond, yes, no);
            }
        }
        Ok(())
    }

    // Places ----------------------------------------------------------------

    fn is_place(&self, id: ExprId) -> bool {
        match self.body.typed.expr(id).kind {
            ExprKind::Local(_) => true,
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => self.is_place(base),
            _ => false,
        }
    }

    fn read_local(&mut self, local: LocalId) -> Val {
        let ty = self.body.typed.local(local).ty;
        match self.locals[local as usize] {
            Storage::Zst => None,
            Storage::Var(var) => Some(self.b.use_var(var)),
            Storage::Slot(addr) | Storage::Indirect(addr) => self.load_from(addr, ty),
            Storage::Ref(var) => {
                let addr = self.b.use_var(var);
                self.load_from(addr, ty)
            }
        }
    }

    pub(crate) fn lower_place(&mut self, id: ExprId) -> Result<Place, Diverged> {
        let typed = self.typed();
        let expr = typed.typed.expr(id);
        match &expr.kind {
            ExprKind::Local(local) => Ok(match self.locals[*local as usize] {
                Storage::Zst => Place::Zst,
                Storage::Var(_) => Place::Var {
                    local: *local,
                    path: Vec::new(),
                },
                Storage::Slot(addr) | Storage::Indirect(addr) => Place::Mem { addr, ty: expr.ty },
                Storage::Ref(var) => Place::Mem {
                    addr: self.b.use_var(var),
                    ty: expr.ty,
                },
            }),
            ExprKind::Field { base, field } => {
                let base_ty = self.ty_of(*base);
                match self.lower_place(*base)? {
                    Place::Zst => Ok(Place::Zst),
                    Place::Var { local, mut path } => {
                        path.push(*field);
                        Ok(Place::Var { local, path })
                    }
                    Place::Mem { addr, .. } => {
                        let Some(agg) = self.types.agg(&mut self.b.f, base_ty) else {
                            return Ok(Place::Zst);
                        };
                        if self.b.f.agg(agg).variants[0].fields[*field as usize].kind
                            == FieldKind::Zst
                        {
                            return Ok(Place::Zst);
                        }
                        let address = self.b.emit1(
                            Op::FieldAddr {
                                agg,
                                ptr: addr,
                                variant: 0,
                                field: *field,
                            },
                            Type::Ptr,
                            None,
                        );
                        Ok(Place::Mem {
                            addr: address,
                            ty: expr.ty,
                        })
                    }
                }
            }
            ExprKind::Index { base, index } => {
                let base_ty = self.ty_of(*base);
                let place = self.lower_place(*base)?;
                self.element_place(&place, base_ty, *index, expr.span)
            }
            _ => mote_base::ice!("an expression that is not a place was assigned to"),
        }
    }

    /// The address of a place in memory.
    pub(crate) fn place_address(&self, place: &Place) -> Option<ValueId> {
        match place {
            Place::Mem { addr, .. } => Some(*addr),
            Place::Zst => None,
            Place::Var { .. } => mote_base::ice!("the address of a value that lives in a register"),
        }
    }

    fn read_place(&mut self, place: &Place) -> Val {
        match place {
            Place::Zst => None,
            Place::Mem { addr, ty } => self.load_from(*addr, *ty),
            Place::Var { local, path } => {
                let mut value = self.read_local(*local);
                for &field in path {
                    value = self.field_of(value, 0, field, Ty::Null);
                }
                value
            }
        }
    }

    fn write_place(&mut self, place: &Place, value: Val) {
        match place {
            Place::Zst => {}
            Place::Mem { addr, ty } => {
                if let Some(value) = value {
                    self.store_to(*addr, *ty, value);
                }
            }
            Place::Var { local, path } => {
                let Some(value) = value else { return };
                if path.is_empty() {
                    self.write_local(*local, Some(value));
                    return;
                }
                let Some(root) = self.read_local(*local) else {
                    return;
                };
                let updated = self.insert_path(root, path, value);
                self.write_local(*local, Some(updated));
            }
        }
    }

    fn insert_path(&mut self, root: ValueId, path: &[u32], value: ValueId) -> ValueId {
        let (&first, rest) = path.split_first().unwrap_or_else(|| {
            mote_base::ice!("an empty path into a value");
        });
        let inner = if rest.is_empty() {
            value
        } else {
            let current = self.field_of(Some(root), 0, first, Ty::Null);
            let Some(current) = current else {
                return root;
            };
            self.insert_path(current, rest, value)
        };
        let t = self.b.ty(root);
        self.b.emit1(
            Op::Insert {
                agg: root,
                index: first,
                value: inner,
            },
            t,
            None,
        )
    }

    pub(crate) fn load_from(&mut self, addr: ValueId, ty: Ty) -> Val {
        let t = self.value_type(ty)?;
        let align = self.types.layout(ty).align;
        Some(match t {
            Type::Agg(_) => self.b.emit1(Op::LoadAgg { ptr: addr }, t, None),
            _ => self.b.emit1(Op::Load { ptr: addr, align }, t, None),
        })
    }

    pub(crate) fn store_to(&mut self, addr: ValueId, ty: Ty, value: ValueId) {
        let align = self.types.layout(ty).align;
        let op = match self.b.ty(value) {
            Type::Agg(_) => Op::StoreAgg { value, ptr: addr },
            _ => Op::Store {
                value,
                ptr: addr,
                align,
            },
        };
        self.b.emit(op, &[], None);
    }

    fn assign(
        &mut self,
        op: Option<BinaryOp>,
        place: ExprId,
        value: ExprId,
        span: mote_base::Span,
    ) -> Result<(), Diverged> {
        let place_ty = self.ty_of(place);
        let target = self.lower_place(place)?;
        let Some(op) = op else {
            let value = self.lower_expr(value)?;
            self.write_place(&target, value);
            return Ok(());
        };
        let current = self.read_place(&target);
        let rhs = self.lower_expr(value)?;
        let (Some(a), Some(b)) = (current, rhs) else {
            mote_base::ice!("a compound assignment on a value without bytes");
        };
        let result = self.operate(op, a, b, place_ty, span)?;
        self.write_place(&target, result);
        Ok(())
    }

    // Control flow ----------------------------------------------------------

    fn block(&mut self, stmts: &[Stmt], tail: Option<ExprId>) -> Lowered {
        for stmt in stmts {
            match stmt {
                Stmt::Expr(expr) => {
                    self.lower_expr(*expr)?;
                }
                Stmt::Let {
                    pat,
                    init,
                    otherwise,
                } => self.let_stmt(*pat, *init, *otherwise)?,
            }
        }
        match tail {
            Some(tail) => self.lower_expr(tail),
            None => Ok(None),
        }
    }

    fn let_stmt(
        &mut self,
        pat: PatId,
        init: Option<ExprId>,
        otherwise: Option<ExprId>,
    ) -> Result<(), Diverged> {
        let Some(init) = init else {
            return Ok(());
        };
        let value = self.lower_expr(init)?;
        match otherwise {
            None => {
                let fail = self.dead_end();
                self.test_pat(pat, value, fail);
            }
            Some(otherwise) => {
                let fail = self.b.create_block();
                self.test_pat(pat, value, fail);
                let Some(matched) = self.b.current() else {
                    return Err(Diverged);
                };
                self.b.seal(fail);
                self.b.switch_to(fail);
                if self.b.has_preds(fail) {
                    if self.lower_expr(otherwise).is_ok() {
                        self.b.emit(Op::Unreachable, &[], None);
                    }
                } else {
                    self.b.emit(Op::Unreachable, &[], None);
                }
                self.b.switch_to(matched);
            }
        }
        Ok(())
    }

    /// Goes on in the current block when every condition holds and to `fail`
    /// when one does not.
    fn conditions(&mut self, conditions: &[Condition], fail: BlockId) -> Result<(), Diverged> {
        for condition in conditions {
            match condition {
                Condition::Test(expr) => {
                    let next = self.b.create_block();
                    self.branch(*expr, next, fail)?;
                    self.b.seal(next);
                    self.b.switch_to(next);
                }
                Condition::Let {
                    pat,
                    value,
                    in_place,
                } => {
                    let (value, at) = self.scrutinee(*value, *in_place)?;
                    self.test_at(*pat, value, at, fail);
                }
            }
        }
        Ok(())
    }

    /// A block that receives the value of a branching expression.
    fn join_block(&mut self, ty: Ty) -> (BlockId, Option<ValueId>) {
        let join = self.b.create_block();
        let param = self.value_type(ty).map(|t| self.b.f.add_param(join, t));
        (join, param)
    }

    fn jump_to_join(&mut self, join: BlockId, value: Lowered) {
        if let Ok(value) = value
            && self.b.current().is_some()
        {
            let args: Vec<ValueId> = if self.b.f.blocks[join.index()].params.is_empty() {
                Vec::new()
            } else {
                value.into_iter().collect()
            };
            self.b.br(join, &args);
        }
    }

    fn finish_join(&mut self, join: BlockId, param: Option<ValueId>) -> Lowered {
        self.b.seal(join);
        if !self.b.has_preds(join) {
            return Err(Diverged);
        }
        self.b.switch_to(join);
        Ok(param)
    }

    fn if_expr(
        &mut self,
        id: ExprId,
        conditions: &[Condition],
        then: ExprId,
        otherwise: Option<ExprId>,
    ) -> Lowered {
        if let Some(positive) = self.typed().typed.mode_test(conditions) {
            let taken = positive == self.refs.is_some();
            return match if taken { Some(then) } else { otherwise } {
                Some(branch) => self.lower_expr(branch),
                None => Ok(None),
            };
        }
        let ty = self.ty_of(id);
        let (join, param) = self.join_block(ty);
        let else_block = self.b.create_block();
        if self.conditions(conditions, else_block).is_ok() {
            let value = self.lower_expr(then);
            self.jump_to_join(join, value);
        }
        self.b.seal(else_block);
        if self.b.has_preds(else_block) {
            self.b.switch_to(else_block);
            let value = match otherwise {
                Some(otherwise) => self.lower_expr(otherwise),
                None => Ok(None),
            };
            self.jump_to_join(join, value);
        }
        self.finish_join(join, param)
    }

    /// The value to be matched, with its address when bindings name its storage.
    fn scrutinee(
        &mut self,
        value: ExprId,
        in_place: bool,
    ) -> Result<(Val, Option<ValueId>), Diverged> {
        if !in_place {
            return Ok((self.lower_expr(value)?, None));
        }
        let place = self.lower_place(value)?;
        Ok((self.read_place(&place), self.place_address(&place)))
    }

    fn match_expr(
        &mut self,
        id: ExprId,
        scrutinee: ExprId,
        in_place: bool,
        arms: &[mote_types::body::Arm],
    ) -> Lowered {
        let ty = self.ty_of(id);
        let (value, at) = self.scrutinee(scrutinee, in_place)?;
        let (join, param) = self.join_block(ty);
        for arm in arms {
            let next = self.b.create_block();
            self.test_at(arm.pat, value, at, next);
            let mut live = true;
            if let Some(guard) = arm.guard {
                let body = self.b.create_block();
                live = self.branch(guard, body, next).is_ok();
                self.b.seal(body);
                if live {
                    self.b.switch_to(body);
                }
            }
            if live {
                let result = self.lower_expr(arm.body);
                self.jump_to_join(join, result);
            }
            self.b.seal(next);
            self.b.switch_to(next);
            if !self.b.has_preds(next) {
                // No pattern after this one can be reached.
                self.b.emit(Op::Unreachable, &[], None);
                return self.finish_join(join, param);
            }
        }
        self.b.emit(Op::Unreachable, &[], None);
        self.finish_join(join, param)
    }

    fn loop_expr(&mut self, id: ExprId, loop_id: LoopId, body: ExprId) -> Lowered {
        let ty = self.ty_of(id);
        let header = self.b.create_block();
        let (exit, param) = self.join_block(ty);
        self.b.br(header, &[]);
        self.b.switch_to(header);
        self.loops.push(LoopCtx {
            id: loop_id,
            cont: header,
            exit,
        });
        let result = self.lower_expr(body);
        if result.is_ok() {
            self.b.br(header, &[]);
        }
        self.loops.pop();
        self.b.seal(header);
        self.finish_join(exit, param)
    }

    fn while_expr(&mut self, loop_id: LoopId, conditions: &[Condition], body: ExprId) -> Lowered {
        let header = self.b.create_block();
        let exit = self.b.create_block();
        self.b.br(header, &[]);
        self.b.switch_to(header);
        if self.conditions(conditions, exit).is_ok() {
            self.loops.push(LoopCtx {
                id: loop_id,
                cont: header,
                exit,
            });
            if self.lower_expr(body).is_ok() {
                self.b.br(header, &[]);
            }
            self.loops.pop();
        }
        self.b.seal(header);
        self.finish_join(exit, None)
    }

    fn for_each(
        &mut self,
        loop_id: LoopId,
        iter: LocalId,
        init: ExprId,
        next: ExprId,
        some: PatId,
        body: ExprId,
    ) -> Lowered {
        let walked = self.lower_expr(init)?;
        self.write_local(iter, walked);
        let header = self.b.create_block();
        let exit = self.b.create_block();
        self.b.br(header, &[]);
        self.b.switch_to(header);
        let value = self.lower_expr(next)?;
        self.test_pat(some, value, exit);
        self.loops.push(LoopCtx {
            id: loop_id,
            cont: header,
            exit,
        });
        if self.lower_expr(body).is_ok() {
            self.b.br(header, &[]);
        }
        self.loops.pop();
        self.b.seal(header);
        self.finish_join(exit, None)
    }

    fn for_expr(
        &mut self,
        loop_id: LoopId,
        pat: PatId,
        start: ExprId,
        end: ExprId,
        inclusive: bool,
        body: ExprId,
    ) -> Lowered {
        let ty = self.ty_of(start);
        let first = self.lower_expr(start)?;
        let last = self.lower_expr(end)?;
        let (Some(first), Some(last), Class::Int(t, _)) = (first, last, self.class(ty)) else {
            mote_base::ice!("a loop over something that is not an integer range");
        };
        let counter = self.b.declare_var(t);
        self.b.def_var(counter, first);
        let header = self.b.create_block();
        let entered = self.b.create_block();
        let step = self.b.create_block();
        let exit = self.b.create_block();
        self.b.br(header, &[]);
        self.b.switch_to(header);
        let current = self.b.use_var(counter);
        let op = if inclusive {
            BinaryOp::LessEqual
        } else {
            BinaryOp::Less
        };
        let more = self.compare(op, current, last, ty);
        self.b.cond_br(more, entered, exit);
        self.b.seal(entered);
        self.b.switch_to(entered);
        let dead = self.dead_end();
        self.test_pat(pat, Some(current), dead);
        self.loops.push(LoopCtx {
            id: loop_id,
            cont: step,
            exit,
        });
        if self.lower_expr(body).is_ok() {
            self.b.br(step, &[]);
        }
        self.loops.pop();
        self.b.seal(step);
        if self.b.has_preds(step) {
            self.b.switch_to(step);
            let at = self.b.use_var(counter);
            if inclusive {
                let done = self.b.icmp(IntPred::Eq, at, last);
                let more = self.b.create_block();
                self.b.cond_br(done, exit, more);
                self.b.seal(more);
                self.b.switch_to(more);
            }
            let one = self.b.iconst(t, 1);
            let next = self.b.emit1(Op::Binary(BinOp::Add, at, one), t, None);
            self.b.def_var(counter, next);
            self.b.br(header, &[]);
        }
        self.b.seal(header);
        self.finish_join(exit, None)
    }
}
