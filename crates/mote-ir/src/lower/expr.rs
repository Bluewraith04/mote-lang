//! Expressions, places and control flow.

use std::sync::Arc;

use mote_base::Span;
use mote_base::StableHasher;
use mote_types::body::{
    BinaryOp, Condition, ExprId, ExprKind, Literal, LocalId, LoopId, PatId, Stmt, UnaryOp,
};
use mote_types::{Ty, adt_instance};

use super::drop::Mark;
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
        self.made(id, value);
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
                if self.is_place(*base) || self.is_class(typed.typed.expr(*base).ty) {
                    let place = self.lower_place(id)?;
                    Ok(self.read_place(&place))
                } else {
                    let value = self.lower_expr(*base)?;
                    Ok(self.field_of(value, 0, *field, expr.ty))
                }
            }
            ExprKind::Payload { .. } => {
                let place = self.lower_place(id)?;
                Ok(self.read_place(&place))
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
            ExprKind::Index { base, index, .. } => {
                let base_ty = self.ty_of(*base);
                let listed = self.list_element(base_ty).is_some();
                let place = if listed || self.is_place(*base) || self.is_slice(base_ty) {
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
                let Some((_, length)) = self.types.array(self.ty_of(*base)) else {
                    let elements = self.elements(*base, false)?;
                    return Ok(Some(elements.len));
                };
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
                self.cast(value, from, expr.ty, span)
            }
            ExprKind::Dyn(inner) => {
                let held = typed.typed.expr(*inner).ty;
                let value = self.lower_expr(*inner)?;
                self.take(*inner);
                Ok(match held {
                    Ty::Dyn(..) => self.dyn_upcast(expr.ty, held, value),
                    _ => self.dyn_make(expr.ty, held, value),
                })
            }
            ExprKind::Slice {
                base,
                start,
                end,
                inclusive,
            } => {
                let write = self.map.std_item("list", "MutSlice")
                    == match expr.ty {
                        Ty::Adt(def, _) => Some(def),
                        _ => None,
                    };
                self.slice(*base, *start, *end, *inclusive, span, write)
            }
            ExprKind::Deref(_) => {
                let place = self.lower_place(id)?;
                Ok(self.read_place(&place))
            }
            ExprKind::Block { stmts, tail } => self.block(id, stmts, *tail),
            ExprKind::If {
                conditions,
                then,
                otherwise,
            } => self.if_expr(id, conditions, *then, *otherwise),
            ExprKind::Match {
                scrutinee,
                in_place,
                arms,
            } => {
                if *in_place {
                    self.binds_shared(*scrutinee);
                }
                self.match_expr(id, *scrutinee, *in_place, arms)
            }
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
                let value = match *value {
                    Some(given) => {
                        let value = self.lower_expr(given)?;
                        self.take(given);
                        value
                    }
                    None => None,
                };
                let Some((exit, mark)) = self
                    .loops
                    .iter()
                    .rev()
                    .find(|l| l.id == *target)
                    .map(|l| (l.exit, l.mark))
                else {
                    mote_base::ice!("a break outside its loop");
                };
                let args: Vec<ValueId> = if self.b.f.blocks[exit.index()].params.is_empty() {
                    Vec::new()
                } else {
                    value.into_iter().collect()
                };
                self.drop_temps(mark.temps);
                self.clean_scopes(mark.scopes);
                self.b.br(exit, &args);
                Err(Diverged)
            }
            ExprKind::Continue { target } => {
                let Some((cont, mark)) = self
                    .loops
                    .iter()
                    .rev()
                    .find(|l| l.id == *target)
                    .map(|l| (l.cont, l.mark))
                else {
                    mote_base::ice!("a continue outside its loop");
                };
                self.drop_temps(mark.temps);
                self.clean_scopes(mark.scopes);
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
            ExprKind::With { bindings, body } => self.with_expr(bindings, *body),
            ExprKind::Return(value) => {
                let value = match value {
                    Some(returned) => {
                        let value = self.lower_expr(*returned)?;
                        self.take(*returned);
                        value
                    }
                    None => None,
                };
                self.drop_temps(0);
                self.clean_scopes(0);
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
            Literal::Bytes(bytes) => {
                let global = self.data_global(bytes.to_vec());
                let data = self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None);
                let len = self.b.iconst(Type::I64, bytes.len() as u128);
                Some(self.make_slice(len, data))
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
            relocs: Vec::new(),
        });
        let at = self.b.f.globals.len() as u32 - 1;
        self.strings.insert(Arc::clone(text), at);
        GlobalId(at)
    }

    /// A global of constant bytes.
    pub(crate) fn data_global(&mut self, bytes: Vec<u8>) -> GlobalId {
        let mut hasher = StableHasher::new();
        hasher.write_bytes(&bytes);
        let symbol = format!(".data{:016x}", hasher.finish().low64());
        let known = self.b.f.globals.iter().position(|g| g.symbol == symbol);
        let at = known.unwrap_or_else(|| {
            self.b.f.globals.push(Global {
                symbol,
                kind: GlobalKind::StringLiteral,
                align: 16,
                bytes,
                relocs: Vec::new(),
            });
            self.b.f.globals.len() - 1
        });
        GlobalId(at as u32)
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
                    // The rest of the base drops with its statement.
                    self.skip_part(base, vec![index as u32]);
                    let field_ty = sig.variants[variant as usize].fields[index].ty;
                    *slot = Some(self.part_of(ty, base_value, 0, index as u32, field_ty));
                }
            }
        }
        for &(_, expr) in fields {
            self.take(expr);
        }
        // A literal without a base takes the defaults of the fields it omits.
        for (index, slot) in values.iter_mut().enumerate() {
            if slot.is_none() {
                let field_ty = sig.variants[variant as usize].fields[index].ty;
                let key = (adt, (args, index as u32));
                *slot = Some(self.field_default(key, field_ty, span)?);
            }
        }
        if self.is_class(ty) {
            let values: Vec<Val> = values.into_iter().map(Option::flatten).collect();
            let made = self.class_make(ty, &values);
            if self.tracks_leaks() {
                self.note_object(ty, made, span)?;
            }
            return Ok(made);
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
                let mark = self.mark();
                let ty = self.ty_of(*lhs);
                let a = self.lower_expr(*lhs)?;
                let b = self.lower_expr(*rhs)?;
                let (Some(a), Some(b)) = (a, b) else {
                    mote_base::ice!("a comparison of values without bytes");
                };
                let cond = self.compare(*op, a, b, ty);
                self.drop_temps(mark.temps);
                self.end_temps(mark.temps);
                self.b.cond_br(cond, yes, no);
            }
            _ => {
                let mark = self.mark();
                let Some(value) = self.lower_expr(id)? else {
                    mote_base::ice!("a condition without a value");
                };
                let zero = self.b.iconst(Type::I8, 0);
                let cond = self.b.icmp(IntPred::Ne, value, zero);
                self.drop_temps(mark.temps);
                self.end_temps(mark.temps);
                self.b.cond_br(cond, yes, no);
            }
        }
        Ok(())
    }

    // Places ----------------------------------------------------------------

    pub(crate) fn is_place(&self, id: ExprId) -> bool {
        match self.body.typed.expr(id).kind {
            ExprKind::Local(_) | ExprKind::Deref(_) | ExprKind::Payload { .. } => true,
            ExprKind::Index { base, .. } if self.is_slice(self.ty_of(base)) => true,
            ExprKind::Field { base, .. } if self.is_class(self.ty_of(base)) => true,
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => self.is_place(base),
            _ => false,
        }
    }

    pub(super) fn read_local(&mut self, local: LocalId) -> Val {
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
                if self.is_class(base_ty) {
                    let Some(object) = self.lower_expr(*base)? else {
                        mote_base::ice!("a class value without bytes");
                    };
                    return Ok(match self.class_field(base_ty, object, *field) {
                        Some(addr) => Place::Mem { addr, ty: expr.ty },
                        None => Place::Zst,
                    });
                }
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
            ExprKind::Payload {
                base,
                variant,
                field,
            } => self.payload_place(*base, *variant, *field, expr.ty, expr.span),
            ExprKind::Index {
                base,
                index,
                written,
            } => {
                let base_ty = self.ty_of(*base);
                if self.is_slice(base_ty) || self.list_element(base_ty).is_some() {
                    return self.slice_element_place(*base, *index, *written, expr.span);
                }
                let place = self.lower_place(*base)?;
                self.element_place(&place, base_ty, *index, expr.span)
            }
            ExprKind::Deref(reference) => {
                let Some(addr) = self.lower_expr(*reference)? else {
                    mote_base::ice!("a `MutRef` without a value");
                };
                Ok(match self.value_type(expr.ty) {
                    Some(_) => Place::Mem { addr, ty: expr.ty },
                    None => Place::Zst,
                })
            }
            _ => mote_base::ice!("an expression that is not a place was assigned to"),
        }
    }

    /// The place of a field of `variant`, after a fault on any other variant.
    fn payload_place(
        &mut self,
        base: ExprId,
        variant: u32,
        field: u32,
        ty: Ty,
        span: Span,
    ) -> Result<Place, Diverged> {
        let base_ty = self.ty_of(base);
        let mut place = if self.is_place(base) {
            self.lower_place(base)?
        } else {
            self.spill(base)?
        };
        // A value held in registers has no address to take.
        if matches!(place, Place::Var { .. }) {
            place = self.spill(base)?;
        }
        let Place::Mem { addr, .. } = place else {
            return Ok(Place::Zst);
        };
        let variants = match base_ty {
            Ty::Adt(def, args) => {
                adt_instance(self.cx, (def, args)).map_or(0, |a| a.variants.len())
            }
            _ => 0,
        };
        if variants > 1 {
            let Some(value) = self.load_from(addr, base_ty) else {
                return Ok(Place::Zst);
            };
            let tag = self.b.emit1(Op::TagOf(value), Type::I32, None);
            let want = self.b.iconst(Type::I32, u128::from(variant));
            let other = self.b.icmp(IntPred::Ne, tag, want);
            let loc = self.loc(span);
            self.fault_if(other, FaultKind::ContractViolated, loc, &[]);
        }
        Ok(match self.field_address(base_ty, addr, variant, field) {
            Some(addr) => Place::Mem { addr, ty },
            None => Place::Zst,
        })
    }

    /// The address of a place in memory.
    pub(crate) fn place_address(&self, place: &Place) -> Option<ValueId> {
        match place {
            Place::Mem { addr, .. } => Some(*addr),
            Place::Zst => None,
            Place::Var { .. } => mote_base::ice!("the address of a value that lives in a register"),
        }
    }

    pub(crate) fn read_place(&mut self, place: &Place) -> Val {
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

    pub(super) fn write_place(&mut self, place: &Place, value: Val) {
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
            let stored = self.lower_expr(value)?;
            self.take(value);
            if self.droppable(place_ty) {
                self.replace_dropping(place, &target, stored);
            } else {
                self.write_place(&target, stored);
            }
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

    /// Stores the new value, then drops the one that was there.
    fn replace_dropping(&mut self, place: ExprId, target: &Place, value: Val) {
        let ty = self.ty_of(place);
        let old = match target {
            Place::Mem { addr, .. } => self.load_from(*addr, ty).map(|old| {
                let slot = self.new_slot(ty);
                self.store_to(slot, ty, old);
                slot
            }),
            _ => None,
        };
        self.write_place(target, value);
        let part = self.moved_part_of(place);
        match &part {
            Some((local, path)) => {
                self.drop_part(old, ty, Some(*local), &mut path.clone(), &[]);
                self.set_flag(*local, path, true);
            }
            None => self.drop_at(old, ty, None, &[]),
        }
    }

    // Control flow ----------------------------------------------------------

    fn block(&mut self, id: ExprId, stmts: &[Stmt], tail: Option<ExprId>) -> Lowered {
        let mark = self.mark();
        self.open_scope();
        let result = self.statements(id, stmts, tail);
        if result.is_ok() {
            self.close_scope();
        }
        self.end_scopes(mark);
        self.end_temps(mark.temps);
        result
    }

    fn statements(&mut self, id: ExprId, stmts: &[Stmt], tail: Option<ExprId>) -> Lowered {
        for (at, stmt) in stmts.iter().enumerate() {
            let mark = self.mark();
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
            self.drop_temps(mark.temps);
            self.end_temps(mark.temps);
            self.release(id, at);
        }
        let Some(tail) = tail else {
            return Ok(None);
        };
        let mark = self.mark();
        let value = self.lower_expr(tail)?;
        self.take(tail);
        self.drop_temps(mark.temps);
        self.end_temps(mark.temps);
        Ok(value)
    }

    fn let_stmt(
        &mut self,
        pat: PatId,
        init: Option<ExprId>,
        otherwise: Option<ExprId>,
    ) -> Result<(), Diverged> {
        let plain = match self.body.typed.pat(pat).kind {
            mote_types::body::PatKind::Binding { local, sub: None } => Some(local),
            _ => None,
        };
        let Some(init) = init else {
            if let Some(local) = plain {
                self.own(local, false);
            }
            return Ok(());
        };
        let (value, at) = self.scrutinee(init, false)?;
        match otherwise {
            None => {
                let fail = self.dead_end();
                self.test_at(pat, value, at, fail);
            }
            Some(otherwise) => {
                let fail = self.b.create_block();
                self.test_at(pat, value, at, fail);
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
        if let Some(local) = plain {
            self.take(init);
            self.own(local, true);
        } else {
            self.own_bindings(pat, Some((init, value)));
        }
        Ok(())
    }

    /// Goes on in the current block when every condition holds and to `fail`
    /// when one does not. `mark` says where the scopes stood before them.
    fn conditions(
        &mut self,
        conditions: &[Condition],
        fail: BlockId,
        mark: Mark,
    ) -> Result<(), Diverged> {
        for condition in conditions {
            match condition {
                Condition::Test(expr) => {
                    let next = self.b.create_block();
                    let fail = self.leaving(mark, fail);
                    self.branch(*expr, next, fail)?;
                    self.b.seal(next);
                    self.b.switch_to(next);
                }
                Condition::Let {
                    pat,
                    value,
                    in_place,
                } => {
                    let (held, at) = self.scrutinee(*value, *in_place)?;
                    let fail = self.leaving(mark, fail);
                    self.test_at(*pat, held, at, fail);
                    self.own_bindings(*pat, Some((*value, held)));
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

    /// The value of a branch, after the scopes and temporaries since `mark`
    /// are cleaned.
    fn branch_value(&mut self, id: ExprId, mark: Mark) -> Lowered {
        let value = self.lower_expr(id)?;
        self.take(id);
        self.clean_from(mark);
        Ok(value)
    }

    fn clean_from(&mut self, mark: Mark) {
        while self.mark().scopes > mark.scopes {
            self.close_scope();
        }
        self.drop_temps(mark.temps);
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
            let Some(branch) = (if taken { Some(then) } else { otherwise }) else {
                return Ok(None);
            };
            let value = self.lower_expr(branch)?;
            self.take(branch);
            return Ok(value);
        }
        let ty = self.ty_of(id);
        let (join, param) = self.join_block(ty);
        let else_block = self.b.create_block();
        let mark = self.mark();
        self.open_scope();
        if self.conditions(conditions, else_block, mark).is_ok() {
            let value = self.branch_value(then, mark);
            self.jump_to_join(join, value);
        }
        self.end_scopes(mark);
        self.end_temps(mark.temps);
        self.b.seal(else_block);
        if self.b.has_preds(else_block) {
            self.b.switch_to(else_block);
            let value = match otherwise {
                Some(otherwise) => self.branch_value(otherwise, mark),
                None => Ok(None),
            };
            self.end_temps(mark.temps);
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
        let addressed = in_place || self.sliced_where_it_is(value);
        if !addressed {
            return Ok((self.lower_expr(value)?, None));
        }
        let place = self.lower_place(value)?;
        Ok((self.read_place(&place), self.place_address(&place)))
    }

    /// Whether a pattern tried on the array `value` names the rest of it, which
    /// is then a slice of the place.
    fn sliced_where_it_is(&self, value: ExprId) -> bool {
        let body = &self.body.typed;
        self.types.array(self.ty_of(value)).is_some()
            && self.is_place(value)
            && body
                .matches()
                .into_iter()
                .any(|(of, pat)| of == value && body.names_rest(pat))
    }

    fn match_expr(
        &mut self,
        id: ExprId,
        scrutinee: ExprId,
        in_place: bool,
        arms: &[mote_types::body::Arm],
    ) -> Lowered {
        let ty = self.ty_of(id);
        let outer = self.mark();
        let (value, at) = self.scrutinee(scrutinee, in_place)?;
        let (join, param) = self.join_block(ty);
        let mark = self.mark();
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
                // Each arm takes of the matched value what it binds.
                let held = self.save_temps(outer.temps);
                self.open_scope();
                self.own_bindings(arm.pat, Some((scrutinee, value)));
                let result = self.lower_expr(arm.body).inspect(|_| {
                    self.take(arm.body);
                    while self.mark().scopes > mark.scopes {
                        self.close_scope();
                    }
                    self.drop_temps(outer.temps);
                });
                self.end_scopes(mark);
                self.restore_temps(outer.temps, held);
                self.jump_to_join(join, result);
            }
            self.b.seal(next);
            self.b.switch_to(next);
            if !self.b.has_preds(next) {
                // No pattern after this one can be reached.
                self.b.emit(Op::Unreachable, &[], None);
                self.end_temps(outer.temps);
                return self.finish_join(join, param);
            }
        }
        self.b.emit(Op::Unreachable, &[], None);
        self.end_temps(outer.temps);
        self.finish_join(join, param)
    }

    fn loop_expr(&mut self, id: ExprId, loop_id: LoopId, body: ExprId) -> Lowered {
        let ty = self.ty_of(id);
        let header = self.b.create_block();
        let (exit, param) = self.join_block(ty);
        self.b.br(header, &[]);
        self.b.switch_to(header);
        let mark = self.mark();
        self.loops.push(LoopCtx {
            id: loop_id,
            cont: header,
            exit,
            mark,
        });
        let result = self.lower_expr(body);
        if result.is_ok() {
            self.drop_temps(mark.temps);
            self.b.br(header, &[]);
        }
        self.end_temps(mark.temps);
        self.loops.pop();
        self.b.seal(header);
        self.finish_join(exit, param)
    }

    fn while_expr(&mut self, loop_id: LoopId, conditions: &[Condition], body: ExprId) -> Lowered {
        let header = self.b.create_block();
        let exit = self.b.create_block();
        self.b.br(header, &[]);
        self.b.switch_to(header);
        let mark = self.mark();
        self.open_scope();
        if self.conditions(conditions, exit, mark).is_ok() {
            self.loops.push(LoopCtx {
                id: loop_id,
                cont: header,
                exit,
                mark,
            });
            if self.lower_expr(body).is_ok() {
                self.clean_from(mark);
                self.b.br(header, &[]);
            }
            self.loops.pop();
        }
        self.end_scopes(mark);
        self.end_temps(mark.temps);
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
        let outer = self.mark();
        self.open_scope();
        let walked = self.lower_expr(init)?;
        self.take(init);
        self.write_local(iter, walked);
        self.own(iter, true);
        let header = self.b.create_block();
        let exit = self.b.create_block();
        self.b.br(header, &[]);
        self.b.switch_to(header);
        let mark = self.mark();
        let value = self.lower_expr(next)?;
        let fail = self.leaving(mark, exit);
        self.test_pat(some, value, fail);
        self.open_scope();
        self.own_bindings(some, Some((next, value)));
        self.loops.push(LoopCtx {
            id: loop_id,
            cont: header,
            exit,
            mark,
        });
        if self.lower_expr(body).is_ok() {
            self.clean_from(mark);
            self.b.br(header, &[]);
        }
        self.loops.pop();
        self.end_scopes(mark);
        self.end_temps(mark.temps);
        self.b.seal(header);
        let done = self.finish_join(exit, None);
        if done.is_ok() {
            self.close_scope();
        }
        self.end_scopes(outer);
        done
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
            mark: self.mark(),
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
