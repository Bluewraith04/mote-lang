//! Values computed at compile time, written into the code that uses them.

use std::sync::Arc;

use mote_base::{Code, Diag, Span};
use mote_types::body::{ExprId, LoopId};
use mote_types::comptime::{ConstValue, comptime_values, const_value, default_value, replay};
use mote_types::reflect::type_number;
use mote_types::ty::DefId;
use mote_types::{Ty, TyList, adt_instance};

use super::{Diverged, LoopCtx, Lowered, Lowerer, Ref, Val, instance_name};
use crate::ir::{Callee, CalleeRef, Op, Signature, Type, ValueId};

impl Lowerer<'_, '_> {
    /// A use of a named constant.
    pub(crate) fn constant(&mut self, def: DefId, args: TyList, ty: Ty, span: Span) -> Lowered {
        if self.refs.is_some() {
            // Compile time code asks for the value when it gets there, so
            // that only the constants it reaches are computed.
            let map = self.map.clone();
            let name = format!("const|{}", instance_name(self.cx, &map, def, args));
            let rets: Vec<Type> = self.value_type(ty).into_iter().collect();
            let callee = Callee::Direct(CalleeRef {
                name: name.clone(),
                sig: Signature {
                    rets: rets.clone(),
                    ..Signature::default()
                },
                suspends: false,
            });
            self.refer(name, Ref::Constant((def, args), ty));
            let loc = self.loc(span);
            let results = self.b.emit(
                Op::Call {
                    callee,
                    args: Vec::new(),
                },
                &rets,
                Some(loc),
            );
            return Ok(results.first().copied());
        }
        let value = const_value(self.cx, (def, args));
        match &value.0 {
            Ok(value) => self.materialize(value, ty, span),
            Err(diags) => {
                // Those of a generic constant are only known here.
                if !args.is_empty() {
                    replay(self.cx, diags);
                }
                self.failed = true;
                Ok(None)
            }
        }
    }

    /// The value of a field default.
    pub(crate) fn field_default(
        &mut self,
        key: (DefId, (TyList, u32)),
        ty: Ty,
        span: Span,
    ) -> Result<Val, Diverged> {
        let value = default_value(self.cx, key);
        match &value.0 {
            Ok(value) => self.materialize(value, ty, span),
            Err(diags) => {
                // Those of a generic struct are only known here.
                let (_, (args, _)) = key;
                if !args.is_empty() {
                    replay(self.cx, diags);
                }
                self.failed = true;
                Ok(None)
            }
        }
    }

    /// The value of a `comptime` expression, in code for run time.
    pub(crate) fn computed(&mut self, id: ExprId, ty: Ty, span: Span) -> Lowered {
        let values = comptime_values(self.cx, self.body_instance);
        let Some((_, outcome)) = values.0.iter().find(|(at, _)| *at == id) else {
            mote_base::ice!("a `comptime` expression without a value");
        };
        match outcome {
            Ok(value) => self.materialize(value, ty, span),
            Err(diags) => {
                if !self.body_instance.1.is_empty() {
                    replay(self.cx, diags);
                }
                self.failed = true;
                Ok(None)
            }
        }
    }

    /// The code that builds a value.
    pub(crate) fn materialize(&mut self, value: &ConstValue, ty: Ty, span: Span) -> Lowered {
        mote_base::stack_guard(|| self.materialize_inner(value, ty, span))
    }

    fn materialize_inner(&mut self, value: &ConstValue, ty: Ty, span: Span) -> Lowered {
        if self.refs.is_none() && value.holds_type() {
            return self.holds_types(span);
        }
        let Some(ir) = self.value_type(ty) else {
            return Ok(None);
        };
        Ok(match value {
            ConstValue::Null => None,
            ConstValue::Bool(b) => Some(self.b.iconst(ir, u128::from(*b))),
            ConstValue::Char(c) => Some(self.b.iconst(ir, u128::from(u32::from(*c)))),
            ConstValue::Int(v) => Some(self.b.iconst(ir, *v)),
            ConstValue::Float(bits) => Some(self.b.emit1(Op::Fconst(*bits), ir, None)),
            ConstValue::Str(text) => self.string_value(text, ty),
            ConstValue::Type(of) if self.refs.is_some() => {
                let number = ConstValue::Int(type_number(*of).into());
                self.aggregate(0, &[number], ty, false, span)?
            }
            ConstValue::Type(_) => return self.holds_types(span),
            ConstValue::Function(def, args) => Some(self.function_constant(*def, *args, ty)),
            ConstValue::Struct(fields) => match self.types.array(ty) {
                Some((element, _)) => self.array_value(ty, element, fields, span)?,
                None => self.aggregate(0, fields, ty, false, span)?,
            },
            ConstValue::Variant(variant, fields) => {
                self.aggregate(*variant, fields, ty, true, span)?
            }
            ConstValue::List(_) if self.refs.is_some() => self.listed(value, ty, span),
            ConstValue::List(items) if self.map.slice_element(ty).is_some() => {
                self.constant_slice(items, ty, span)?
            }
            ConstValue::List(_) => {
                self.unsupported(span, "a `List` at run time");
                return Err(Diverged);
            }
        })
    }

    /// A constant slice of scalars, whose elements are data of the program.
    fn constant_slice(
        &mut self,
        items: &[ConstValue],
        ty: Ty,
        span: Span,
    ) -> Result<Val, Diverged> {
        let Some(element) = self.map.slice_element(ty) else {
            mote_base::ice!("{ty:?} is not a slice");
        };
        let stride = self.types.layout(element).size as usize;
        let mut bytes = Vec::with_capacity(stride * items.len());
        for item in items {
            let bits = match item {
                ConstValue::Bool(b) => u128::from(*b),
                ConstValue::Char(c) => u128::from(u32::from(*c)),
                ConstValue::Int(v) => *v,
                ConstValue::Float(bits) => u128::from(*bits),
                _ => {
                    self.unsupported(span, "a constant slice of compound values at run time");
                    return Err(Diverged);
                }
            };
            bytes.extend_from_slice(&bits.to_le_bytes()[..stride]);
        }
        let global = self.data_global(bytes);
        let data = self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None);
        let length = self.b.iconst(Type::I64, items.len() as u128);
        Ok(Some(self.make_slice(length, data)))
    }

    /// Refuses a value with a `Type` in it where the program would hold it.
    fn holds_types(&mut self, span: Span) -> Lowered {
        self.failed = true;
        let at = Span::new(span.file, span.lo() + self.offset, span.hi() + self.offset);
        let diag = Diag::error(Code::E6030, "this value cannot exist at run time")
            .primary(at, "it holds a `Type`")
            .rule("A `Type` exists only while the program is compiled.")
            .help("read what the program needs from it at compile time");
        self.diags.push(diag);
        Err(Diverged)
    }

    /// A list in compile time code, which the interpreter builds when the
    /// code gets there.
    fn listed(&mut self, value: &ConstValue, ty: Ty, span: Span) -> Val {
        use mote_base::{StableHash, StableHasher};
        let mut hasher = StableHasher::new();
        format!("{value:?}").stable_hash(&mut hasher);
        ty.stable_hash(&mut hasher);
        let name = format!("value|{:?}", hasher.finish());
        let rets: Vec<Type> = self.value_type(ty).into_iter().collect();
        let callee = Callee::Direct(CalleeRef {
            name: name.clone(),
            sig: Signature {
                rets: rets.clone(),
                ..Signature::default()
            },
            suspends: false,
        });
        self.refer(name, Ref::Value(value.clone(), ty));
        let loc = self.loc(span);
        let op = Op::Call {
            callee,
            args: Vec::new(),
        };
        self.b.emit(op, &rets, Some(loc)).first().copied()
    }

    pub(super) fn string_value(&mut self, text: &Arc<str>, ty: Ty) -> Val {
        let global = self.string_global(text);
        let base = self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None);
        if ty != Ty::StrSlice {
            return Some(base);
        }
        let Some(slice) = self.types.agg(&mut self.b.f, Ty::StrSlice) else {
            mote_base::ice!("a string slice has no layout");
        };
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
        let length = self.b.iconst(Type::I64, text.len() as u128);
        Some(self.b.emit1(
            Op::Make {
                agg: slice,
                fields: vec![length, data],
            },
            Type::Agg(slice),
            None,
        ))
    }

    fn array_value(
        &mut self,
        ty: Ty,
        element: Ty,
        values: &[ConstValue],
        span: Span,
    ) -> Result<Val, Diverged> {
        let slot = self.new_slot(ty);
        let stride = self.types.layout(element).size;
        for (at, value) in values.iter().enumerate() {
            let Some(value) = self.materialize(value, element, span)? else {
                continue;
            };
            let offset = self.pointer_offset(stride * at as u64);
            let address = self.b.emit1(
                Op::PtrAdd {
                    ptr: slot,
                    offset,
                    inbounds: true,
                },
                Type::Ptr,
                None,
            );
            self.store_to(address, element, value);
        }
        Ok(self.load_from(slot, ty))
    }

    fn aggregate(
        &mut self,
        variant: u32,
        values: &[ConstValue],
        ty: Ty,
        is_enum: bool,
        span: Span,
    ) -> Result<Val, Diverged> {
        let Ty::Adt(def, args) = ty else {
            mote_base::ice!("a value of {ty:?} with fields");
        };
        let Some(sig) = adt_instance(self.cx, (def, args)) else {
            mote_base::ice!("a value of something that is not a struct or enum");
        };
        let types: Vec<Ty> = sig.variants[variant as usize]
            .fields
            .iter()
            .map(|f| f.ty)
            .collect();
        let mut fields: Vec<ValueId> = Vec::new();
        for (value, ty) in values.iter().zip(types) {
            fields.extend(self.materialize(value, ty, span)?);
        }
        let Some(agg) = self.types.agg(&mut self.b.f, ty) else {
            return Ok(None);
        };
        let op = if is_enum {
            Op::VariantMake {
                agg,
                variant,
                fields,
            }
        } else {
            Op::Make { agg, fields }
        };
        Ok(Some(self.b.emit1(op, Type::Agg(agg), None)))
    }

    /// The copies a `comptime for` made of its body, one after another.
    pub(crate) fn unrolled(&mut self, id: LoopId, copies: &[ExprId]) -> Lowered {
        let exit = self.b.create_block();
        for &copy in copies {
            let next = self.b.create_block();
            self.loops.push(LoopCtx {
                id,
                cont: next,
                exit,
                mark: self.mark(),
            });
            if self.lower_expr(copy).is_ok() {
                self.b.br(next, &[]);
            }
            self.loops.pop();
            self.b.seal(next);
            if !self.b.has_preds(next) {
                self.b.switch_to(next);
                self.b.emit(Op::Unreachable, &[], None);
                return self.finish_unrolled(exit);
            }
            self.b.switch_to(next);
        }
        self.b.br(exit, &[]);
        self.finish_unrolled(exit)
    }

    fn finish_unrolled(&mut self, exit: crate::ir::BlockId) -> Lowered {
        self.b.seal(exit);
        if !self.b.has_preds(exit) {
            return Err(Diverged);
        }
        self.b.switch_to(exit);
        Ok(None)
    }
}
