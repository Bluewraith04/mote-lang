//! Calls: arguments in the order of the parameters, defaults and built-ins.

use mote_base::Span;
use mote_types::Ty;
use mote_types::body::{Callee, ExprId, ExprKind, TypedBody};
use mote_types::comptime::compile_op;
use mote_types::defs::Builtin;
use mote_types::sig::{Convention, SigKind};
use mote_types::ty::{DefKind, IntTy};
use mote_types::{defaults_of, instance_body, item_signature};

use super::{Diverged, Lowered, Lowerer, Ref, instance_name};
use crate::ir::{Callee as IrCallee, CalleeRef, FaultKind, Intrinsic, Op, Type, ValueId};

impl Lowerer<'_, '_> {
    pub(crate) fn lower_call(
        &mut self,
        id: ExprId,
        callee: &Callee,
        receiver: Option<ExprId>,
        args: &[(u32, ExprId)],
    ) -> Lowered {
        let typed = self.typed();
        let span = typed.typed.expr(id).span;
        let loc = self.loc(span);
        match *callee {
            Callee::Builtin(builtin) => {
                let mut values = vec![None; builtin.params().len()];
                for &(param, arg) in args {
                    values[param as usize] = self.lower_expr(arg)?;
                }
                let span = self.body.typed.expr(id).span;
                self.builtin(builtin, &values, span)
            }
            Callee::Function(def, type_args) => {
                let constant = self.map.def(def).is_some_and(|d| d.kind == DefKind::Const);
                if constant {
                    let ty = self.ty_of(id);
                    return self.constant(def, type_args, ty, span);
                }
                let signature = item_signature(self.cx, def);
                let SigKind::Fn(sig) = &signature.kind else {
                    mote_base::ice!("a call of something that is not a function");
                };
                let sig = &super::concrete(self.cx, sig.substitute(type_args.as_slice()));
                let ir_sig = self.ir_signature(sig);
                let count = sig.params.len();
                let first = usize::from(sig.receiver.is_some());
                // One slot per declared parameter, receiver first.
                let mut values: Vec<Option<Option<ValueId>>> = vec![None; first + count];
                if let (Some(receiver), Some((convention, _))) = (receiver, &sig.receiver) {
                    values[0] = Some(self.lower_argument(receiver, *convention)?);
                }
                let declared = super::declared_params(sig);
                for &(param, arg) in args {
                    // A call that names the receiver as an argument counts it as parameter 0.
                    let at = param as usize + usize::from(receiver.is_some());
                    values[at] = Some(self.lower_argument(arg, declared[at].0)?);
                }
                let missing: Vec<usize> = (0..count)
                    .filter(|&p| values[first + p].is_none())
                    .collect();
                if !missing.is_empty() {
                    let callee_body = instance_body(self.cx, defaults_of(self.cx, def, type_args));
                    for p in missing {
                        let Some(&(_, default)) = callee_body
                            .typed
                            .defaults
                            .iter()
                            .find(|&&(at, _)| at as usize == p)
                        else {
                            mote_base::ice!("a parameter without an argument has no default");
                        };
                        let saved = std::mem::replace(&mut self.body, callee_body.clone());
                        let outer = self.body_instance;
                        self.body_instance = defaults_of(self.cx, def, type_args);
                        let was = std::mem::replace(&mut self.in_default, true);
                        let value = self.lower_expr(default);
                        self.in_default = was;
                        self.body_instance = outer;
                        self.body = saved;
                        let value = value?;
                        let (convention, ty) = declared[first + p];
                        if convention == Convention::Read {
                            self.own_temp(ty, value);
                        }
                        values[first + p] = Some(value);
                    }
                }
                // The callee owns what is moved to it.
                if let (Some(receiver), Some((Convention::Move, _))) = (receiver, &sig.receiver) {
                    self.take(receiver);
                }
                for &(param, arg) in args {
                    let at = param as usize + usize::from(receiver.is_some());
                    if declared[at].0 == Convention::Move {
                        self.take(arg);
                    }
                }
                let operands: Vec<ValueId> = values.into_iter().flatten().flatten().collect();
                let map = self.map.clone();
                let name = instance_name(self.cx, &map, def, type_args);
                let to = match compile_op(&map, def) {
                    Some(op) => {
                        if self.refs.is_none() {
                            self.unsupported(span, "`List` and `String` operations at run time");
                            return Err(Diverged);
                        }
                        let element = type_args.as_slice().first().copied();
                        Ref::Operation(op, element.unwrap_or(Ty::Char))
                    }
                    None => Ref::Function((def, type_args)),
                };
                self.refer(name.clone(), to);
                let target = IrCallee::Direct(CalleeRef {
                    name,
                    sig: ir_sig.clone(),
                    suspends: false,
                });
                let results = self.b.emit(
                    Op::Call {
                        callee: target,
                        args: operands,
                    },
                    &ir_sig.rets,
                    Some(loc),
                );
                if ir_sig.noreturn {
                    self.b.emit(Op::Unreachable, &[], None);
                    return Err(Diverged);
                }
                Ok(results.first().copied())
            }
        }
    }

    /// The operand for an argument: the value, or the address for a `var`
    /// parameter.
    pub(super) fn lower_argument(
        &mut self,
        arg: ExprId,
        convention: Convention,
    ) -> Result<Option<ValueId>, Diverged> {
        if convention != Convention::Var {
            return self.lower_expr(arg);
        }
        if !is_place(&self.typed().typed, arg) {
            // A temporary receiver gets a slot the callee can change.
            let ty = self.ty_of(arg);
            let Some(value) = self.lower_expr(arg)? else {
                return Ok(Some(self.b.emit1(Op::Null, Type::Ptr, None)));
            };
            // One that drops is changed where it is kept until then.
            if let Some(slot) = self.temp_slot(arg) {
                return Ok(Some(slot));
            }
            let slot = self.new_slot(ty);
            self.store_to(slot, ty, value);
            return Ok(Some(slot));
        }
        let place = self.lower_place(arg)?;
        Ok(Some(match self.place_address(&place) {
            Some(address) => address,
            None => self.b.emit1(Op::Null, Type::Ptr, None),
        }))
    }

    fn builtin(&mut self, builtin: Builtin, values: &[Option<ValueId>], span: Span) -> Lowered {
        match builtin {
            Builtin::Write => {
                let (Some(fd), Some(text)) = (values[0], values[1]) else {
                    mote_base::ice!("the arguments of write have no value");
                };
                let (len, data) = self.slice_parts(text);
                let result = self.b.emit1(
                    Op::Call {
                        callee: IrCallee::Intrinsic(Intrinsic::SysWrite),
                        args: vec![fd, len, data],
                    },
                    Type::I64,
                    None,
                );
                Ok(Some(result))
            }
            Builtin::ByteLength => {
                let Some(text) = values[0] else {
                    mote_base::ice!("the argument of byte_length has no value");
                };
                Ok(Some(self.slice_parts(text).0))
            }
            Builtin::WritePacked => {
                let (Some(fd), Some(bytes), Some(count)) = (values[0], values[1], values[2]) else {
                    mote_base::ice!("the arguments of write_packed have no value");
                };
                // Every target is little endian: the low byte is written first.
                let ty = Ty::Int(IntTy::U32);
                let slot = self.new_slot(ty);
                self.store_to(slot, ty, bytes);
                let result = self.b.emit1(
                    Op::Call {
                        callee: IrCallee::Intrinsic(Intrinsic::SysWrite),
                        args: vec![fd, count, slot],
                    },
                    Type::I64,
                    None,
                );
                Ok(Some(result))
            }
            Builtin::BrokenPipe | Builtin::ContractViolated | Builtin::ReportedFault => {
                let kind = match builtin {
                    Builtin::BrokenPipe => FaultKind::BrokenPipe,
                    Builtin::ContractViolated => FaultKind::ContractViolated,
                    _ => FaultKind::Reported,
                };
                let loc = self.loc(span);
                let block = self.fault_block(kind, loc, &[]);
                self.b.br(block, &[]);
                Err(Diverged)
            }
            Builtin::Exit => {
                let Some(code) = values[0] else {
                    mote_base::ice!("the argument of exit has no value");
                };
                self.b.emit(
                    Op::Call {
                        callee: IrCallee::Intrinsic(Intrinsic::SysExit),
                        args: vec![code],
                    },
                    &[],
                    None,
                );
                self.b.emit(Op::Unreachable, &[], None);
                Err(Diverged)
            }
        }
    }

    /// The length and the address of the bytes of a string slice.
    fn slice_parts(&mut self, slice: ValueId) -> (ValueId, ValueId) {
        let len = self.b.emit1(
            Op::Extract {
                agg: slice,
                index: 0,
            },
            Type::I64,
            None,
        );
        let data = self.b.emit1(
            Op::Extract {
                agg: slice,
                index: 1,
            },
            Type::Ptr,
            None,
        );
        (len, data)
    }
}

/// Whether an expression names storage: a local or a field of one.
fn is_place(body: &TypedBody, expr: ExprId) -> bool {
    match body.expr(expr).kind {
        ExprKind::Local(_) => true,
        ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => is_place(body, base),
        _ => false,
    }
}
