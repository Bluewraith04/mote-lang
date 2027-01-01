//! Calls: arguments in the order of the parameters, defaults and built-ins.

use mote_base::{Code, Diag, Span};
use mote_types::Ty;
use mote_types::body::{Callee, ExprId, ExprKind};
use mote_types::comptime::compile_op;
use mote_types::copy::is_move_only;
use mote_types::defs::Builtin;
use mote_types::sig::{Convention, SigKind};
use mote_types::ty::{DefId, DefKind, IntTy};
use mote_types::{adt_instance, defaults_of, instance_body, item_signature, normalize_concrete};

use super::expr::Place;
use super::{Diverged, Lowered, Lowerer, Ref, instance_name};
use crate::ir::{
    Callee as IrCallee, CalleeRef, FaultKind, Intrinsic, LocId, Op, Signature, Type, ValueId,
};
use crate::mono::{Instance, closed_instance};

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
                if let Some(receiver) = receiver
                    && let Some(path) = self.lent_field(def, receiver)
                {
                    return self.lend_field(receiver, path);
                }
                let sig = &super::concrete(self.cx, sig.substitute(type_args.as_slice()));
                let map = self.map.clone();
                let dispatched = super::dyns::is_virtual(self.cx, &map, def, type_args);
                let ir_sig = match dispatched {
                    true => self.slot_signature(sig),
                    false => self.ir_signature(sig),
                };
                let count = sig.params.len();
                let first = usize::from(sig.receiver.is_some());
                // One slot per declared parameter, receiver first.
                let mut values: Vec<Option<Option<ValueId>>> = vec![None; first + count];
                let declared = self.effective(&super::declared_params(sig), sig.ret);
                if let Some(receiver) = receiver
                    && sig.receiver.is_some()
                {
                    values[0] = Some(self.lower_argument(receiver, declared[0].0)?);
                }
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
                if let Some(receiver) = receiver
                    && let Some((convention, _)) = sig.receiver
                    && !self.is_class(self.ty_of(receiver))
                {
                    // What a vtable calls is not known.
                    let to = (!dispatched).then_some((def, type_args));
                    self.lends_shared(receiver, to, convention);
                }
                for &(param, arg) in args {
                    let at = param as usize + usize::from(receiver.is_some());
                    let to = (!dispatched).then_some((def, type_args));
                    self.lends_shared(arg, to, declared[at].0);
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
                self.check_layouts(def, type_args, span)?;
                let mut operands: Vec<ValueId> = values.into_iter().flatten().flatten().collect();
                if dispatched {
                    let Some((convention, own)) = sig.receiver else {
                        mote_base::ice!("a method of a `dyn` value without `self`");
                    };
                    let (code, data) = self.dyn_target(operands[0], convention, own, def);
                    operands[0] = data;
                    operands.insert(0, code);
                    return self.emit_call(
                        IrCallee::Indirect(ir_sig.clone()),
                        operands,
                        &ir_sig,
                        loc,
                    );
                }
                let map = self.map.clone();
                if let Some(check) = super::assert::check_of(&map, def) {
                    return self.assertion(def, (check, type_args), operands, args, span);
                }
                let name = instance_name(self.cx, &map, def, type_args);
                let to = match compile_op(&map, def) {
                    Some(op) => {
                        if self.refs.is_none() {
                            self.unsupported(span, "`List` and `String` operations at run time");
                            return Err(Diverged);
                        }
                        Ref::Operation(op)
                    }
                    None => Ref::Function((def, type_args)),
                };
                self.refer(name.clone(), to);
                let target = IrCallee::Direct(CalleeRef {
                    name,
                    sig: ir_sig.clone(),
                    suspends: false,
                });
                self.emit_call(target, operands, &ir_sig, loc)
            }
        }
    }

    /// A call of `target`, and what it gives.
    pub(super) fn emit_call(
        &mut self,
        target: IrCallee,
        args: Vec<ValueId>,
        sig: &Signature,
        loc: LocId,
    ) -> Lowered {
        let op = Op::Call {
            callee: target,
            args,
        };
        let results = self.b.emit(op, &sig.rets, Some(loc));
        if sig.noreturn {
            self.b.emit(Op::Unreachable, &[], None);
            return Err(Diverged);
        }
        Ok(results.first().copied())
    }

    /// Whether `id` is a place inside a class object, which other references
    /// reach too.
    pub(super) fn is_shared(&self, id: ExprId) -> bool {
        let body = self.typed();
        match body.typed.expr(id).kind {
            ExprKind::Field { base, .. } => {
                self.is_class(body.typed.expr(base).ty) || self.is_shared(base)
            }
            ExprKind::Payload { base, .. } | ExprKind::Index { base, .. } => self.is_shared(base),
            ExprKind::Deref(reference) => {
                let def = self.map.std_item("arena", "ArenaRef");
                matches!(body.typed.expr(reference).ty, Ty::Adt(found, _) if Some(found) == def)
                    || self.is_shared(reference)
            }
            _ => false,
        }
    }

    /// The fields to go through for `def`, a method of `std` that lends a
    /// field of its `receiver`: the compiler writes it where it is called.
    fn lent_field(&self, def: DefId, receiver: ExprId) -> Option<&'static [u32]> {
        // `Map` is `{table, hasher}`, `Set` is `{map}` and `VacantEntry` is
        // `{table, hash, sought}`.
        const LENT: [(&str, &str, &str, &[u32]); 3] = [
            ("map", "Map", "hasher", &[1]),
            ("set", "Set", "hasher", &[0, 1]),
            ("map", "VacantEntry", "key", &[2]),
        ];
        let Ty::Adt(of, _) = self.typed().typed.expr(receiver).ty else {
            return None;
        };
        let name = self.map.def(def)?.name;
        let found = LENT.iter().find(|&&(module, owner, method, _)| {
            name.as_str() == method && self.map.std_item(module, owner) == Some(of)
        });
        found.map(|&(_, _, _, path)| path)
    }

    /// The address of the field at `path` of `receiver`, as a `Ref`.
    fn lend_field(&mut self, receiver: ExprId, path: &[u32]) -> Lowered {
        let mut ty = self.typed().typed.expr(receiver).ty;
        let place = if self.is_place(receiver) {
            self.lower_place(receiver)?
        } else {
            self.spill(receiver)?
        };
        let place = match place {
            Place::Var { .. } => self.spill(receiver)?,
            other => other,
        };
        let Some(mut address) = self.place_address(&place) else {
            return Ok(Some(self.b.emit1(Op::Null, Type::Ptr, None)));
        };
        for &field in path {
            // A field without bytes has no address of its own.
            address = self.field_address(ty, address, 0, field).unwrap_or(address);
            let Ty::Adt(def, args) = ty else {
                break;
            };
            let sig = adt_instance(self.cx, (def, args));
            let inner = sig.and_then(|s| Some(s.variants.first()?.fields.get(field as usize)?.ty));
            let Some(inner) = inner else {
                break;
            };
            ty = normalize_concrete(self.cx, inner);
        }
        Ok(Some(address))
    }

    /// Reports a `match var` of a shared place, whose bindings would name
    /// parts that another reference can replace.
    pub(super) fn binds_shared(&mut self, scrutinee: ExprId) {
        if !self.is_shared(scrutinee) {
            return;
        }
        let span = self.typed().typed.expr(scrutinee).span;
        let at = Span::new(span.file, span.lo() + self.offset, span.hi() + self.offset);
        let diag = Diag::error(Code::E4016, "cannot borrow from a field of a class")
            .primary(at, "other references to the object may replace this value")
            .rule("A shared place is never borrowed from.")
            .help("copy it to a `var` local, match that, and assign it back");
        self.diags.push(diag);
    }

    /// Reports a shared place that is lent to code that may reach the object
    /// again, which a `var` parameter is, and a `read` one of a move-only
    /// value; `to` is the instance called, if it is known.
    pub(super) fn lends_shared(
        &mut self,
        arg: ExprId,
        to: Option<Instance>,
        convention: Convention,
    ) {
        if !self.is_shared(arg) || to.is_some_and(|to| closed_instance(self.cx, to)) {
            return;
        }
        let params = &mote_types::generics_of(self.cx, self.body_instance.0).params;
        let ty = self.ty_of(arg);
        let message = match convention {
            Convention::Var => "a shared field cannot be `var` for code that may reach it",
            Convention::Read if is_move_only(self.cx, &self.map, params, ty) => {
                "a move-only field cannot be lent to code that may reach it"
            }
            _ => return,
        };
        let span = self.typed().typed.expr(arg).span;
        let at = Span::new(span.file, span.lo() + self.offset, span.hi() + self.offset);
        let diag = Diag::error(Code::E4015, message)
            .primary(at, "other references to the object see this field")
            .rule("A shared place is lent only to a function that runs no code put into it.")
            .help("take the value out with `mem.replace`, use it, and assign it back");
        self.diags.push(diag);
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
        if !self.is_place(arg) {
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
            Builtin::PageSize => Ok(Some(self.page_size())),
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
