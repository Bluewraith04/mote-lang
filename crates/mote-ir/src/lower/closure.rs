//! Closure values, their bodies and calls of them.
//!
//! A closure value holds the addresses of what it captures, and its body takes
//! the address of that value first. A function value is the address of such a
//! body and a null environment.

use mote_base::{Span, Target};
use mote_db::Cx;
use mote_types::body::{ExprId, ExprKind, LocalId, TypedBody};
use mote_types::callable::{self, Closure};
use mote_types::sig::{Convention, declaration_site};
use mote_types::{CheckedBody, Ty, TyList, instance_body};

use super::{Diverged, Lowered, Lowerer, Lowering, Ref, Storage, instance_name};
use crate::ir::{Callee, CalleeRef, Op, Signature, Type, ValueId};

/// A closure body as a function: its parameters, result and captures.
pub(super) struct View {
    pub params: Vec<(Convention, Ty)>,
    pub ret: Ty,
    pub captures: Vec<LocalId>,
}

/// The closure `def` of a body, and what it takes.
fn view(body: &TypedBody, def: mote_types::DefId) -> Option<View> {
    let at = body.closures.iter().position(|c| c.def == def)?;
    let written = body
        .exprs
        .iter()
        .find(|e| matches!(e.kind, ExprKind::Closure { index } if index as usize == at))?;
    let signature = callable::closure(written.ty)?.signature;
    let signature = callable::callable(signature)?;
    Some(View {
        params: signature.parameters().collect(),
        ret: signature.ret,
        captures: body.closures[at].captures.clone(),
    })
}

/// Lowers the body of one closure; `around` is the item it is written in.
///
/// With `refs`, gives what each name it calls stands for.
pub(super) fn lower_closure(
    cx: &Cx<'_>,
    (def, args): (mote_types::DefId, TyList),
    around: mote_types::DefId,
    target: Target,
    refs: bool,
) -> (Lowering, Vec<(String, Ref)>) {
    let empty = || {
        let lowering = Lowering {
            function: None,
            diags: Vec::new(),
        };
        (lowering, Vec::new())
    };
    let outer = instance_body(cx, (around, args));
    let broken = if refs {
        mote_types::comptime::broken(&outer)
    } else {
        outer
            .diags
            .iter()
            .any(|d| d.code.info().severity == mote_base::Severity::Error)
    };
    let map = mote_types::def_map(cx, ());
    let body: std::sync::Arc<CheckedBody> = instance_body(cx, (def, args));
    let Some(view) = view(&body.typed, def) else {
        return empty();
    };
    let Some((file, offset)) = declaration_site(cx, &map, around) else {
        return empty();
    };
    if broken {
        return empty();
    }
    let name = instance_name(cx, &map, def, args);
    let at = Span::new(file, offset, offset);
    let mut lowerer = Lowerer::new(cx, target, &name, body, (def, args), at);
    lowerer.refs = refs.then(Vec::new);
    lowerer.run(&view.params, view.ret, Some(&view.captures));
    lowerer.finish()
}

impl Lowerer<'_, '_> {
    /// Makes each capture the place its address in the environment names.
    pub(super) fn bind_captures(&mut self, env: ValueId, captures: &[LocalId]) {
        let size = u128::from(self.types.spec().pointer_width / 8);
        for (at, &local) in captures.iter().enumerate() {
            let ty = self.body.typed.local(local).ty;
            if self.value_type(ty).is_none() {
                continue;
            }
            let address = self.offset_address(env, at as u128 * size);
            let held = self.b.emit1(
                Op::Load {
                    ptr: address,
                    align: size as u64,
                },
                Type::Ptr,
                None,
            );
            self.locals[local as usize] = Storage::Indirect(held);
        }
    }

    fn offset_address(&mut self, ptr: ValueId, offset: u128) -> ValueId {
        if offset == 0 {
            return ptr;
        }
        let int = self.b.f.pointer_int();
        let offset = self.b.iconst(int, offset);
        self.b.emit1(
            Op::PtrAdd {
                ptr,
                offset,
                inbounds: true,
            },
            Type::Ptr,
            None,
        )
    }

    /// The address of a local that a closure captures.
    fn local_address(&mut self, local: LocalId) -> ValueId {
        match self.locals[local as usize] {
            Storage::Slot(address) | Storage::Indirect(address) => address,
            Storage::Ref(var) => self.b.use_var(var),
            Storage::Zst => self.b.emit1(Op::Null, Type::Ptr, None),
            Storage::Var(_) => mote_base::ice!("a captured local has no address"),
        }
    }

    /// `{addresses of the captures}`.
    pub(super) fn closure_value(&mut self, id: ExprId, index: u32) -> Lowered {
        let captures = self.body.typed.closures[index as usize].captures.clone();
        let ty = self.ty_of(id);
        let Some(Type::Agg(agg)) = self.value_type(ty) else {
            return Ok(None);
        };
        let fields = captures.iter().map(|&l| self.local_address(l)).collect();
        Ok(Some(self.b.emit1(
            Op::Make { agg, fields },
            Type::Agg(agg),
            None,
        )))
    }

    /// The signature the body of a closure or a function value has.
    fn code_signature(&mut self, params: &[(Convention, Ty)], ret: Ty) -> Signature {
        let mut signature = self.signature_of(params, ret);
        signature.params.insert(0, Type::Ptr);
        signature
    }

    /// The name and signature of the body of a closure.
    fn closure_code(&mut self, closure: Closure) -> CalleeRef {
        let def = callable::closure_def(self.cx, closure.around, closure.index);
        let args = TyList::new(closure.args);
        let Some(signature) = callable::callable(closure.signature) else {
            mote_base::ice!("a closure without a signature");
        };
        let params: Vec<(Convention, Ty)> = signature.parameters().collect();
        let sig = self.code_signature(&params, signature.ret);
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, def, args);
        self.refer(name.clone(), Ref::Function((def, args)));
        CalleeRef {
            name,
            sig,
            suspends: false,
        }
    }

    /// A closure that captures nothing, as `{code, null}`.
    pub(super) fn function_of(&mut self, id: ExprId, closure: ExprId) -> Lowered {
        let Some(written) = callable::closure(self.ty_of(closure)) else {
            mote_base::ice!("a function value of something that is not a closure");
        };
        self.lower_expr(closure)?;
        let code = self.closure_code(written);
        let ty = self.ty_of(id);
        let Some(Type::Agg(agg)) = self.value_type(ty) else {
            mote_base::ice!("a function value takes no bytes");
        };
        let code = self.b.emit1(Op::FuncAddr(code), Type::Ptr, None);
        let env = self.b.emit1(Op::Null, Type::Ptr, None);
        let fields = vec![code, env];
        Ok(Some(self.b.emit1(
            Op::Make { agg, fields },
            Type::Agg(agg),
            None,
        )))
    }

    /// The address of the closure value `callee`, which its body reads through.
    fn environment(&mut self, callee: ExprId, captures: bool) -> Result<ValueId, Diverged> {
        let value = self.lower_expr(callee)?;
        Ok(match value {
            Some(value) if captures => {
                let ty = self.ty_of(callee);
                let slot = self.new_slot(ty);
                self.store_to(slot, ty, value);
                slot
            }
            _ => self.b.emit1(Op::Null, Type::Ptr, None),
        })
    }

    pub(super) fn call_value(
        &mut self,
        id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        spread: bool,
    ) -> Lowered {
        let span = self.body.typed.expr(id).span;
        let loc = self.loc(span);
        let ty = self.ty_of(callee);
        let Some(called) = callable::callable(ty) else {
            mote_base::ice!("a call of a value of type {ty:?}");
        };
        let params: Vec<(Convention, Ty)> = called.parameters().collect();
        let params = self.effective(&params, called.ret);
        let sig = self.code_signature(&params, called.ret);
        let mut operands = Vec::new();
        let target = match callable::closure(ty) {
            Some(closure) => {
                let env = self.environment(callee, !closure.captures.is_empty())?;
                operands.push(env);
                Callee::Direct(self.closure_code(closure))
            }
            None => {
                let value = self.lower_expr(callee)?;
                let Some(value) = value else {
                    mote_base::ice!("a function value takes no bytes");
                };
                let [code, env] = [0, 1].map(|index| {
                    let op = Op::Extract { agg: value, index };
                    self.b.emit1(op, Type::Ptr, None)
                });
                operands.push(code);
                operands.push(env);
                Callee::Indirect(sig.clone())
            }
        };
        if spread {
            self.spread_arguments(args, &params, &mut operands)?;
        } else {
            for (&arg, &(convention, _)) in args.iter().zip(&params) {
                if convention == Convention::Var {
                    self.lends_shared(arg, None);
                }
                operands.extend(self.lower_argument(arg, convention)?);
            }
            for (&arg, &(convention, _)) in args.iter().zip(&params) {
                if convention == Convention::Move {
                    self.take(arg);
                }
            }
        }
        let results = self.b.emit(
            Op::Call {
                callee: target,
                args: operands,
            },
            &sig.rets,
            Some(loc),
        );
        if sig.noreturn {
            self.b.emit(Op::Unreachable, &[], None);
            return Err(Diverged);
        }
        Ok(results.first().copied())
    }

    /// The elements of the one tuple argument, as operands.
    fn spread_arguments(
        &mut self,
        args: &[ExprId],
        params: &[(Convention, Ty)],
        operands: &mut Vec<ValueId>,
    ) -> Result<(), Diverged> {
        let Some(&tuple) = args.first() else {
            return Ok(());
        };
        let value = self.lower_expr(tuple)?;
        for (at, &(convention, ty)) in params.iter().enumerate() {
            let element = self.field_of(value, 0, at as u32, ty);
            if convention != Convention::Var {
                operands.extend(element);
                continue;
            }
            // The tuple is a value, so the change is to a copy.
            operands.push(match element {
                Some(element) => {
                    let slot = self.new_slot(ty);
                    self.store_to(slot, ty, element);
                    slot
                }
                None => self.b.emit1(Op::Null, Type::Ptr, None),
            });
        }
        Ok(())
    }
}

/// Whether the conventions of a call change the argument at `at`.
pub(super) fn changes(callee: Ty, at: usize) -> bool {
    callable::callable(callee).is_some_and(|c| {
        c.parameters()
            .nth(at)
            .is_some_and(|(convention, _)| convention == Convention::Var)
    })
}
