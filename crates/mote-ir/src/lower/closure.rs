//! Closure values, their bodies and calls of them.
//!
//! A borrowing closure value holds the addresses of what it captures, and its
//! body takes the address of that value first. An owning one is the address of
//! a counted object that holds the captured values, and its body takes that. A
//! function value is the address of a body and such an object, or null.

use mote_base::{Span, Target};
use mote_db::Cx;
use mote_types::body::{ExprId, ExprKind, LocalId, TypedBody};
use mote_types::callable::{self, Closure};
use mote_types::copy::{is_move_only, needs_drop};
use mote_types::sig::{Convention, declaration_site};
use mote_types::{CheckedBody, DefId, DefMap, Ty, TyList, instance_body};

use super::{Diverged, Lowered, Lowerer, Lowering, Ref, Storage, instance_name};
use crate::ir::{Callee, CalleeRef, Op, Signature, Type, ValueId};

/// A closure body as a function: its parameters, result and captures.
pub(super) struct View {
    pub params: Vec<(Convention, Ty)>,
    pub ret: Ty,
    pub captures: Vec<LocalId>,
    pub owning: bool,
}

/// The most elements of one tuple.
const TUPLE: usize = 64;

/// The bytes of an object before its payload, and where the function that
/// destroys it is; `std.mem` lays an environment out after them.
const HEADER: u64 = 16;

/// The type of the values that an owning closure holds: a tuple of them, of
/// tuples where they are more than one holds.
pub(crate) fn held_type(map: &DefMap, captures: &[Ty]) -> Ty {
    if captures.len() <= TUPLE
        && let Some(def) = map.tuple_def(captures.len())
    {
        return Ty::Adt(def, TyList::new(captures));
    }
    let chunks: Vec<Ty> = captures.chunks(TUPLE).map(|c| held_type(map, c)).collect();
    held_type(map, &chunks)
}

/// The fields that lead to the value at `at` of `count`.
fn held_path(count: usize, at: usize) -> Vec<u32> {
    if count <= TUPLE {
        return vec![at as u32];
    }
    let mut path = held_path(count.div_ceil(TUPLE), at / TUPLE);
    path.push((at % TUPLE) as u32);
    path
}

/// The closure `def` of a body, and what it takes.
fn view(body: &TypedBody, def: mote_types::DefId) -> Option<View> {
    let at = body.closures.iter().position(|c| c.def == def)?;
    let written = body
        .exprs
        .iter()
        .find(|e| matches!(e.kind, ExprKind::Closure { index } if index as usize == at))?;
    let closure = callable::closure(written.ty)?;
    let signature = callable::callable(closure.signature)?;
    Some(View {
        params: signature.parameters().collect(),
        ret: signature.ret,
        captures: body.closures[at].captures.clone(),
        owning: closure.owning,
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
    lowerer.run(&view.params, view.ret, Some((&view.captures, view.owning)));
    lowerer.finish()
}

impl Lowerer<'_, '_> {
    /// Makes each capture the place that the environment holds or names.
    pub(super) fn bind_captures(&mut self, env: ValueId, captures: &[LocalId], owning: bool) {
        if owning {
            self.bind_held(env, captures);
            return;
        }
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

    /// The captures of an owning closure are places inside its object. A body
    /// that moves one out takes them all into locals of its own.
    fn bind_held(&mut self, env: ValueId, captures: &[LocalId]) {
        let types: Vec<Ty> = captures
            .iter()
            .map(|&l| self.body.typed.local(l).ty)
            .collect();
        let held = held_type(&self.map, &types);
        let pointer = u64::from(self.types.spec().pointer_width / 8);
        let align = self.types.layout(held).align.max(1);
        let start = (HEADER + pointer).next_multiple_of(align);
        let base = self.offset_address(env, u128::from(start));
        let once = self.moves_out_of(captures);
        for (at, (&local, &ty)) in captures.iter().zip(&types).enumerate() {
            if self.value_type(ty).is_none() {
                continue;
            }
            let address = self.held_address(base, held, &held_path(types.len(), at));
            if !once {
                self.locals[local as usize] = Storage::Indirect(address);
                continue;
            }
            let slot = self.new_slot(ty);
            if let Some(value) = self.load_from(address, ty) {
                self.store_to(slot, ty, value);
            }
            self.locals[local as usize] = Storage::Slot(slot);
            self.own(local, true);
        }
        if once {
            let env = self.number_of(env);
            self.call_runtime("mem", "closure_emptied", &[held], vec![env]);
        }
    }

    /// The address of the part at `path` of the values of type `ty` at `base`.
    fn held_address(&mut self, base: ValueId, ty: Ty, path: &[u32]) -> ValueId {
        let (mut at, mut ty) = (base, ty);
        for &field in path {
            // A part without bytes is read and written nowhere.
            at = self.field_address(ty, at, 0, field).unwrap_or(at);
            if let Ty::Adt(_, args) = ty {
                ty = args.as_slice()[field as usize];
            }
        }
        at
    }

    pub(super) fn offset_address(&mut self, ptr: ValueId, offset: u128) -> ValueId {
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

    /// `{addresses of the captures}`, or `{object that holds them}`.
    pub(super) fn closure_value(&mut self, id: ExprId, index: u32) -> Lowered {
        let captures = self.body.typed.closures[index as usize].captures.clone();
        let ty = self.ty_of(id);
        let Some(Type::Agg(agg)) = self.value_type(ty) else {
            return Ok(None);
        };
        let fields = if callable::closure(ty).is_some_and(|c| c.owning) {
            vec![self.environment_of(&captures)]
        } else {
            captures.iter().map(|&l| self.local_address(l)).collect()
        };
        Ok(Some(self.b.emit1(
            Op::Make { agg, fields },
            Type::Agg(agg),
            None,
        )))
    }

    /// A new object that holds the values of the captures: a copy of each one
    /// that is copied, and each moved one itself.
    fn environment_of(&mut self, captures: &[LocalId]) -> ValueId {
        let types: Vec<Ty> = captures
            .iter()
            .map(|&l| self.body.typed.local(l).ty)
            .collect();
        let held = held_type(&self.map, &types);
        let slot = self.new_slot(held);
        for (at, (&local, &ty)) in captures.iter().zip(&types).enumerate() {
            let Some(value) = self.read_local(local) else {
                continue;
            };
            let address = self.held_address(slot, held, &held_path(types.len(), at));
            self.store_to(address, ty, value);
            if !needs_drop(self.cx, &self.map, ty) {
                continue;
            }
            let params = &mote_types::generics_of(self.cx, self.body_instance.0).params;
            if is_move_only(self.cx, &self.map, params, ty) {
                self.set_flag(local, &[], false);
            } else {
                self.retain_at(Some(address), ty);
            }
        }
        let value = self.load_from(slot, held);
        let env = self.call_runtime("mem", "closure_new", &[held], value.into_iter().collect());
        let Some(env) = env else {
            mote_base::ice!("`closure_new` gives the object");
        };
        self.pointer_of(env)
    }

    /// The signature the body of a closure or a function value has.
    pub(super) fn code_signature(&mut self, params: &[(Convention, Ty)], ret: Ty) -> Signature {
        let mut signature = self.signature_of(params, ret);
        signature.params.insert(0, Type::Ptr);
        signature
    }

    /// The name and signature of the body of a closure.
    pub(super) fn closure_code(&mut self, closure: Closure) -> CalleeRef {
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

    /// The function value of the type `ty` whose body is `def`, as
    /// `{code, null}`.
    pub(super) fn function_constant(&mut self, def: DefId, args: TyList, ty: Ty) -> ValueId {
        let (Some(signature), Some(Type::Agg(agg))) = (callable::callable(ty), self.value_type(ty))
        else {
            mote_base::ice!("a constant function of the type {ty:?}");
        };
        let params: Vec<(Convention, Ty)> = signature.parameters().collect();
        let sig = self.code_signature(&params, signature.ret);
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, def, args);
        self.refer(name.clone(), Ref::Function((def, args)));
        let code = CalleeRef {
            name,
            sig,
            suspends: false,
        };
        let code = self.b.emit1(Op::FuncAddr(code), Type::Ptr, None);
        let env = self.b.emit1(Op::Null, Type::Ptr, None);
        let fields = vec![code, env];
        self.b.emit1(Op::Make { agg, fields }, Type::Agg(agg), None)
    }

    /// A closure as `{code, object}`; the object is null where it captures
    /// nothing.
    pub(super) fn function_of(&mut self, id: ExprId, closure: ExprId) -> Lowered {
        let Some(written) = callable::closure(self.ty_of(closure)) else {
            mote_base::ice!("a function value of something that is not a closure");
        };
        let value = self.lower_expr(closure)?;
        let code = self.closure_code(written);
        let ty = self.ty_of(id);
        let Some(Type::Agg(agg)) = self.value_type(ty) else {
            mote_base::ice!("a function value takes no bytes");
        };
        let code = self.b.emit1(Op::FuncAddr(code), Type::Ptr, None);
        let env = match value {
            Some(value) if written.owning => {
                // The function value takes the closure's reference.
                self.take(closure);
                self.b.emit1(
                    Op::Extract {
                        agg: value,
                        index: 0,
                    },
                    Type::Ptr,
                    None,
                )
            }
            _ => self.b.emit1(Op::Null, Type::Ptr, None),
        };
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

    /// The object of the owning closure `callee`. One that changes what it
    /// holds is given an object of its own first.
    fn held_environment(&mut self, callee: ExprId, closure: Closure) -> Result<ValueId, Diverged> {
        if closure.mutates {
            let Some(place) = self.lower_argument(callee, Convention::Var)? else {
                mote_base::ice!("a closure that changes what it holds has no place");
            };
            let held = held_type(&self.map, closure.captures);
            self.call_runtime("mem", "closure_isolate", &[held], vec![place]);
            let load = Op::Load {
                ptr: place,
                align: u64::from(self.types.spec().pointer_width / 8),
            };
            return Ok(self.b.emit1(load, Type::Ptr, None));
        }
        let Some(value) = self.lower_expr(callee)? else {
            mote_base::ice!("an owning closure takes no bytes");
        };
        let op = Op::Extract {
            agg: value,
            index: 0,
        };
        Ok(self.b.emit1(op, Type::Ptr, None))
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
        let object = mote_types::dyns::call_trait(&self.map, ty);
        let target = match callable::closure(ty) {
            None if object.is_some() => {
                let (code, data) = self.dyn_function(callee, ty)?;
                operands.push(code);
                operands.push(data);
                Callee::Indirect(sig.clone())
            }
            Some(closure) => {
                let env = if closure.owning {
                    self.held_environment(callee, closure)?
                } else {
                    self.environment(callee, !closure.captures.is_empty())?
                };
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
                self.lends_shared(arg, None, convention);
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
