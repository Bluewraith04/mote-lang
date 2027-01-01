//! `dyn` values: `{vtable, data}`. The data is a class object, or a counted
//! cell laid out as that of a box.

use mote_base::{Span, StableHasher};
use mote_db::Cx;
use mote_types::body::ExprId;
use mote_types::callable;
use mote_types::copy::{is_move_only, needs_drop};
use mote_types::dyns::{
    call_trait, dyn_of, entry_def, entry_of, is_call, object_of, safety_of, supertraits, upcast,
};
use mote_types::lang::Lang;
use mote_types::sig::{Convention, FnSig, SigKind};
use mote_types::traits::trait_member;
use mote_types::ty::{DefId, IntTy};
use mote_types::typecheck::dispatch;
use mote_types::{DefMap, Ty, TyList, def_map, instance_body, item_signature};

use super::closure::held_type;
use super::{Diverged, Lowerer, Lowering, Ref, Val, concrete, declared_params, instance_name};
use crate::ir::{
    Address, Callee, CalleeRef, Global, GlobalId, GlobalKind, Op, Reloc, Signature, Type, ValueId,
};
use crate::mono::Instance;

/// The words before the methods, not counting the id of the type.
const FIXED_WORDS: u64 = 5;

/// The bytes of the id of a type.
const ID_BYTES: u64 = 8;

/// What the vtable of one type as one `dyn` type holds.
pub(crate) struct Vtable {
    /// Drops the value and frees what the data word refers to.
    pub(crate) destroy: Instance,
    /// Makes a second cell; none for a class or a move-only value.
    pub(crate) clone: Option<Instance>,
    /// What each method slot calls, supertraits first.
    pub(crate) methods: Vec<Instance>,
    /// The `dyn` types of the direct supertraits.
    pub(crate) above: Vec<Ty>,
}

impl Vtable {
    /// The functions the table names.
    pub(crate) fn functions(&self) -> impl Iterator<Item = Instance> + '_ {
        let glue = [Some(self.destroy), self.clone];
        glue.into_iter()
            .flatten()
            .chain(self.methods.iter().copied())
    }
}

/// Whether a call of `def` at `args` goes through a vtable.
pub(crate) fn is_virtual(cx: &Cx<'_>, map: &DefMap, def: DefId, args: TyList) -> bool {
    let owner = map.def(def).and_then(|d| d.owner);
    let Some(&own @ Ty::Dyn(..)) = args.as_slice().first() else {
        return false;
    };
    mote_types::dyns::predicates(cx, own)
        .iter()
        .any(|p| Some(p.trait_) == owner)
}

/// The methods a vtable of `trait_` holds, in the order of their slots.
fn slots(cx: &Cx<'_>, trait_: DefId) -> Vec<DefId> {
    let traits = object_of(cx, trait_);
    let methods = traits.traits.iter().flat_map(|&t| {
        let safety = safety_of(cx, t);
        safety.methods.clone()
    });
    methods.collect()
}

/// The direct supertraits to go through from `from` to reach `to`.
fn path_to(cx: &Cx<'_>, from: DefId, to: DefId) -> Vec<DefId> {
    // Each trait found, and the one it was found from.
    let mut found = vec![(from, 0)];
    let mut at = 0;
    while at < found.len() && found[at].0 != to {
        for above in supertraits(cx, found[at].0) {
            if !found.iter().any(|&(t, _)| t == above) {
                found.push((above, at));
            }
        }
        at += 1;
    }
    let mut path = Vec::new();
    while at > 0 && at < found.len() {
        path.push(found[at].0);
        at = found[at].1;
    }
    path.reverse();
    path
}

fn std_instance(map: &DefMap, name: &str, ty: Ty) -> Instance {
    let Some(def) = map.std_item("mem", name) else {
        mote_base::ice!("`std.mem` has no `{name}`");
    };
    (def, TyList::new(&[ty]))
}

/// The vtable of a value of the type `held` as the `dyn` type `own`.
pub(crate) fn vtable(cx: &Cx<'_>, map: &DefMap, held: Ty, own: Ty) -> Vtable {
    let class = matches!(held, Ty::Adt(def, _) if map.is_class(def));
    let destroy = if class {
        "class_destroy"
    } else {
        "box_destroy"
    };
    let clone =
        (!class && !is_move_only(cx, map, &[], held)).then(|| std_instance(map, "dyn_clone", held));
    let implemented = mote_types::dyns::predicates(cx, own);
    let signature = dyn_of(own).and_then(|object| object.signature());
    let methods = dyn_of(own)
        .map(|object| slots(cx, object.trait_))
        .unwrap_or_default()
        .into_iter()
        .map(|method| {
            // A function has no method of its own: the entry calls its body.
            if let Some(signature) = signature {
                return (entry_def(cx, method), TyList::new(&[held, signature]));
            }
            let owner = map.def(method).and_then(|d| d.owner);
            let of = implemented.iter().find(|p| Some(p.trait_) == owner);
            let Some(of) = of else {
                mote_base::ice!("a method of a trait that the `dyn` type does not implement");
            };
            let mut args = vec![held];
            args.extend_from_slice(&of.args.as_slice()[1..]);
            let (member, args) = dispatch(cx, map, method, TyList::new(&args));
            if class {
                (member, args)
            } else {
                (entry_def(cx, member), args)
            }
        })
        .collect();
    let above = dyn_of(own)
        .map(|object| supertraits(cx, object.trait_))
        .unwrap_or_default()
        .into_iter()
        .filter_map(|t| upcast(cx, own, t))
        .collect();
    Vtable {
        destroy: std_instance(map, destroy, held),
        clone,
        methods,
        above,
    }
}

/// The signature of a method as a function of `std` or of the program, and
/// its declared parameters.
fn method_signature(cx: &Cx<'_>, (def, args): Instance) -> FnSig {
    let signature = item_signature(cx, def);
    let SigKind::Fn(sig) = &signature.kind else {
        mote_base::ice!("a method that is not a function");
    };
    concrete(cx, sig.substitute(args.as_slice()))
}

impl Lowerer<'_, '_> {
    /// What a vtable slot is called as: the method with the data word in place
    /// of its receiver.
    pub(super) fn slot_signature(&mut self, sig: &FnSig) -> Signature {
        let declared = self.effective(&declared_params(sig), sig.ret);
        let mut ir = self.signature_of(&declared[1..], sig.ret);
        ir.params.insert(0, Type::Ptr);
        ir
    }

    fn word_bytes(&self) -> u64 {
        u64::from(self.types.spec().pointer_width / 8)
    }

    /// The word of a vtable at `index`, as a pointer.
    fn vtable_word(&mut self, table: ValueId, index: u64) -> ValueId {
        let at = self.offset_address(table, u128::from(index * self.word_bytes()));
        let load = Op::Load {
            ptr: at,
            align: self.word_bytes(),
        };
        self.b.emit1(load, Type::Ptr, None)
    }

    /// The index of the first method of a vtable.
    fn first_method(&self) -> u64 {
        FIXED_WORDS + ID_BYTES / self.word_bytes()
    }

    /// The code of the method `method` in the vtable `table` of `own`.
    fn method_code(&mut self, table: ValueId, own: Ty, method: DefId) -> ValueId {
        let slot = dyn_of(own).and_then(|object| {
            slots(self.cx, object.trait_)
                .iter()
                .position(|&m| m == method)
        });
        let Some(slot) = slot else {
            mote_base::ice!("a method that has no slot");
        };
        let index = self.first_method() + slot as u64;
        self.vtable_word(table, index)
    }

    /// The `dyn` value `value` of the type `held` as the type `own`, of the
    /// same trait or a supertrait: the data, and a vtable the first one names.
    pub(super) fn dyn_upcast(&mut self, own: Ty, held: Ty, value: Val) -> Val {
        let (Some(from), Some(to)) = (dyn_of(held), dyn_of(own)) else {
            mote_base::ice!("a conversion of {held:?} to {own:?}");
        };
        if from.trait_ == to.trait_ {
            return value;
        }
        let (Some(value), Some(Type::Agg(agg))) = (value, self.value_type(own)) else {
            mote_base::ice!("a `dyn` value without its two words");
        };
        let mut part = |index| {
            let extract = Op::Extract { agg: value, index };
            self.b.emit1(extract, Type::Ptr, None)
        };
        let (mut table, data) = (part(0), part(1));
        let mut at = from.trait_;
        for next in path_to(self.cx, from.trait_, to.trait_) {
            let above = supertraits(self.cx, at);
            let Some(index) = above.iter().position(|&t| t == next) else {
                mote_base::ice!("a supertrait that is not direct");
            };
            let methods = slots(self.cx, at).len() as u64;
            table = self.vtable_word(table, self.first_method() + methods + index as u64);
            at = next;
        }
        let fields = vec![table, data];
        Some(self.b.emit1(Op::Make { agg, fields }, Type::Agg(agg), None))
    }

    /// The code and the data word that a call of `method` on a `dyn` value of
    /// `own` takes. `receiver` is the value, or its address for `var self`.
    pub(super) fn dyn_target(
        &mut self,
        receiver: ValueId,
        convention: Convention,
        own: Ty,
        method: DefId,
    ) -> (ValueId, ValueId) {
        let (table, data) = if convention == Convention::Var {
            let table = Op::Load {
                ptr: receiver,
                align: self.word_bytes(),
            };
            let table = self.b.emit1(table, Type::Ptr, None);
            let data = self.offset_address(receiver, u128::from(self.word_bytes()));
            (table, data)
        } else {
            let mut part = |index| {
                let extract = Op::Extract {
                    agg: receiver,
                    index,
                };
                self.b.emit1(extract, Type::Ptr, None)
            };
            (part(0), part(1))
        };
        (self.method_code(table, own, method), data)
    }

    /// A `dyn` value of the type `own` that holds `value`, of the type `held`.
    pub(super) fn dyn_make(&mut self, own: Ty, held: Ty, value: Val) -> Val {
        let table = self.vtable_global(held, own);
        let data = if matches!(held, Ty::Adt(def, _) if self.map.is_class(def)) {
            value
        } else {
            let args = value.into_iter().collect();
            let cell = self.call_runtime("mem", "dyn_cell", &[held], args);
            cell.map(|cell| self.pointer_of(cell))
        };
        let table = self.b.emit1(Op::GlobalAddr(table), Type::Ptr, None);
        let (Some(data), Some(Type::Agg(agg))) = (data, self.value_type(own)) else {
            mote_base::ice!("a `dyn` value without its two words");
        };
        let fields = vec![table, data];
        Some(self.b.emit1(Op::Make { agg, fields }, Type::Agg(agg), None))
    }

    /// The function `instance` of the signature `sig`, to be addressed.
    fn named(&mut self, instance: Instance, sig: Signature) -> Address {
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, instance.0, instance.1);
        self.refer(name.clone(), Ref::Function(instance));
        Address::Function(CalleeRef {
            name,
            sig,
            suspends: false,
        })
    }

    /// The static vtable of `held` as `own`, with the tables it refers to.
    fn vtable_global(&mut self, held: Ty, own: Ty) -> GlobalId {
        let map = self.map.clone();
        let mut hasher = StableHasher::new();
        let named = super::argument_names(&map, TyList::new(&[held, own]));
        hasher.write_bytes(named.as_bytes());
        let symbol = format!(".vtable{:016x}", hasher.finish().low64());
        if let Some(&known) = self.vtables.get(&symbol) {
            return known;
        }
        let table = vtable(self.cx, &map, held, own);
        let width = self.word_bytes();
        let layout = self.types.layout(held);
        let id = crate::mangle::type_id(&map, held);

        let mut bytes = vec![0; width as usize];
        bytes.extend(&layout.size.to_le_bytes()[..width as usize]);
        bytes.extend(&layout.align.to_le_bytes()[..width as usize]);
        bytes.extend(id.to_le_bytes());
        // The clone and the share words.
        bytes.resize(bytes.len() + 2 * width as usize, 0);

        let mut relocs = Vec::new();
        let mut put = |offset: u64, target: Address| relocs.push(Reloc { offset, target });
        let number = (Convention::Read, Ty::Int(IntTy::USize));
        let glue = self.signature_of(&[number], Ty::Null);
        let destroy = self.named(table.destroy, glue);
        put(0, destroy);
        if let Some(clone) = table.clone {
            let sig = self.signature_of(&[number], Ty::Int(IntTy::USize));
            let clone = self.named(clone, sig);
            put(3 * width + ID_BYTES, clone);
        }
        let mut offset = bytes.len() as u64;
        for &slot in &table.methods {
            let sig = match dyn_of(own).and_then(|object| object.signature()) {
                Some(signature) => self.function_slot(signature),
                None => {
                    let method = entry_of(self.cx, slot.0).map_or(slot, |of| (of, slot.1));
                    let sig = method_signature(self.cx, method);
                    self.slot_signature(&sig)
                }
            };
            let code = self.named(slot, sig);
            put(offset, code);
            offset += width;
        }
        for &above in &table.above {
            let inner = mote_base::stack_guard(|| self.vtable_global(held, above));
            let inner = self.b.f.globals[inner.index()].symbol.clone();
            put(offset, Address::Global(inner));
            offset += width;
        }
        bytes.resize(offset as usize, 0);
        let id = GlobalId(self.b.f.globals.len() as u32);
        self.vtables.insert(symbol.clone(), id);
        self.b.f.globals.push(Global {
            symbol,
            kind: GlobalKind::Vtable,
            align: ID_BYTES,
            bytes,
            relocs,
        });
        id
    }

    /// What a slot of a `dyn` function is called as: the data word, then the
    /// parameters.
    fn function_slot(&mut self, signature: Ty) -> Signature {
        let (params, ret) = parameters(signature);
        let params = self.effective(&params, ret);
        let mut ir = self.code_signature(&params, ret);
        ir.noreturn = ret == Ty::Never;
        ir
    }

    /// The code and the data word that a call of the `dyn` function `callee`
    /// takes; a `move fn` is given away.
    pub(super) fn dyn_function(
        &mut self,
        callee: ExprId,
        own: Ty,
    ) -> Result<(ValueId, ValueId), Diverged> {
        let (name, convention) = match call_trait(&self.map, own) {
            Some(Lang::CallMut) => ("call_mut", Convention::Var),
            Some(Lang::CallOnce) => ("call_once", Convention::Move),
            _ => ("call", Convention::Read),
        };
        let method = dyn_of(own)
            .and_then(|o| trait_member(&self.map, o.trait_, mote_base::intern(name)))
            .map(|d| d.def);
        let (Some(method), Some(receiver)) = (method, self.lower_argument(callee, convention)?)
        else {
            mote_base::ice!("a `dyn` function that cannot be called");
        };
        if convention == Convention::Move {
            self.take(callee);
        }
        Ok(self.dyn_target(receiver, convention, own, method))
    }

    /// The body of a vtable entry: finds the value in the cell of the data
    /// word and calls `method` with it.
    fn entry(&mut self, method: Instance) {
        let owner = self.map.def(method.0).and_then(|d| d.owner);
        if owner.is_some_and(|t| is_call(&self.map, t))
            && let &[held, signature] = method.1.as_slice()
        {
            self.function_entry(method.0, held, signature);
            return;
        }
        let sig = method_signature(self.cx, method);
        let Some((written, held)) = sig.receiver else {
            mote_base::ice!("a vtable entry of a function without `self`");
        };
        let declared = self.effective(&declared_params(&sig), sig.ret);
        self.b.f.sig = self.slot_signature(&sig);
        let params = self.b.f.sig.params.clone();
        let entry = self.b.create_block();
        self.b.seal(entry);
        self.b.switch_to(entry);
        let given: Vec<ValueId> = params
            .iter()
            .map(|&ty| self.b.f.add_param(entry, ty))
            .collect();
        let data = given[0];
        let receiver = match written {
            Convention::Read => {
                let number = self.number_of(data);
                let at = self.call_runtime("mem", "dyn_value", &[held], vec![number]);
                match (at, declared[0].0) {
                    (at, Convention::Var) => at,
                    (Some(at), _) => self.load_from(at, held),
                    (None, _) => None,
                }
            }
            // The data word is lent, so that a shared cell can be replaced.
            Convention::Var => self.call_runtime("mem", "dyn_unshare", &[held], vec![data]),
            Convention::Move => {
                let slot = self.new_slot(Ty::Int(IntTy::USize));
                let number = self.number_of(data);
                self.store_to(slot, Ty::Int(IntTy::USize), number);
                self.call_runtime("mem", "dyn_take", &[held], vec![slot])
            }
        };
        let mut ir = self.signature_of(&declared, sig.ret);
        ir.noreturn = sig.ret == Ty::Never;
        let args = receiver
            .into_iter()
            .chain(given[1..].iter().copied())
            .collect();
        let Address::Function(callee) = self.named(method, ir.clone()) else {
            mote_base::ice!("a method is a function");
        };
        let op = Op::Call {
            callee: Callee::Direct(callee),
            args,
        };
        let results = self.b.emit(op, &ir.rets, None);
        if ir.noreturn {
            self.b.emit(Op::Unreachable, &[], None);
        } else {
            self.b.emit(Op::Ret(results.to_vec()), &[], None);
        }
    }
}

/// The parameters and result of a function type or closure.
pub(crate) fn parameters(ty: Ty) -> (Vec<(Convention, Ty)>, Ty) {
    let Some(found) = callable::callable(ty) else {
        mote_base::ice!("a `dyn` function without a signature");
    };
    (found.parameters().collect(), found.ret)
}

/// Whether the entry drops an argument: one a `dyn` function takes over and
/// its function only reads.
pub(crate) fn discards(
    cx: &Cx<'_>,
    map: &DefMap,
    (given, ty): (Convention, Ty),
    read: Convention,
) -> bool {
    given == Convention::Move && read == Convention::Read && needs_drop(cx, map, ty)
}

impl Lowerer<'_, '_> {
    /// The body of the vtable entry of `method` for a function: finds the
    /// closure or function value in the cell and calls it.
    fn function_entry(&mut self, method: DefId, held: Ty, signature: Ty) {
        let lang = self.map.def(method).map(|d| d.name.as_str());
        let closure = callable::closure(held);
        let mutates = closure.is_some_and(|c| c.mutates);
        let once = lang == Some("call_once");
        let lent = lang == Some("call_mut");
        self.b.f.sig = self.function_slot(signature);
        let params = self.b.f.sig.params.clone();
        let entry = self.b.create_block();
        self.b.seal(entry);
        self.b.switch_to(entry);
        let given: Vec<ValueId> = params
            .iter()
            .map(|&ty| self.b.f.add_param(entry, ty))
            .collect();
        let data = given[0];
        let number = Ty::Int(IntTy::USize);

        // Where the closure or function value is, and the word to let go of.
        let mut held_in = None;
        let place = if lent && mutates {
            self.call_runtime("mem", "dyn_unshare", &[held], vec![data])
        } else {
            let word = if lent {
                let load = Op::Load {
                    ptr: data,
                    align: self.word_bytes(),
                };
                self.b.emit1(load, Type::Ptr, None)
            } else {
                data
            };
            let word = self.number_of(word);
            if once && mutates {
                let slot = self.new_slot(number);
                self.store_to(slot, number, word);
                held_in = Some(slot);
                self.call_runtime("mem", "dyn_unshare", &[held], vec![slot])
            } else {
                if once {
                    let slot = self.new_slot(number);
                    self.store_to(slot, number, word);
                    held_in = Some(slot);
                }
                self.call_runtime("mem", "dyn_value", &[held], vec![word])
            }
        };

        let (given_as, ret) = parameters(signature);
        let (taken_written, _) = parameters(held);
        let taken_as = self.effective(&taken_written, ret);
        let mut target_sig = self.code_signature(&taken_as, ret);
        target_sig.noreturn = ret == Ty::Never;
        let mut operands = Vec::new();
        let callee = match closure {
            Some(closure) => {
                if mutates && closure.owning {
                    let types = [held_type(&self.map, closure.captures)];
                    if let Some(place) = place {
                        self.call_runtime("mem", "closure_isolate", &types, vec![place]);
                    }
                }
                let env = match (place, self.value_type(held)) {
                    (Some(place), Some(_)) => {
                        let load = Op::Load {
                            ptr: place,
                            align: self.word_bytes(),
                        };
                        self.b.emit1(load, Type::Ptr, None)
                    }
                    _ => self.b.emit1(Op::Null, Type::Ptr, None),
                };
                operands.push(env);
                Callee::Direct(self.closure_code(closure))
            }
            None => {
                let value = place.and_then(|place| self.load_from(place, held));
                let Some(value) = value else {
                    mote_base::ice!("a function value takes no bytes");
                };
                let [code, env] = [0, 1].map(|index| {
                    let op = Op::Extract { agg: value, index };
                    self.b.emit1(op, Type::Ptr, None)
                });
                operands.push(code);
                operands.push(env);
                Callee::Indirect(target_sig.clone())
            }
        };

        // An argument that is taken over and only read is dropped afterwards.
        let slot_as = self.effective(&given_as, ret);
        let mut words = given[1..].iter().copied();
        let mut discarded = Vec::new();
        let pairs = given_as
            .iter()
            .zip(&slot_as)
            .zip(&taken_written)
            .zip(&taken_as);
        for (((&(given_by, ty), &(slot, _)), &(read_by, _)), &(taken, _)) in pairs {
            if self.param_type(slot, ty).is_none() {
                continue;
            }
            let Some(mut value) = words.next() else {
                mote_base::ice!("a slot with too few parameters");
            };
            match (slot == Convention::Var, taken == Convention::Var) {
                (true, false) => {
                    let Some(loaded) = self.load_from(value, ty) else {
                        continue;
                    };
                    value = loaded;
                }
                (false, true) => {
                    let at = self.new_slot(ty);
                    self.store_to(at, ty, value);
                    value = at;
                }
                _ => {}
            }
            operands.push(value);
            if discards(self.cx, &self.map, (given_by, ty), read_by) {
                discarded.push((ty, value));
            }
        }
        let op = Op::Call {
            callee,
            args: operands,
        };
        let results = self.b.emit(op, &target_sig.rets, None);
        if target_sig.noreturn {
            self.b.emit(Op::Unreachable, &[], None);
            return;
        }
        let results = results.to_vec();
        for (ty, value) in discarded {
            self.call_runtime("mem", "dyn_discard", &[ty], vec![value]);
        }
        if let Some(slot) = held_in
            && let Some(word) = self.load_from(slot, number)
        {
            self.call_runtime("mem", "dyn_done", &[held], vec![word]);
        }
        self.b.emit(Op::Ret(results), &[], None);
    }
}

/// Lowers the vtable entry `def` of the method it is named for, with what each
/// name it calls stands for where compile time code runs it.
pub(super) fn lower_entry(
    cx: &Cx<'_>,
    (def, args): Instance,
    method: DefId,
    target: mote_base::Target,
    comptime: bool,
) -> (Lowering, Vec<(String, Ref)>) {
    let map = def_map(cx, ());
    let body = instance_body(cx, (method, args));
    let Some((file, offset)) = mote_types::sig::declaration_site(cx, &map, method) else {
        mote_base::ice!("a method without a declaration");
    };
    let name = instance_name(cx, &map, def, args);
    let at = Span::new(file, offset, offset);
    let mut lowerer = Lowerer::new(cx, target, &name, body, (method, args), at);
    lowerer.refs = comptime.then(Vec::new);
    lowerer.entry((method, args));
    lowerer.finish()
}
