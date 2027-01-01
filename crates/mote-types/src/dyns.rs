//! `dyn` types and the traits they can name.
//!
//! `Ty::Dyn` names the regular trait. Its arguments are a word of flags, then
//! the arguments of the trait and the types its bindings fix. A `dyn` function
//! has its signature, a `Ty::Fn`, in their place.

use std::sync::Arc;

use mote_base::{FxHashSet, StableHash, StableHasher};
use mote_db::{Cx, Participant, query};
use mote_syntax::ast::{self, AstNode};

use crate::callable;
use crate::defs::{DefMap, def_map};
use crate::generics::generics_of;
use crate::lang::Lang;
use crate::sig::{declaration, item_signature};
use crate::traits::{Predicate, elaborate, predicates_of, trait_member};
use crate::ty::{ConstType, DefId, DefKey, DefKind, Ty, TyList};

/// `+ ?Copyable`: the value is moved, and may hold what is moved.
pub const MOVABLE: u64 = 1;

/// A `dyn fn`, `dyn var fn` or `dyn move fn`.
pub const FUNCTION: u64 = 2;

/// The parts of a `dyn` type.
#[derive(Clone, Copy, Debug)]
pub struct Dyn {
    pub trait_: DefId,
    pub flags: u64,
    args: TyList,
}

impl Dyn {
    /// What follows the flags.
    pub fn args(&self) -> &[Ty] {
        &self.args.as_slice()[1..]
    }

    pub fn movable(&self) -> bool {
        self.flags & MOVABLE != 0
    }

    /// The function type of a `dyn` function.
    pub fn signature(&self) -> Option<Ty> {
        let signature = self.args().first().copied()?;
        (self.flags & FUNCTION != 0).then_some(signature)
    }

    /// What the type implements by itself, and what that fixes.
    pub fn predicate(&self, cx: &Cx<'_>, own: Ty) -> Option<Predicate> {
        let map = def_map(cx, ());
        if let Some(signature) = self.signature() {
            let callable = callable::callable(signature)?;
            let taken = match callable.params.len() {
                0 => Ty::Null,
                count => Ty::Adt(map.tuple_def(count)?, TyList::new(callable.params)),
            };
            let mut predicate = Predicate::new(self.trait_, &[own, taken]);
            predicate.bindings.push((output(&map)?, callable.ret));
            predicate.shape = Some(callable.shape);
            return Some(predicate);
        }
        let object = object_of(cx, self.trait_);
        let count = generics_of(cx, self.trait_).params.len().checked_sub(1)?;
        let (given, fixed) = self.args().split_at_checked(count)?;
        let mut args = vec![own];
        args.extend_from_slice(given);
        let mut predicate = Predicate::new(self.trait_, &args);
        let assoc = object.assoc.iter().copied();
        predicate.bindings = assoc.zip(fixed.iter().copied()).collect();
        Some(predicate)
    }
}

/// The definition of the vtable entry of `method`.
pub fn entry_def(cx: &Cx<'_>, method: DefId) -> DefId {
    cx.intern(DefKey {
        parent: Some(method),
        kind: DefKind::Entry,
        name: mote_base::intern("dyn"),
        disambiguator: 0,
    })
}

/// The method a vtable entry calls, if `def` is one.
pub fn entry_of(cx: &Cx<'_>, def: DefId) -> Option<DefId> {
    let key = cx.lookup(def);
    (key.kind == DefKind::Entry).then_some(key.parent).flatten()
}

/// The `dyn` type of the supertrait `above` of a `dyn` type, with what that
/// implements of it.
pub fn upcast(cx: &Cx<'_>, own: Ty, above: DefId) -> Option<Ty> {
    let object = dyn_of(own)?;
    let flags = object.flags;
    if let Some(signature) = object.signature() {
        return Some(dyn_type(above, flags, &[signature]));
    }
    let found = predicates(cx, own)
        .into_iter()
        .find(|p| p.trait_ == above)?;
    let mut args = found.args.as_slice().get(1..)?.to_vec();
    for &assoc in &object_of(cx, above).assoc {
        let bound = found.bindings.iter().find(|&&(at, _)| at == assoc)?;
        args.push(bound.1);
    }
    Some(dyn_type(above, flags, &args))
}

/// The type `dyn` of `trait_`.
pub fn dyn_type(trait_: DefId, flags: u64, args: &[Ty]) -> Ty {
    let mut list = vec![Ty::Len(flags, ConstType::LENGTH)];
    list.extend_from_slice(args);
    Ty::Dyn(trait_, TyList::new(&list))
}

/// The parts of `ty` if it is a `dyn` type.
pub fn dyn_of(ty: Ty) -> Option<Dyn> {
    let Ty::Dyn(trait_, args) = ty else {
        return None;
    };
    let Some(&Ty::Len(flags, _)) = args.as_slice().first() else {
        return None;
    };
    Some(Dyn {
        trait_,
        flags,
        args,
    })
}

/// What a `dyn` type implements: its trait and what that requires.
pub fn predicates(cx: &Cx<'_>, own: Ty) -> Vec<Predicate> {
    match dyn_of(own).and_then(|object| object.predicate(cx, own)) {
        Some(predicate) => elaborate(cx, std::slice::from_ref(&predicate)),
        None => Vec::new(),
    }
}

/// Whether a trait is `Call`, `CallMut` or `CallOnce`.
pub fn is_call(map: &DefMap, trait_: DefId) -> bool {
    matches!(
        map.lang_of(trait_),
        Some(Lang::Call | Lang::CallMut | Lang::CallOnce)
    )
}

/// Which of the call traits a `dyn` function type is of.
pub fn call_trait(map: &DefMap, ty: Ty) -> Option<Lang> {
    let object = dyn_of(ty)?;
    object.signature()?;
    map.lang_of(object.trait_)
}

/// `Output` of the call traits.
pub fn output(map: &DefMap) -> Option<DefId> {
    let &once = map.lang.get(&Lang::CallOnce)?;
    Some(trait_member(map, once, mote_base::intern("Output"))?.def)
}

/// A trait and its supertraits as a `dyn` type has them.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Object {
    /// The trait and its supertraits, each after its own supertraits.
    pub traits: Vec<DefId>,
    /// The associated types a `dyn` type binds, in the order of `traits`.
    pub assoc: Vec<DefId>,
}

impl StableHash for Object {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        for list in [&self.traits, &self.assoc] {
            hasher.write_u64(list.len() as u64);
            list.iter().for_each(|def| hasher.write_u32(def.index()));
        }
    }
}

fn object_cycle(_: &Cx<'_>, _: DefId, _: &[Participant]) -> Arc<Object> {
    Arc::default()
}

query! {
    /// The supertraits and associated types of a trait.
    pub struct ObjectOf as fn object_of(cx, trait_: DefId) -> Arc<Object>,
    recover = object_cycle
    {
        Arc::new(compute_object(cx, trait_))
    }
}

/// The supertraits of a trait, as it declares them.
pub fn supertraits(cx: &Cx<'_>, trait_: DefId) -> Vec<DefId> {
    let predicates = predicates_of(cx, trait_);
    let of_self = predicates
        .list
        .iter()
        .filter(|p| p.self_ty() == Ty::Param(0));
    of_self.map(|p| p.trait_).collect()
}

fn compute_object(cx: &Cx<'_>, trait_: DefId) -> Object {
    let mut traits = Vec::new();
    let mut seen = FxHashSet::default();
    // Each trait is listed once its supertraits are.
    let mut pending = vec![(trait_, false)];
    while let Some((next, ready)) = pending.pop() {
        if ready {
            traits.push(next);
        } else if seen.insert(next) {
            pending.push((next, true));
            let above = supertraits(cx, next).into_iter().rev();
            pending.extend(above.map(|t| (t, false)));
        }
    }
    let map = def_map(cx, ());
    let assoc = traits
        .iter()
        .filter_map(|&t| map.def(t))
        .flat_map(|data| data.assoc.iter().map(|&(_, def)| def))
        .filter(|&def| map.def(def).is_some_and(|d| d.kind == DefKind::AssocType))
        .collect();
    Object { traits, assoc }
}

/// What one trait gives a `dyn` type, its supertraits apart.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Safety {
    /// Why a `dyn` type cannot name the trait.
    pub problem: Option<String>,
    /// The methods it declares that a vtable holds, in order.
    pub methods: Vec<DefId>,
    /// The methods it declares `@no_dyn`.
    pub excluded: Vec<DefId>,
}

impl StableHash for Safety {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.problem.is_some().stable_hash(hasher);
        if let Some(problem) = &self.problem {
            hasher.write_u64(problem.len() as u64);
            problem.bytes().for_each(|b| hasher.write_u8(b));
        }
        for list in [&self.methods, &self.excluded] {
            hasher.write_u64(list.len() as u64);
            list.iter().for_each(|def| hasher.write_u32(def.index()));
        }
    }
}

fn safety_cycle(_: &Cx<'_>, _: DefId, _: &[Participant]) -> Arc<Safety> {
    Arc::default()
}

query! {
    /// Whether the members of one trait are object safe.
    pub struct SafetyOf as fn safety_of(cx, trait_: DefId) -> Arc<Safety>,
    recover = safety_cycle
    {
        Arc::new(compute_safety(cx, trait_))
    }
}

fn compute_safety(cx: &Cx<'_>, trait_: DefId) -> Safety {
    let map = def_map(cx, ());
    let mut safety = Safety::default();
    let Some(data) = map.def(trait_) else {
        return safety;
    };
    for &(name, def) in &data.assoc {
        if map.def(def).is_some_and(|d| d.kind == DefKind::Const) {
            let problem = format!("it has the associated constant `{}`", name.as_str());
            safety.problem.get_or_insert(problem);
        }
    }
    let object = object_of(cx, trait_);
    let params = generics_of(cx, trait_).params.len();
    for &(name, method) in &data.methods {
        let signature = item_signature(cx, method);
        let Some(function) = signature.as_fn() else {
            continue;
        };
        // A function without `self` is not called through a value.
        if function.receiver.is_none() {
            continue;
        }
        if marked_no_dyn(cx, &map, method) {
            safety.excluded.push(method);
            continue;
        }
        safety.methods.push(method);
        let mut written = function.params.iter().map(|p| p.ty).chain([function.ret]);
        let problem = if signature.generics.params.len() > params {
            format!("the method `{}` is generic", name.as_str())
        } else if written.any(|ty| names_self(ty, &object.assoc)) {
            format!("the method `{}` names `Self`", name.as_str())
        } else {
            continue;
        };
        safety.problem.get_or_insert(problem);
    }
    safety
}

/// Whether a type names `Self` other than to read a type a binding fixes.
fn names_self(ty: Ty, bound: &[DefId]) -> bool {
    if ty == Ty::Param(0) {
        return true;
    }
    let Some(list) = ty.arguments() else {
        return false;
    };
    let skipped = match ty {
        Ty::Proj(assoc, _)
            if bound.contains(&assoc) && list.as_slice().first() == Some(&Ty::Param(0)) =>
        {
            1
        }
        _ => 0,
    };
    let rest = list.as_slice().iter().skip(skipped);
    rest.copied()
        .any(|t| mote_base::stack_guard(|| names_self(t, bound)))
}

fn marked_no_dyn(cx: &Cx<'_>, map: &DefMap, method: DefId) -> bool {
    declaration(cx, map, method).is_some_and(|(_, node)| {
        node.children()
            .filter_map(ast::Attr::cast)
            .any(|a| crate::when::attr_name(&a) == "no_dyn")
    })
}
