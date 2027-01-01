//! Whether a type implements a trait, and what its associated types are.
//!
//! Bounds in scope answer first, then the conformances of the trait. Headers
//! of conformances never overlap, so a goal without variables has at most one
//! conformance and the search never backtracks.

use std::sync::Arc;

use mote_base::{StableHash, StableHasher};
use mote_db::{Cx, query};

use crate::callable;
use crate::defs::DefMap;
use crate::generics::generics_of;
use crate::infer::{InferTable, VarKind};
use crate::lang::Lang;
use crate::markers::Marker;
use crate::traits::{Predicate, assoc_info, conformance, head, impls_of, predicates_of};
use crate::ty::ConstType;
use crate::ty::{DefId, Ty, TyList};

/// The deepest chain of goals one goal needs.
const DEPTH: usize = 128;

/// How a goal is met.
#[derive(Clone, Debug)]
pub enum Source {
    /// A bound in scope.
    Bound(Predicate),
    /// A conformance at these arguments.
    Conformance(DefId, Vec<Ty>),
    /// The compiler, to a scalar type, which is what an operator gives.
    BuiltIn(Ty),
}

/// Why a goal is not met, with the goal that failed.
#[derive(Clone, Debug)]
pub enum Failure {
    Unmet(Predicate),
    /// More is to be learned about the types first.
    Ambiguous,
    Cycle(Predicate),
    Overflow(Predicate),
}

pub struct Solver<'a, 'db> {
    pub cx: &'a Cx<'db>,
    /// The elaborated bounds in scope.
    pub env: &'a [Predicate],
    /// The goals being proved.
    stack: Vec<(DefId, TyList)>,
    /// Whether an associated type led back to itself.
    pub cycled: bool,
}

impl<'a, 'db> Solver<'a, 'db> {
    pub fn new(cx: &'a Cx<'db>, env: &'a [Predicate]) -> Solver<'a, 'db> {
        Solver {
            cx,
            env,
            stack: Vec::new(),
            cycled: false,
        }
    }

    /// The type with its associated types replaced by what they stand for. A
    /// projection that nothing fixes stays.
    pub fn normalize(&mut self, table: &mut InferTable, ty: Ty) -> Ty {
        let ty = table.resolve(ty);
        let Some(list) = ty.arguments() else {
            return ty;
        };
        if !matches!(ty, Ty::Proj(..) | Ty::Code(..)) && !list.has_projections() {
            return ty;
        }
        let types: Vec<Ty> = list
            .as_slice()
            .iter()
            .map(|&t| mote_base::stack_guard(|| self.normalize(table, t)))
            .collect();
        let ty = ty.with_arguments(TyList::new(&types));
        if let Ty::Code(code, args) = ty {
            // Code runs once every argument is known; one that fails stays.
            if args.as_slice().contains(&Ty::Error) {
                return Ty::Error;
            }
            if args.has_vars() || args.has_params() {
                return ty;
            }
            let of = ConstType::of(code.ty()).unwrap_or(ConstType::LENGTH);
            return code
                .run(self.cx, args)
                .map_or(ty, |value| Ty::Len(value, of));
        }
        let Ty::Proj(assoc, args) = ty else {
            return ty;
        };
        // A projection of a type that is not known waits for it.
        if args
            .as_slice()
            .first()
            .is_some_and(|&t| matches!(table.resolve(t), Ty::Var(_)))
        {
            return ty;
        }
        self.project(table, assoc, args).unwrap_or(ty)
    }

    fn project(&mut self, table: &mut InferTable, assoc: DefId, args: TyList) -> Option<Ty> {
        let map = crate::defs::def_map(self.cx, ());
        let trait_ = map.def(assoc)?.owner?;
        let goal = Predicate {
            trait_,
            args,
            bindings: Vec::new(),
            shape: None,
        };
        if self.stack.len() >= DEPTH || self.stack.contains(&(assoc, args)) {
            self.cycled = true;
            return Some(Ty::Error);
        }
        self.stack.push((assoc, args));
        let found = match self.prove(table, &goal) {
            Ok(Source::Bound(bound)) => {
                let fixed = bound.bindings.iter().find(|(a, _)| *a == assoc);
                fixed.map(|&(_, ty)| ty)
            }
            Ok(Source::Conformance(extend, of)) => {
                let header = conformance(self.cx, extend)?;
                let written = header.types.iter().find(|(a, _)| *a == assoc);
                written.map(|&(_, ty)| ty.substitute(&of))
            }
            Ok(Source::BuiltIn(output)) => Some(output),
            Err(_) => None,
        };
        let found = found.map(|ty| self.normalize(table, ty));
        self.stack.pop();
        found
    }

    /// Finds what makes the goal hold, fixing variables where only one answer
    /// is possible.
    pub fn prove(&mut self, table: &mut InferTable, goal: &Predicate) -> Result<Source, Failure> {
        let args: Vec<Ty> = goal
            .args
            .as_slice()
            .iter()
            .map(|&t| self.normalize(table, t))
            .collect();
        let goal = Predicate {
            trait_: goal.trait_,
            args: TyList::new(&args),
            bindings: goal.bindings.clone(),
            shape: goal.shape,
        };
        if args.contains(&Ty::Error) {
            return Err(Failure::Ambiguous);
        }
        let zonked = TyList::new(&args.iter().map(|&t| table.zonk(t)).collect::<Vec<_>>());
        let key = (goal.trait_, zonked);
        if self.stack.contains(&key) {
            return Err(Failure::Cycle(goal));
        }
        if self.stack.len() >= DEPTH {
            return Err(Failure::Overflow(goal));
        }
        self.stack.push(key);
        let found = self.candidates(table, &goal);
        self.stack.pop();
        found
    }

    fn candidates(&mut self, table: &mut InferTable, goal: &Predicate) -> Result<Source, Failure> {
        let bounds = self.bounds_for(table, goal);
        match &bounds[..] {
            [] => {}
            [bound] => {
                unify_all(table, goal.args, bound.args);
                return Ok(Source::Bound(bound.clone()));
            }
            _ => return Err(Failure::Ambiguous),
        }

        let args = TyList::new(
            &goal
                .args
                .as_slice()
                .iter()
                .map(|&t| table.zonk(t))
                .collect::<Vec<_>>(),
        );
        // What fits a goal with nothing open is the same wherever it is asked.
        let fitting = if args.as_slice().iter().all(|&t| is_closed(t)) {
            matching(self.cx, (goal.trait_, args)).0.clone()
        } else {
            fits(self.cx, table, goal.trait_, goal.args)
        };
        let unknown = args.as_slice().iter().any(|&t| matches!(t, Ty::Var(_)));
        match fitting[..] {
            [] => self
                .built_in(table, goal)
                .ok_or_else(|| Failure::Unmet(goal.clone())),
            [extend] => self.apply(table, goal, extend),
            _ if unknown => Err(Failure::Ambiguous),
            // Of two blocks that may both be declared, the one for every
            // type never holds for a type that has a block of its own. Other
            // overlaps are reported where they are declared.
            [first, ..] => {
                let own = fitting.iter().copied().find(|&extend| {
                    conformance(self.cx, extend)
                        .is_some_and(|c| !matches!(c.self_ty(), Ty::Param(_)))
                });
                self.apply(table, goal, own.unwrap_or(first))
            }
        }
    }

    /// A trait the compiler gives to a scalar type.
    fn built_in(&mut self, table: &mut InferTable, goal: &Predicate) -> Option<Source> {
        let map = crate::defs::def_map(self.cx, ());
        if let Some(marker) = Marker::of(&map, goal.trait_) {
            let of = table.resolve(goal.self_ty());
            return self
                .implied(table, &map, marker, of)
                .then_some(Source::BuiltIn(of));
        }
        let lang = map.lang_of(goal.trait_)?;
        let of = table.resolve(goal.self_ty());
        if matches!(lang, Lang::Call | Lang::CallMut | Lang::CallOnce) {
            return call(&map, table, lang, of, goal);
        }
        // A literal is given what every number of its class has.
        let class = match table.kind(of) {
            Some(VarKind::Int | VarKind::Float) => table.default_of(of),
            _ => of,
        };
        let rhs = goal.args.as_slice().get(1).map(|&t| table.resolve(t));
        let known = rhs.filter(|t| !matches!(t, Ty::Var(_)));
        if !lang.built_in(class, known) {
            return None;
        }
        // An operand whose type nothing has said has that of the other.
        if let Some(var @ Ty::Var(_)) = rhs {
            let shift = lang.built_in(of, Some(Ty::INT)) && of != Ty::INT;
            let other = if shift { table.default_of(var) } else { of };
            if !table.try_unify(var, other) {
                return None;
            }
        }
        Some(Source::BuiltIn(of))
    }

    /// Whether another marker gives `marker` to `of`: `Pod` is `FromBytes`
    /// with `IntoBytes`, and `FromBytes` gives `TryFromBytes`.
    fn implied(&mut self, table: &mut InferTable, map: &DefMap, marker: Marker, of: Ty) -> bool {
        let mut proved = |marker: Marker| {
            marker
                .goal(map, of)
                .and_then(|goal| self.prove(table, &goal).ok())
        };
        match marker {
            Marker::Pod => {
                proved(Marker::FromBytes).is_some() && proved(Marker::IntoBytes).is_some()
            }
            // A block that gives `Pod` gives both.
            Marker::FromBytes | Marker::IntoBytes => {
                matches!(proved(Marker::Pod), Some(Source::Conformance(..)))
            }
            Marker::TryFromBytes => proved(Marker::FromBytes).is_some(),
            Marker::Unaligned => false,
        }
    }

    /// The bounds in scope that could be the goal, each once.
    fn bounds_for(&mut self, table: &mut InferTable, goal: &Predicate) -> Vec<Predicate> {
        let env = self.env;
        let mut found: Vec<Predicate> = Vec::new();
        let self_ty = table.resolve(goal.self_ty());
        // The bounds of an associated type hold wherever it is named.
        let declared = match self_ty {
            Ty::Proj(assoc, args) => {
                let info = assoc_info(self.cx, assoc);
                let bounds: Vec<Predicate> = info
                    .bounds
                    .iter()
                    .map(|p| p.substitute(args.as_slice()))
                    .collect();
                crate::traits::elaborate(self.cx, &bounds)
            }
            // A `dyn` type implements its trait and what that requires.
            Ty::Dyn(..) => crate::dyns::predicates(self.cx, self_ty),
            _ => Vec::new(),
        };
        for bound in env.iter().chain(&declared) {
            if bound.trait_ != goal.trait_ {
                continue;
            }
            // `fn(T)` and `fn(var T)` take their arguments differently.
            if matches!((goal.shape, bound.shape), (Some(a), Some(b)) if a != b) {
                continue;
            }
            // A variable is not fixed by a bound on another type.
            if matches!(self_ty, Ty::Var(_)) && !matches!(bound.self_ty(), Ty::Var(_)) {
                continue;
            }
            let snapshot = table.snapshot();
            if unify_all(table, goal.args, bound.args)
                && !found.iter().any(|f| f.args == bound.args)
            {
                found.push(bound.clone());
            }
            table.rollback(snapshot);
        }
        found
    }

    /// Commits to the one conformance that fits and proves what it asks.
    fn apply(
        &mut self,
        table: &mut InferTable,
        goal: &Predicate,
        extend: DefId,
    ) -> Result<Source, Failure> {
        let Some(header) = conformance(self.cx, extend) else {
            return Err(Failure::Unmet(goal.clone()));
        };
        let count = generics_of(self.cx, extend).params.len();
        let open: Vec<Ty> = (0..count).map(|_| table.fresh(VarKind::Any)).collect();
        unify_all(table, goal.args, header.args.substitute(&open));
        for bound in &predicates_of(self.cx, extend).list {
            let bound = bound.substitute(&open);
            match self.prove(table, &bound) {
                Ok(_) => self.fix(table, &bound)?,
                Err(Failure::Ambiguous) => return Err(Failure::Ambiguous),
                Err(other) => return Err(other),
            }
        }
        let open: Vec<Ty> = open.iter().map(|&t| table.zonk(t)).collect();
        if refuses(self.cx, extend, &open) {
            return Err(Failure::Unmet(goal.clone()));
        }
        Ok(Source::Conformance(extend, open))
    }

    /// Requires the associated types a bound names to be what it says.
    pub fn fix(&mut self, table: &mut InferTable, bound: &Predicate) -> Result<(), Failure> {
        for &(assoc, expected) in &bound.bindings {
            let found = self.normalize(table, Ty::Proj(assoc, bound.args));
            let expected = self.normalize(table, expected);
            if !table.try_unify(found, expected) {
                return Err(Failure::Unmet(bound.clone()));
            }
        }
        Ok(())
    }
}

/// The callable traits the compiler gives to function types and closures. A
/// closure that changes a capture is not `Call`.
fn call(
    map: &DefMap,
    table: &mut InferTable,
    lang: Lang,
    of: Ty,
    goal: &Predicate,
) -> Option<Source> {
    let signature = callable::callable(of)?;
    if lang == Lang::Call && callable::closure(of).is_some_and(|c| c.mutates) {
        return None;
    }
    if goal
        .shape
        .is_some_and(|shape| !callable::accepts(shape, signature.shape))
    {
        return None;
    }
    let taken = match signature.params {
        [] => Ty::Null,
        params => Ty::Adt(map.tuple_def(params.len())?, TyList::new(params)),
    };
    let &args = goal.args.as_slice().get(1)?;
    table
        .try_unify(args, taken)
        .then_some(Source::BuiltIn(signature.ret))
}

/// Whether a type has no variable and no parameter of an enclosing item.
fn is_closed(ty: Ty) -> bool {
    match ty {
        Ty::Var(_) | Ty::Param(_) | Ty::Error => false,
        _ => ty
            .arguments()
            .is_none_or(|list| list.as_slice().iter().all(|&t| is_closed(t))),
    }
}

/// The conformances whose header unifies with the goal's types.
fn fits(cx: &Cx<'_>, table: &mut InferTable, trait_: DefId, args: TyList) -> Vec<DefId> {
    let impls = impls_of(cx, trait_);
    let of = args.as_slice().first().map(|&t| table.resolve(t));
    // Only a known constructor narrows the search.
    let blocks: Vec<DefId> = match of.and_then(head) {
        Some(head) => impls.at(head).collect(),
        None => impls.0.clone(),
    };
    let mut fitting = Vec::new();
    for extend in blocks {
        let Some(header) = conformance(cx, extend) else {
            continue;
        };
        let count = generics_of(cx, extend).params.len();
        let snapshot = table.snapshot();
        let open: Vec<Ty> = (0..count).map(|_| table.fresh(VarKind::Any)).collect();
        if unify_all(table, args, header.args.substitute(&open)) {
            fitting.push(extend);
        }
        table.rollback(snapshot);
    }
    fitting
}

/// Conformances, as a cached answer.
#[derive(PartialEq, Eq, Default)]
pub struct Matches(Vec<DefId>);

impl StableHash for Matches {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.0.len() as u64);
        self.0.iter().for_each(|def| hasher.write_u32(def.index()));
    }
}

query! {
    /// The conformances that fit a goal with no variable and no parameter.
    pub struct Matching as fn matching(cx, goal: (DefId, TyList)) -> Arc<Matches> {
        let mut table = InferTable::new(u32::MAX);
        Arc::new(Matches(fits(cx, &mut table, goal.0, goal.1)))
    }
}

fn unify_all(table: &mut InferTable, a: TyList, b: TyList) -> bool {
    a.as_slice().len() == b.as_slice().len()
        && a.as_slice()
            .iter()
            .zip(b.as_slice())
            .all(|(&a, &b)| table.unify(a, b))
}

/// The type with no parameters, with its associated types replaced.
pub fn normalize_concrete(cx: &Cx<'_>, ty: Ty) -> Ty {
    let projects = matches!(ty, Ty::Proj(..) | Ty::Code(..))
        || ty.arguments().is_some_and(TyList::has_projections);
    if !projects {
        return ty;
    }
    let mut table = InferTable::new(u32::MAX);
    let found = Solver::new(cx, &[]).normalize(&mut table, ty);
    table.zonk(found)
}

/// Whether a block is given a moved type for a parameter that is not
/// `?Copyable`. A `Drop` block holds for every type its struct takes.
fn refuses(cx: &Cx<'_>, extend: DefId, args: &[Ty]) -> bool {
    let map = crate::defs::def_map(cx, ());
    if conformance(cx, extend).is_some_and(|h| map.lang_of(h.trait_) == Some(Lang::Drop)) {
        return false;
    }
    let generics = generics_of(cx, extend);
    let mut given = generics.params.iter().zip(args);
    given.any(|(param, &ty)| !param.maybe_copy && crate::copy::is_move_only(cx, &map, &[], ty))
}

/// Whether a goal is met under the bounds `env`.
pub fn holds(cx: &Cx<'_>, env: &[Predicate], goal: &Predicate) -> bool {
    let mut table = InferTable::new(u32::MAX);
    let mut solver = Solver::new(cx, env);
    let proved = solver.prove(&mut table, goal);
    // An argument that is an error was reported where it was written.
    goal.args.as_slice().contains(&Ty::Error)
        || proved.is_ok() && solver.fix(&mut table, goal).is_ok()
}

/// The conformance that gives a trait to concrete types, with its arguments.
pub fn resolve(cx: &Cx<'_>, goal: &Predicate) -> Option<(DefId, Vec<Ty>)> {
    let mut table = InferTable::new(u32::MAX);
    match Solver::new(cx, &[]).prove(&mut table, goal) {
        Ok(Source::Conformance(extend, args)) => Some((extend, args)),
        _ => None,
    }
}
