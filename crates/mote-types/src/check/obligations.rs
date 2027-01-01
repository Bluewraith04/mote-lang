//! The bounds a body has to meet and the associated types it waits for.

use mote_base::{Code, Span};

use super::Checker;
use crate::constcode::{has_no_value, no_value};
use crate::generics::generics_of;
use crate::infer::VarKind;
use crate::solve::{Failure, Solver};
use crate::traits::{Predicate, predicates_of};
use crate::ty::{DefId, DefKind, Ty, TyList};

pub(super) enum Goal {
    Trait(Predicate),
    /// A variable that stands for a projection of an unknown type.
    Project(Ty, Ty),
}

pub(super) struct Obligation {
    pub goal: Goal,
    span: Span,
    /// Whether only the trait was named, so nothing else says what `Self` is.
    bare: bool,
}

impl Checker<'_, '_> {
    /// The type with its associated types replaced. One of an unknown type
    /// becomes a variable that is solved with the obligations.
    pub(super) fn normalize(&mut self, ty: Ty, span: Span) -> Ty {
        let ty = Solver::new(self.cx, &self.env).normalize(&mut self.table, ty);
        self.defer(ty, span)
    }

    fn defer(&mut self, ty: Ty, span: Span) -> Ty {
        let Some(list) = ty.arguments() else {
            return ty;
        };
        if !matches!(ty, Ty::Proj(..) | Ty::Code(..)) && !list.has_projections() {
            return ty;
        }
        let types: Vec<Ty> = list
            .as_slice()
            .iter()
            .map(|&t| mote_base::stack_guard(|| self.defer(t, span)))
            .collect();
        let ty = ty.with_arguments(TyList::new(&types));
        let waits = match ty {
            Ty::Proj(_, args) => self.unknown_self(args),
            Ty::Code(_, args) => args.has_vars(),
            _ => false,
        };
        if waits {
            let var = self.table.fresh(VarKind::Any);
            self.oblige(Goal::Project(ty, var), span, false);
            return var;
        }
        ty
    }

    fn unknown_self(&self, args: TyList) -> bool {
        let self_ty = args.as_slice().first();
        self_ty.is_some_and(|&t| matches!(self.table.resolve(t), Ty::Var(_)))
    }

    pub(super) fn oblige(&mut self, goal: Goal, span: Span, bare: bool) {
        self.pending.push(Obligation { goal, span, bare });
    }

    /// Requires the bounds of `def` at the arguments `args`.
    pub(super) fn register(&mut self, def: DefId, args: &[Ty], span: Span) {
        for predicate in &predicates_of(self.cx, def).list {
            let predicate = predicate.substitute(args);
            self.oblige(Goal::Trait(predicate), span, false);
        }
    }

    /// Marks the `Self` bound that `register` added first as named by its
    /// trait alone.
    pub(super) fn register_bare(&mut self, def: DefId, args: &[Ty], span: Span) {
        let first = self.pending.len();
        self.register(def, args, span);
        if let Some(obligation) = self.pending.get_mut(first) {
            obligation.bare = true;
        }
    }

    /// Requires the bounds of every struct and enum in a type.
    pub(super) fn require_well_formed(&mut self, ty: Ty, span: Span) {
        if has_no_value(self.cx, ty) {
            let name = self.name_of_ty(ty);
            self.diags.push(no_value(&format!("`{name}`"), span));
            return;
        }
        self.require_bounds(ty, span);
    }

    fn require_bounds(&mut self, ty: Ty, span: Span) {
        let Some(list) = ty.arguments() else {
            return;
        };
        if let Ty::Adt(def, args) = ty {
            self.register(def, args.as_slice(), span);
        }
        for &inner in list.as_slice() {
            mote_base::stack_guard(|| self.require_bounds(inner, span));
        }
    }

    /// Solves what can be solved with what is known.
    pub(super) fn select(&mut self) {
        self.select_with(false);
    }

    /// [`Self::select`], where `last` lets the only conformance that fits say
    /// what an unknown `Self` is.
    fn select_with(&mut self, last: bool) {
        loop {
            let mut progress = false;
            for obligation in std::mem::take(&mut self.pending) {
                if self.attempt(&obligation, last) {
                    progress = true;
                } else {
                    self.pending.push(obligation);
                }
            }
            if !progress || self.pending.is_empty() {
                return;
            }
        }
    }

    /// Whether the obligation is settled, one way or the other.
    fn attempt(&mut self, obligation: &Obligation, last: bool) -> bool {
        let mut solver = Solver::new(self.cx, &self.env);
        match &obligation.goal {
            &Goal::Project(projection, var) => {
                let found = solver.normalize(&mut self.table, projection);
                if let Ty::Proj(_, args) = found
                    && self.unknown_self(args)
                {
                    return false;
                }
                if let Ty::Code(_, args) = found
                    && args.has_vars()
                {
                    return false;
                }
                if !self.table.unify(var, found) {
                    let (var, found) = (self.name_of_ty(var), self.name_of_ty(found));
                    self.report(
                        Code::E2001,
                        obligation.span,
                        format!("mismatched types: expected `{found}`, found `{var}`"),
                        "An associated type is what the conformance says it is.",
                        "check the types",
                    );
                }
                true
            }
            Goal::Trait(goal) => {
                // The arguments and uses of a value say what it is before a
                // conformance does, and no conformance says what type a
                // function is named on.
                let self_ty = self.table.resolve(goal.self_ty());
                if (!last || obligation.bare) && matches!(self_ty, Ty::Var(_)) {
                    return false;
                }
                // Nor does a bound on an associated type of an unknown type.
                if let Ty::Proj(_, args) = self_ty
                    && self.unknown_self(args)
                {
                    return false;
                }
                let proved = solver.prove(&mut self.table, goal);
                let proved = proved.and_then(|_| solver.fix(&mut self.table, goal));
                match proved {
                    Ok(()) => true,
                    Err(Failure::Ambiguous) => false,
                    Err(failure) => {
                        self.unmet(failure, obligation.span);
                        true
                    }
                }
            }
        }
    }

    fn unmet(&mut self, failure: Failure, span: Span) {
        let (code, goal) = match failure {
            Failure::Unmet(goal) => (Code::E3010, goal),
            Failure::Cycle(goal) => (Code::E3070, goal),
            Failure::Overflow(goal) => (Code::E9011, goal),
            Failure::Ambiguous => return,
        };
        if code == Code::E3010 && self.long_tuple(goal.self_ty()) {
            self.tuple_arity(goal.self_ty(), span);
            return;
        }
        let ty = self.name_of_ty(goal.self_ty());
        let trait_ = self.name_of_predicate(&goal);
        let (message, rule, help) = match code {
            Code::E3010 => (
                format!("`{ty}` does not implement `{trait_}`"),
                "A bound is met by an `extend` block or by a bound in scope.",
                format!("write `extend {ty}: {trait_}` or add the bound"),
            ),
            Code::E3070 => (
                format!("whether `{ty}` implements `{trait_}` depends on itself"),
                "A conformance cannot rest on itself.",
                "break the cycle in the bounds".to_string(),
            ),
            _ => (
                format!("too many steps to show that `{ty}` implements `{trait_}`"),
                "A bound is met in a limited number of steps.",
                "simplify the types".to_string(),
            ),
        };
        self.report(code, span, message, rule, help);
    }

    /// Whether `ty` is a tuple too long to have the traits of `std`.
    pub(super) fn long_tuple(&self, ty: Ty) -> bool {
        matches!(self.table.resolve(ty), Ty::Adt(def, args)
            if self.map.is_tuple(def) && args.as_slice().len() > 12)
    }

    pub(super) fn tuple_arity(&mut self, ty: Ty, span: Span) {
        let name = self.name_of_ty(ty);
        self.report(
            Code::E3001,
            span,
            format!("`{name}` has no trait of `std`"),
            "Tuples of 2 to 12 elements implement the traits of their elements.",
            "use a struct",
        );
    }

    /// `Trait<Args, Name = Type>` as a bound writes it.
    pub(super) fn name_of_predicate(&self, goal: &Predicate) -> String {
        let name = self.name_of_def(goal.trait_).to_string();
        let args = goal.args.as_slice().iter().skip(1);
        let mut inside: Vec<String> = args.map(|&t| self.name_of_ty(t)).collect();
        let fixed = goal.bindings.iter();
        inside.extend(
            fixed.map(|&(assoc, ty)| {
                format!("{} = {}", self.name_of_def(assoc), self.name_of_ty(ty))
            }),
        );
        if inside.is_empty() {
            name
        } else {
            format!("{name}<{}>", inside.join(", "))
        }
    }

    /// Solves what is left at the end of a body, with literals at their
    /// default types, and reports what cannot be told apart.
    pub(super) fn settle_obligations(&mut self) {
        self.select();
        let vars: Vec<Ty> = self
            .pending
            .iter()
            .filter_map(|o| match &o.goal {
                Goal::Trait(goal) => Some(goal.args),
                Goal::Project(..) => None,
            })
            .flat_map(|args| args.as_slice().to_vec())
            .collect();
        for var in vars {
            let default = self.table.default_of(var);
            self.table.unify(var, default);
        }
        self.select();
        self.select_with(true);
        if !self.diags.is_empty() {
            return;
        }
        for obligation in std::mem::take(&mut self.pending) {
            let Goal::Trait(goal) = &obligation.goal else {
                continue;
            };
            let unknown = matches!(self.table.resolve(goal.self_ty()), Ty::Var(_));
            let trait_ = self.name_of_def(goal.trait_);
            let is_trait = self.kind_of(goal.trait_) == Some(DefKind::Trait);
            let of_trait = generics_of(self.cx, goal.trait_);
            let generic = is_trait && of_trait.params.len() - of_trait.outer > 1;
            if unknown && obligation.bare {
                self.report(
                    Code::E3061,
                    obligation.span,
                    format!("cannot tell which type `{trait_}` is used for"),
                    "A function without `self` needs its type from the arguments or the result.",
                    "name the type, as in `Type.name(..)`",
                );
            } else if !unknown && generic {
                let ty = self.name_of_ty(goal.self_ty());
                self.report(
                    Code::E3060,
                    obligation.span,
                    format!("`{ty}` implements `{trait_}` more than once"),
                    "The arguments of the trait are not known from the types around the use.",
                    "write the type of the argument or the result",
                );
            } else {
                continue;
            }
            return;
        }
    }
}
