//! Type variables and unification.

use mote_base::FxHashMap;

use crate::ty::{Ty, TyList};

/// What a variable may stand for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarKind {
    Any,
    /// The type of an integer literal.
    Int,
    /// The type of a float literal.
    Float,
}

impl VarKind {
    fn accepts(self, ty: Ty) -> bool {
        match self {
            VarKind::Any => true,
            VarKind::Int => matches!(ty, Ty::Int(_) | Ty::Error),
            VarKind::Float => matches!(ty, Ty::Float(_) | Ty::Error),
        }
    }

    fn join(self, other: VarKind) -> Option<VarKind> {
        match (self, other) {
            (VarKind::Any, kind) | (kind, VarKind::Any) => Some(kind),
            (a, b) => (a == b).then_some(a),
        }
    }
}

/// The bindings of the variables at one moment.
pub struct Snapshot(Vec<(VarKind, Option<Ty>)>);

/// The largest type, counted in written types, that inference builds.
pub const MAX_TYPE_SIZE: u32 = 4096;

pub struct InferTable {
    vars: Vec<(VarKind, Option<Ty>)>,
    limit: u32,
    /// Whether a variable past the limit was asked for.
    pub overflowed: bool,
}

impl InferTable {
    /// A table of at most `limit` variables.
    pub fn new(limit: u32) -> InferTable {
        InferTable {
            vars: Vec::new(),
            limit,
            overflowed: false,
        }
    }

    /// A new variable, or the error type past the limit.
    pub fn fresh(&mut self, kind: VarKind) -> Ty {
        if self.vars.len() >= self.limit as usize {
            self.overflowed = true;
            return Ty::Error;
        }
        self.vars.push((kind, None));
        Ty::Var(self.vars.len() as u32 - 1)
    }

    /// Follows bound variables to a type or an unbound variable.
    pub fn resolve(&self, mut ty: Ty) -> Ty {
        while let Ty::Var(var) = ty {
            match self.vars[var as usize].1 {
                Some(next) => ty = next,
                None => break,
            }
        }
        ty
    }

    /// [`Self::resolve`], also inside type arguments.
    pub fn zonk(&self, ty: Ty) -> Ty {
        self.zonk_with(ty, &mut FxHashMap::default())
    }

    fn zonk_with(&self, ty: Ty, done: &mut FxHashMap<TyList, TyList>) -> Ty {
        match self.resolve(ty) {
            of @ (Ty::Adt(_, list)
            | Ty::Proj(_, list)
            | Ty::Fn(_, list)
            | Ty::Closure(_, list)
            | Ty::Dyn(_, list)
            | Ty::Expr(_, list)
            | Ty::Code(_, list))
                if list.has_vars() =>
            {
                let resolved = match done.get(&list) {
                    Some(&resolved) => resolved,
                    None => {
                        let types: Vec<Ty> = list
                            .as_slice()
                            .iter()
                            .map(|&t| mote_base::stack_guard(|| self.zonk_with(t, done)))
                            .collect();
                        let resolved = TyList::new(&types);
                        done.insert(list, resolved);
                        resolved
                    }
                };
                of.with_arguments(resolved)
            }
            other => other,
        }
    }

    pub fn kind(&self, ty: Ty) -> Option<VarKind> {
        match self.resolve(ty) {
            Ty::Var(var) => Some(self.vars[var as usize].0),
            _ => None,
        }
    }

    /// The type a variable takes when nothing else fixes it.
    pub fn default_of(&self, ty: Ty) -> Ty {
        match self.resolve(ty) {
            Ty::Var(var) => match self.vars[var as usize].0 {
                VarKind::Int => Ty::INT,
                VarKind::Float => Ty::FLOAT,
                VarKind::Any => Ty::Var(var),
            },
            of @ (Ty::Adt(_, list)
            | Ty::Proj(_, list)
            | Ty::Fn(_, list)
            | Ty::Closure(_, list)
            | Ty::Dyn(_, list)
            | Ty::Expr(_, list)
            | Ty::Code(_, list))
                if list.has_vars() =>
            {
                let types: Vec<Ty> = list
                    .as_slice()
                    .iter()
                    .map(|&t| mote_base::stack_guard(|| self.default_of(t)))
                    .collect();
                of.with_arguments(TyList::new(&types))
            }
            other => other,
        }
    }

    /// Whether the variable `var` is part of `ty`.
    fn occurs(&self, var: u32, ty: Ty) -> bool {
        match self.resolve(ty) {
            Ty::Var(other) => other == var,
            Ty::Adt(_, list)
            | Ty::Proj(_, list)
            | Ty::Fn(_, list)
            | Ty::Closure(_, list)
            | Ty::Dyn(_, list)
            | Ty::Code(_, list)
                if list.has_vars() =>
            {
                list.as_slice()
                    .iter()
                    .any(|&t| mote_base::stack_guard(|| self.occurs(var, t)))
            }
            _ => false,
        }
    }

    /// Makes two types equal, if they can be.
    pub fn unify(&mut self, a: Ty, b: Ty) -> bool {
        let (a, b) = (self.resolve(a), self.resolve(b));
        if a == b {
            return true;
        }
        match (a, b) {
            (Ty::Var(x), Ty::Var(y)) => {
                let Some(kind) = self.vars[x as usize].0.join(self.vars[y as usize].0) else {
                    return false;
                };
                self.vars[y as usize].0 = kind;
                self.vars[x as usize].1 = Some(b);
                true
            }
            (Ty::Var(var), other) | (other, Ty::Var(var)) => {
                let accepted = self.vars[var as usize].0.accepts(other)
                    && !self.occurs(var, other)
                    && match other {
                        Ty::Adt(_, list)
                        | Ty::Proj(_, list)
                        | Ty::Fn(_, list)
                        | Ty::Closure(_, list)
                        | Ty::Dyn(_, list)
                        | Ty::Code(_, list) => list.size() < MAX_TYPE_SIZE,
                        _ => true,
                    };
                if accepted {
                    self.vars[var as usize].1 = Some(other);
                }
                accepted
            }
            (Ty::Error, _) | (_, Ty::Error) => true,
            // Solving the operands may fold an expression to its value.
            (Ty::Expr(..), _) | (_, Ty::Expr(..)) | (Ty::Code(..), _) | (_, Ty::Code(..)) => {
                let (a, b) = (self.zonk(a), self.zonk(b));
                a == b || a == Ty::Error || b == Ty::Error
            }
            (Ty::Adt(x, xs), Ty::Adt(y, ys))
            | (Ty::Proj(x, xs), Ty::Proj(y, ys))
            | (Ty::Closure(x, xs), Ty::Closure(y, ys))
            | (Ty::Dyn(x, xs), Ty::Dyn(y, ys)) => x == y && self.unify_lists(xs, ys),
            (Ty::Fn(x, xs), Ty::Fn(y, ys)) => x == y && self.unify_lists(xs, ys),
            _ => false,
        }
    }

    fn unify_lists(&mut self, xs: TyList, ys: TyList) -> bool {
        xs.as_slice().len() == ys.as_slice().len()
            && xs
                .as_slice()
                .iter()
                .zip(ys.as_slice())
                .all(|(&a, &b)| mote_base::stack_guard(|| self.unify(a, b)))
    }

    /// What [`Self::rollback`] returns the table to.
    pub fn snapshot(&self) -> Snapshot {
        Snapshot(self.vars.clone())
    }

    pub fn rollback(&mut self, snapshot: Snapshot) {
        self.vars = snapshot.0;
    }

    /// Whether two types can be unified; the table is left as it is.
    pub fn can_unify(&mut self, a: Ty, b: Ty) -> bool {
        let before = self.vars.clone();
        let unified = self.unify(a, b);
        self.vars = before;
        unified
    }

    /// Unifies two types, leaving the table as it was if they cannot be.
    pub fn try_unify(&mut self, a: Ty, b: Ty) -> bool {
        let before = self.vars.clone();
        let unified = self.unify(a, b);
        if !unified {
            self.vars = before;
        }
        unified
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ty::DefId;

    #[test]
    fn literal_variables_keep_their_class() {
        let mut table = InferTable::new(8);
        let int = table.fresh(VarKind::Int);
        let float = table.fresh(VarKind::Float);
        let any = table.fresh(VarKind::Any);
        assert!(!table.unify(int, float));
        assert!(table.unify(any, int));
        assert!(!table.unify(any, Ty::Bool));
        assert!(table.unify(any, Ty::Int(crate::ty::IntTy::U8)));
        assert_eq!(table.resolve(int), Ty::Int(crate::ty::IntTy::U8));
        assert_eq!(table.default_of(float), Ty::FLOAT);
    }

    #[test]
    fn arguments_unify_and_a_type_is_not_part_of_itself() {
        let mut table = InferTable::new(8);
        let def = DefId::from_u32(0);
        let var = table.fresh(VarKind::Any);
        let open = Ty::Adt(def, TyList::new(&[var]));
        assert!(!table.unify(var, open));
        let closed = Ty::Adt(def, TyList::new(&[Ty::Bool]));
        assert!(table.unify(open, closed));
        assert_eq!(table.zonk(open), closed);
    }
}
