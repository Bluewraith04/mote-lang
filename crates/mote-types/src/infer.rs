//! Type variables and unification.

use crate::ty::Ty;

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

    pub fn kind(&self, ty: Ty) -> Option<VarKind> {
        match self.resolve(ty) {
            Ty::Var(var) => Some(self.vars[var as usize].0),
            _ => None,
        }
    }

    /// The type a variable takes when nothing else fixes it.
    pub fn default_of(&self, ty: Ty) -> Ty {
        match (self.resolve(ty), self.kind(ty)) {
            (_, Some(VarKind::Int)) => Ty::INT,
            (_, Some(VarKind::Float)) => Ty::FLOAT,
            (resolved, _) => resolved,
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
                let accepted = self.vars[var as usize].0.accepts(other);
                if accepted {
                    self.vars[var as usize].1 = Some(other);
                }
                accepted
            }
            (Ty::Error, _) | (_, Ty::Error) => true,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
