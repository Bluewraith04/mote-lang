//! The conversions to and from `Weak`: each is a call of a function of
//! `std.mem`.

use mote_base::{Code, Span};

use super::Checker;
use crate::body::{Callee, ExprId, ExprKind, Literal};
use crate::copy::{fits_weak, needs_drop, refers_to_class, weak_target};
use crate::ty::{DefKind, Ty, TyList};

/// The methods `Weak` has of its own.
pub(super) const WEAK_METHODS: [&str; 3] = ["upgrade", "is_alive", "clone"];

impl Checker<'_, '_> {
    /// The call of `std.mem.name<target>` with `value`, of type `ty`.
    fn weak_call(
        &mut self,
        name: &str,
        target: Ty,
        value: Option<ExprId>,
        ty: Ty,
        span: Span,
    ) -> ExprId {
        let Some(function) = self.map.std_item("mem", name) else {
            mote_base::ice!("`std.mem` has no `{name}`");
        };
        let args = value.map(|value| (0, value)).into_iter().collect();
        self.push(
            ty,
            span,
            ExprKind::Call {
                callee: Callee::Function(function, TyList::new(&[target])),
                receiver: None,
                args,
            },
        )
    }

    /// The `C` of a `Weak<C>`.
    pub(super) fn as_weak(&self, ty: Ty) -> Option<Ty> {
        weak_target(self.map, self.table.resolve(ty))
    }

    /// Whether `expected` asks for a weak reference.
    fn wants_weak(&self, mut expected: Ty) -> bool {
        while let Some(inner) = self.as_option(expected) {
            expected = inner;
        }
        self.as_weak(expected).is_some()
    }

    /// The object that the weak reference `id` names, as a `C?`.
    pub(super) fn upgraded(&mut self, id: ExprId) -> ExprId {
        let Some(target) = self.as_weak(self.ty_of(id)) else {
            return id;
        };
        let span = self.body.expr(id).span;
        let ty = self.option_of(target);
        self.weak_call("weak_get", target, Some(id), ty, span)
    }

    /// A read of a place that holds a weak reference, unless one is expected.
    pub(super) fn weak_read(&mut self, id: ExprId, expected: Option<Ty>) -> ExprId {
        let place = matches!(
            self.body.expr(id).kind,
            ExprKind::Local(_)
                | ExprKind::Field { .. }
                | ExprKind::Payload { .. }
                | ExprKind::Index { .. }
        );
        if !place || expected.is_some_and(|ty| self.wants_weak(ty)) {
            return id;
        }
        self.upgraded(id)
    }

    /// The value of `id` as the weak reference `expected`, or the object of a
    /// weak reference where an optional is expected.
    pub(super) fn weak_coercion(&mut self, id: ExprId, expected: Ty) -> Option<ExprId> {
        let found = self.table.resolve(self.ty_of(id));
        let span = self.body.expr(id).span;
        if let Some(target) = self.as_weak(expected) {
            if self.as_weak(found).is_some() {
                return None;
            }
            if matches!(self.body.expr(id).kind, ExprKind::Literal(Literal::Null)) {
                return Some(self.weak_call("weak_empty", target, None, expected, span));
            }
            if let Some(inner) = self.as_option(found) {
                if !self.table.unify(target, inner) {
                    return None;
                }
                return Some(self.weak_call("weak_from", target, Some(id), expected, span));
            }
            let class = match found {
                Ty::Adt(def, _) => self.kind_of(def) == Some(DefKind::Class),
                Ty::Param(_) => true,
                _ => false,
            };
            if !class || !self.table.unify(target, found) {
                return None;
            }
            return Some(self.weak_call("weak_of", target, Some(id), expected, span));
        }
        let inner = self.as_option(expected)?;
        if self.as_weak(found).is_some() && self.as_weak(inner).is_none() {
            return Some(self.upgraded(id));
        }
        None
    }

    /// Warns of a weak reference to an object made only to be referred to.
    fn dead_weak(&mut self, value: ExprId) {
        let value = self.value_of(value);
        let fresh = match &self.body.expr(value).kind {
            ExprKind::Construct { adt, .. } => self.kind_of(*adt) == Some(DefKind::Class),
            ExprKind::Call {
                callee: Callee::Function(def, _),
                receiver: None,
                ..
            } => self.map.def(*def).is_some_and(|d| d.name.as_str() == "new"),
            _ => false,
        };
        if fresh {
            let span = self.body.expr(value).span;
            self.warn(
                Code::W2005,
                span,
                "nothing else holds this object, so the weak reference is empty",
                "A weak reference does not keep its object alive.",
                "keep the object in a variable or a field",
            );
        }
    }

    /// Whether a value of `ty` refers to one object of the heap.
    fn refers(&self, ty: Ty) -> bool {
        const BUFFERS: [(&str, &str); 5] = [
            ("list", "List"),
            ("mem", "Box"),
            ("bytes", "Bytes"),
            ("map", "Map"),
            ("set", "Set"),
        ];
        match ty {
            Ty::String | Ty::Param(_) | Ty::Proj(..) | Ty::Var(_) | Ty::Error => true,
            Ty::Adt(def, _) => {
                self.map.is_class(def)
                    || BUFFERS
                        .iter()
                        .any(|&(module, name)| self.map.std_item(module, name) == Some(def))
            }
            _ => false,
        }
    }

    /// Reports a value with drop code that goes into an arena that drops
    /// nothing.
    pub(super) fn check_arena_values(&mut self) {
        const DROPS_NOTHING: [&str; 5] = [
            "alloc",
            "alloc_with",
            "alloc_slice",
            "try_alloc",
            "try_alloc_slice",
        ];
        let Some(arena) = self.map.std_item("arena", "Arena") else {
            return;
        };
        let module = self.map.def(arena).map(|d| d.module);
        let found = self.body.exprs.iter().find_map(|e| {
            let ExprKind::Call {
                callee: Callee::Function(def, args),
                ..
            } = &e.kind
            else {
                return None;
            };
            let data = self.map.def(*def)?;
            let asks = Some(data.module) == module && DROPS_NOTHING.contains(&data.name.as_str());
            let ty = *args.as_slice().first()?;
            let drops = asks && needs_drop(self.cx, self.map, ty);
            drops.then_some((ty, e.span))
        });
        if let Some((ty, span)) = found {
            let name = self.name_of_ty(ty);
            self.report(
                Code::E4041,
                span,
                format!("`{name}` has drop code, which this allocation never runs"),
                "Only `alloc_dropping` takes a value that runs code when dropped.",
                "use `alloc_dropping`, or store ids",
            );
        }
    }

    /// Reports a question about the object of a value that has none.
    pub(super) fn check_identity(&mut self) {
        let asked =
            ["same", "strong_count", "weak_count"].map(|name| self.map.std_item("mem", name));
        let found = self.body.exprs.iter().find_map(|e| {
            let ExprKind::Call {
                callee: Callee::Function(def, args),
                ..
            } = &e.kind
            else {
                return None;
            };
            let ty = *args.as_slice().first()?;
            (asked.contains(&Some(*def)) && !self.refers(ty)).then_some((ty, e.span))
        });
        if let Some((ty, span)) = found {
            let name = self.name_of_ty(ty);
            self.report(
                Code::E3010,
                span,
                format!("`{name}` is not a class or a buffer"),
                "Identity and counts belong to the objects of the heap.",
                "compare the values with `==`",
            );
        }
    }

    /// Reports every `Weak` of the body that is not of a class, and those made
    /// of objects nothing else holds.
    pub(super) fn check_weak(&mut self) {
        let made: Vec<ExprId> = self
            .body
            .exprs
            .iter()
            .filter_map(|e| {
                weak_target(self.map, e.ty)?;
                let ExprKind::Call {
                    callee: Callee::Function(def, _),
                    args,
                    ..
                } = &e.kind
                else {
                    return None;
                };
                let def = self.map.def(*def)?;
                let makes = matches!(def.name.as_str(), "weak_of" | "new");
                args.first().filter(|_| makes).map(|&(_, value)| value)
            })
            .collect();
        for value in made {
            self.dead_weak(value);
        }
        let types = self.body.locals.iter().map(|l| (l.ty, l.span));
        let types = types.chain(self.body.exprs.iter().map(|e| (e.ty, e.span)));
        let found = types
            .filter_map(|(ty, span)| {
                let Ty::Adt(def, args) = ty else {
                    return None;
                };
                let (name, code) = refers_to_class(self.map, def)?;
                Some((name, code, *args.as_slice().first()?, span))
            })
            .find(|&(.., target, _)| !fits_weak(self.map, target));
        if let Some((holder, code, target, span)) = found {
            let name = self.name_of_ty(target);
            self.report(
                code,
                span,
                format!("`{holder}<{name}>`, but `{name}` is not a class"),
                "It refers to the object of a class.",
                "declare the type as a class",
            );
        }
    }
}
