//! Conversions to `dyn` types.

use mote_base::{Code, Span, Symbol};

use super::Checker;
use super::call::{Argument, params_of};
use super::obligations::Goal;
use crate::body::{Callee, ExprId, ExprKind};
use crate::callable;
use crate::copy::{is_borrow, is_move_only};
use crate::dyns::{self, Dyn};
use crate::sig::item_signature;
use crate::traits::trait_member;
use crate::ty::{Ty, TyList};

impl Checker<'_, '_> {
    /// The value `operand` as the `dyn` type `target`, whose trait it has to
    /// implement.
    pub(super) fn as_dyn(&mut self, operand: ExprId, target: Ty, span: Span) -> ExprId {
        let source = self.ty_of(operand);
        let source = self.table.resolve(source);
        if let Some(predicate) = dyns::dyn_of(target).and_then(|o| o.predicate(self.cx, source)) {
            self.oblige(Goal::Trait(predicate), span, false);
        }
        self.push(target, span, ExprKind::Dyn(operand))
    }

    /// Whether a value of type `found` is a `dyn` that `expected` only adds
    /// `+ ?Copyable` to.
    pub(super) fn widens_dyn(&mut self, found: Ty, expected: Ty) -> bool {
        let found = self.table.resolve(found);
        let (Some(from), Some(to)) = (dyns::dyn_of(found), dyns::dyn_of(expected)) else {
            return false;
        };
        let same = |a: Dyn, b: Dyn| a.trait_ == b.trait_ && a.flags & !dyns::MOVABLE == b.flags;
        !from.movable()
            && to.movable()
            && same(to, from)
            && from.args().len() == to.args().len()
            && from
                .args()
                .iter()
                .zip(to.args())
                .all(|(&a, &b)| self.table.unify(a, b))
    }

    /// Whether `ty.name` is `is` or `downcast` of a `dyn` value, which no
    /// method of its traits hides.
    pub(super) fn asks_dyn(&mut self, ty: Ty, name: Symbol) -> bool {
        let ty = self.table.resolve(ty);
        matches!(name.as_str(), "is" | "downcast")
            && dyns::dyn_of(ty).is_some()
            && dyns::predicates(self.cx, ty)
                .iter()
                .all(|p| trait_member(self.map, p.trait_, name).is_none())
    }

    /// `value.is<T>()` or `value.downcast<T>()`, a call of a function of `std`.
    pub(super) fn dyn_query(
        &mut self,
        value: ExprId,
        name: Symbol,
        written: &[Ty],
        args: Vec<Argument>,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let takes_none = args.is_empty();
        self.stray(args);
        let (&[asked], true) = (written, takes_none) else {
            self.report(
                Code::E2021,
                span,
                format!("`{}` takes one type argument and no values", name.as_str()),
                "A built-in takes the arguments it is declared with.",
                "write the type that is asked about",
            );
            return self.poison(span);
        };
        if is_borrow(self.cx, self.map, asked) {
            self.report(
                Code::E2018,
                span,
                "a `dyn` value never holds a borrow",
                "Its type does not say what it borrows from.",
                "ask about a type that borrows nothing",
            );
            return self.poison(span);
        }
        let of = match name.as_str() {
            "is" => "dyn_is",
            _ => "dyn_downcast",
        };
        let Some(function) = self.map.std_item("mem", of) else {
            return self.poison(span);
        };
        let item = item_signature(self.cx, function);
        let Some(signature) = item.as_fn() else {
            return self.poison(span);
        };
        let type_args = self.instantiate(&item.generics, 0, &[], span, name);
        let ty = self.ty_of(value);
        if let &[first, second] = type_args.as_slice() {
            self.table.unify(first, asked);
            self.table.unify(second, ty);
        }
        self.register(function, &type_args, span);
        let mut params = params_of(signature, false);
        let ret = self.at_instance(&mut params, signature.ret, &type_args, expected, span);
        let kind = ExprKind::Call {
            callee: Callee::Function(function, TyList::new(&type_args)),
            receiver: None,
            args: vec![(0, value)],
        };
        self.push(ret, span, kind)
    }

    /// Reports the values a `dyn` type cannot hold: borrows, and moved values
    /// where the type is copied.
    pub(super) fn check_dyn(&mut self) {
        let params = self.generics.params.clone();
        let found: Vec<(Ty, Ty, Span)> = self
            .body
            .exprs
            .iter()
            .filter_map(|e| match e.kind {
                // A closure that a `dyn` holds owns what it captures.
                ExprKind::Dyn(value) => {
                    let value = callable::owning(self.body.expr(value).ty);
                    Some((value, e.ty, e.span))
                }
                _ => None,
            })
            .collect();
        for (value, target, span) in found {
            let Some(object) = dyns::dyn_of(target) else {
                continue;
            };
            let (code, message, rule, help) = if is_borrow(self.cx, self.map, value) {
                (
                    Code::E2018,
                    "a `dyn` value cannot hold a borrow",
                    "Its type does not say what it borrows from.",
                    "copy what is borrowed",
                )
            } else if !object.movable() && is_move_only(self.cx, self.map, &params, value) {
                (
                    Code::E3010,
                    "a `dyn` value that is copied cannot hold a value that is moved",
                    "`dyn Trait + ?Copyable` is the type that takes any value.",
                    "add `+ ?Copyable` to the type",
                )
            } else {
                continue;
            };
            self.report(code, span, message, rule, help);
        }
    }
}
