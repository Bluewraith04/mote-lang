//! Conversions to `dyn` types.

use mote_base::{Code, Span};

use super::Checker;
use super::obligations::Goal;
use crate::body::{ExprId, ExprKind};
use crate::callable;
use crate::copy::{is_borrow, is_move_only};
use crate::dyns::{self, Dyn};
use crate::ty::Ty;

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
