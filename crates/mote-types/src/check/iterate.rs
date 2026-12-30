//! Range values and `for` over anything `IntoIter`.

use mote_base::{Code, Span, intern};
use mote_syntax::SyntaxKind;
use mote_syntax::ast::{self, AstNode};

use super::{Checker, Site};
use crate::body::{ExprId, ExprKind, Literal, LocalId};
use crate::infer::VarKind;
use crate::lang::Lang;
use crate::solve::Solver;
use crate::traits::Predicate;
use crate::ty::{Ty, TyList};

const SOME: u32 = 0;

/// The calls a `for` over an iterator makes.
pub(super) struct Walk {
    pub iter: LocalId,
    pub init: ExprId,
    pub next: ExprId,
}

impl Checker<'_, '_> {
    /// `a..b` or `a..=b` as a value.
    pub(super) fn range_value(
        &mut self,
        range: &ast::RangeExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let inclusive = range
            .syntax()
            .children_with_tokens()
            .any(|e| e.kind() == SyntaxKind::DOT2_EQ);
        let (Some(start), Some(end)) = (range.start(), range.end()) else {
            return self.open_range(range.start(), range.end(), inclusive, span, expected);
        };
        let name = if inclusive { "RangeInclusive" } else { "Range" };
        let Some(def) = self.map.std_item("range", name) else {
            return self.poison(span);
        };
        let hint = expected.and_then(|ty| match ty {
            Ty::Adt(found, args) if found == def => args.as_slice().first().copied(),
            _ => None,
        });
        let start = self.expr(&start, hint);
        let start_ty = self.ty_of(start);
        let end = self.expr(&end, Some(start_ty));
        let end = self.coerce(end, start_ty, Site::Plain);
        let item = self.ty_of(start);
        let integer = matches!(item, Ty::Int(_)) || self.table.kind(item) == Some(VarKind::Int);
        if !integer {
            if !matches!(item, Ty::Error | Ty::Never) {
                let at = self.body.expr(start).span;
                self.unsupported(at, "ranges of types other than integers");
            }
            return self.poison(span);
        }
        let mut fields = vec![(0, start), (1, end)];
        if inclusive {
            let done = ExprKind::Literal(Literal::Bool(false));
            fields.push((2, self.push(Ty::Bool, span, done)));
        }
        let kind = ExprKind::Construct {
            adt: def,
            variant: 0,
            fields,
            base: None,
        };
        self.push(Ty::Adt(def, TyList::new(&[item])), span, kind)
    }

    /// `a..`, `..b` or `..` as a value.
    fn open_range(
        &mut self,
        start: Option<ast::Expr>,
        end: Option<ast::Expr>,
        inclusive: bool,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        if inclusive {
            self.unsupported(span, "ranges with `..=` and no start");
            return self.poison(span);
        }
        let name = match (&start, &end) {
            (Some(_), _) => "RangeFrom",
            (None, Some(_)) => "RangeTo",
            (None, None) => "RangeFull",
        };
        let Some(def) = self.map.std_item("range", name) else {
            return self.poison(span);
        };
        let hint = expected.and_then(|ty| match ty {
            Ty::Adt(found, args) if found == def => args.as_slice().first().copied(),
            _ => None,
        });
        let mut fields = Vec::new();
        let mut arguments = Vec::new();
        if let Some(bound) = start.or(end) {
            let id = self.expr(&bound, hint);
            let item = self.ty_of(id);
            let integer = matches!(item, Ty::Int(_)) || self.table.kind(item) == Some(VarKind::Int);
            if !integer {
                if !matches!(item, Ty::Error | Ty::Never) {
                    let at = self.body.expr(id).span;
                    self.unsupported(at, "ranges of types other than integers");
                }
                return self.poison(span);
            }
            fields.push((0, id));
            arguments.push(item);
        }
        let kind = ExprKind::Construct {
            adt: def,
            variant: 0,
            fields,
            base: None,
        };
        self.push(Ty::Adt(def, TyList::new(&arguments)), span, kind)
    }

    /// `into_iter` on `source` and `next` on the iterator it gives.
    pub(super) fn walk(&mut self, source: ExprId) -> Option<Walk> {
        self.select();
        let ty = self.ty_of(source);
        let (source, ty) = self.arena_value(source, ty, None);
        // A range of literals is walked at the default type.
        if let Ty::Adt(_, args) = ty {
            for &arg in args.as_slice() {
                if self.table.kind(arg) == Some(VarKind::Int) {
                    let default = self.table.default_of(arg);
                    self.table.unify(arg, default);
                }
            }
        }
        let ty = self.ty_of(source);
        let span = self.body.expr(source).span;
        if matches!(ty, Ty::Error | Ty::Never) {
            return None;
        }
        let init = if self.iterable(ty) {
            self.operator_call(Lang::IntoIter, "into_iter", source, None, span)
        } else {
            None
        };
        let Some(init) = init else {
            let found = self.name_of_ty(ty);
            self.report(
                Code::E3081,
                span,
                format!("`{found}` cannot be iterated"),
                "`for` walks a value of a type with `IntoIter`.",
                "walk an array or a range, or implement `Iter` for the type",
            );
            return None;
        };
        let iter_ty = self.ty_of(init);
        let iter = self.local(intern("iter"), iter_ty, true, span);
        let read = self.push(iter_ty, span, ExprKind::Local(iter));
        let next = self.operator_call(Lang::Iter, "next", read, None, span)?;
        Some(Walk { iter, init, next })
    }

    /// Whether `ty` has `IntoIter`, the bounds of its conformance included.
    fn iterable(&mut self, ty: Ty) -> bool {
        let Some(&trait_) = self.map.lang.get(&Lang::IntoIter) else {
            return false;
        };
        // A type still to be inferred is reported by the call.
        if matches!(ty, Ty::Var(_)) {
            return true;
        }
        let goal = Predicate::new(trait_, &[ty]);
        let snapshot = self.table.snapshot();
        let proved = Solver::new(self.cx, &self.env).prove(&mut self.table, &goal);
        self.table.rollback(snapshot);
        proved.is_ok()
    }

    /// The pattern `Some(pat)` that goes on with a walk, and the type of `pat`.
    pub(super) fn item_of(&self, walk: &Walk) -> Ty {
        self.as_option(self.ty_of(walk.next)).unwrap_or(Ty::Error)
    }

    pub(super) fn some_of(&mut self, walk: &Walk, pat: u32, span: Span) -> u32 {
        let ty = self.ty_of(walk.next);
        self.variant_pat(self.option_def(), ty, SOME, pat, span)
    }
}
