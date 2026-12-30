//! Array literals, indexing and the length of an array.

use mote_base::{Code, Span};
use mote_syntax::ast::{self, AstNode};

use super::ops::Operand;
use super::slice::Seq;
use super::{Checker, Site};
use crate::body::{ExprId, ExprKind, Literal};
use crate::infer::VarKind;
use crate::lang::Lang;
use crate::lower::{Length, array_length};
use crate::ty::ConstType;
use crate::ty::{Ty, TyList};

impl Checker<'_, '_> {
    /// The element type and length of a `[T; N]`.
    pub(super) fn as_array(&self, ty: Ty) -> Option<(Ty, Ty)> {
        match self.table.resolve(ty) {
            Ty::Adt(def, args) if Some(def) == self.map.array_def() => match *args.as_slice() {
                [element, length] => Some((element, length)),
                _ => None,
            },
            _ => None,
        }
    }

    fn array_of(&self, element: Ty, length: Ty) -> Ty {
        self.map.array_def().map_or(Ty::Error, |def| {
            Ty::Adt(def, TyList::new(&[element, length]))
        })
    }

    /// The expected element type and length, through an optional.
    fn expected_array(&self, expected: Option<Ty>) -> Option<(Ty, Ty)> {
        let expected = expected?;
        self.as_array(self.as_option(expected).unwrap_or(expected))
            .or_else(|| {
                let element = self.literal_for_slice(Some(expected))?;
                Some((element, element))
            })
    }

    /// A list literal without an expected array type.
    fn not_an_array(&mut self, span: Span, empty: bool) -> ExprId {
        if empty {
            self.report(
                Code::E2009,
                span,
                "the type of an empty literal must be written",
                "Types are inferred from left to right.",
                "write the type, as in `let a: [Int; 0] = []`",
            );
        } else {
            self.unsupported(span, "lists; an array literal needs an array type");
        }
        self.poison(span)
    }

    fn element(&mut self, expr: &ast::Expr, element: Ty) -> ExprId {
        let id = self.expr(expr, Some(element));
        self.coerce(id, element, Site::Plain)
    }

    /// `[a, b, c]`.
    pub(super) fn array_literal(
        &mut self,
        array: &ast::ArrayExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let written: Vec<ast::Expr> = array.elements().collect();
        let Some((element, _)) = self.expected_array(expected) else {
            for expr in &written {
                self.expr(expr, None);
            }
            return self.not_an_array(span, written.is_empty());
        };
        let elements: Vec<ExprId> = written.iter().map(|e| self.element(e, element)).collect();
        let ty = self.array_of(element, Ty::Len(elements.len() as u64, ConstType::LENGTH));
        self.push(ty, span, ExprKind::Array { elements })
    }

    /// `[v; N]`.
    pub(super) fn repeat(
        &mut self,
        repeat: &ast::RepeatExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let (Some(value), Some(count)) = (repeat.value(), repeat.count()) else {
            return self.poison(span);
        };
        let Some((element, _)) = self.expected_array(expected) else {
            self.expr(&value, None);
            return self.not_an_array(span, false);
        };
        let value = self.element(&value, element);
        let at = self.span(count.syntax());
        let length = match array_length(&count) {
            Length::Known(length) => Ty::Len(length, ConstType::LENGTH),
            Length::Invalid => {
                self.report(
                    Code::E2054,
                    at,
                    "this is not a length an array can have",
                    "An array has from 0 to 4294967295 elements.",
                    "write a smaller, positive length",
                );
                return self.poison(span);
            }
            Length::NotInteger => {
                self.report(
                    Code::E2053,
                    at,
                    "an array length is a constant integer",
                    "The length of an array is known when the program is compiled.",
                    "write an integer",
                );
                return self.poison(span);
            }
            Length::Other => self.constant_length(&count),
        };
        let ty = self.array_of(element, length);
        self.push(ty, span, ExprKind::Repeat { value })
    }

    /// `a[i]`.
    pub(super) fn index(&mut self, index: &ast::IndexExpr, span: Span) -> ExprId {
        let (Some(receiver), Some(written)) = (index.receiver(), index.index()) else {
            return self.poison(span);
        };
        let base = self.expr(&receiver, None);
        let ty = self.ty_of(base);
        let (base, ty) = self.arena_value(base, ty, None);
        if let ast::Expr::RangeExpr(_) = written {
            if let Some(slice) = self.slicing(base, &written, None, span) {
                return slice;
            }
            self.expr(&written, None);
            if !matches!(self.table.resolve(ty), Ty::Error | Ty::Never) {
                self.undefined("[..]", ty, span, "slice an array, a slice or a string");
            }
            return self.poison(span);
        }
        let seq = self.elements_of(ty);
        let text = matches!(self.table.resolve(ty), Ty::String | Ty::StrSlice);
        if seq.is_none() && !text {
            let right = Some(Operand::Written(&written));
            if let Some(call) = self.operator_call(Lang::Index, "index", base, right, span) {
                return call;
            }
            self.expr(&written, None);
            if !matches!(self.table.resolve(ty), Ty::Error | Ty::Never) {
                self.undefined("[]", ty, span, "implement `Index`");
            }
            return self.poison(span);
        }
        let at = self.expr(&written, Some(Ty::INT));
        // A range held in a value slices too.
        if let Some(slice) = self.slicing(base, &written, Some(at), span) {
            return slice;
        }
        let Some(seq) = seq else {
            self.report(
                Code::E2052,
                span,
                "a string cannot be indexed by an integer",
                "A string is UTF-8 text, and its characters differ in length.",
                "slice it with a range of byte positions",
            );
            return self.poison(span);
        };
        let found = self.ty_of(at);
        if found != Ty::Never && !self.table.unify(Ty::INT, found) {
            let span = self.body.expr(at).span;
            let found = self.name_of_ty(found);
            self.report(
                Code::E2050,
                span,
                format!("an index is an `Int`, not `{found}`"),
                "Every index and length is an `Int`.",
                "convert the index with `as Int`",
            );
            return self.poison(span);
        }
        if let Seq::Array(_, Ty::Len(length, _)) = seq
            && let Some(value) = self.constant_index(at)
            && !(0..i128::from(length)).contains(&value)
        {
            let span = self.body.expr(at).span;
            self.report(
                Code::E2051,
                span,
                format!("index {value} is out of bounds for length {length}"),
                "An index is at least 0 and less than the length.",
                "use an index inside the array",
            );
        }
        let kind = ExprKind::Index {
            base,
            index: at,
            written: false,
        };
        self.push(seq.element(), span, kind)
    }

    /// The value of an index written as a literal.
    fn constant_index(&self, id: ExprId) -> Option<i128> {
        match self.body.expr(id).kind {
            ExprKind::Literal(Literal::Int(value)) => i128::try_from(value).ok(),
            _ => None,
        }
    }

    /// `a.len()` on an array or a slice, `None` for any other method.
    pub(super) fn array_len(&mut self, receiver: ExprId, span: Span) -> Option<ExprId> {
        let ty = self.ty_of(receiver);
        self.elements_of(ty)?;
        if self.table.kind(ty) == Some(VarKind::Any) {
            return None;
        }
        Some(self.push(Ty::INT, span, ExprKind::Len(receiver)))
    }
}
