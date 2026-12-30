//! Views of values that stand one after another: slicing, and the coercions
//! that make a view of a whole value.

use mote_base::{Code, Span, Symbol, intern};
use mote_syntax::SyntaxKind;
use mote_syntax::ast::{self, AstNode};

use super::{Checker, Site};
use crate::body::{ExprId, ExprKind, PatKind, Stmt};
use crate::ty::{IntTy, Ty, TyList};

/// What holds elements one after another.
#[derive(Clone, Copy)]
pub(super) enum Seq {
    /// The element and the length.
    Array(Ty, Ty),
    Slice(Ty),
    MutSlice(Ty),
    List(Ty),
}

impl Seq {
    pub(super) fn element(self) -> Ty {
        match self {
            Seq::Array(element, _)
            | Seq::Slice(element)
            | Seq::MutSlice(element)
            | Seq::List(element) => element,
        }
    }
}

/// The bounds of a slicing, each written or left open.
struct Bounds {
    start: Option<ExprId>,
    end: Option<ExprId>,
    inclusive: bool,
}

impl Checker<'_, '_> {
    /// The elements `ty` holds in order.
    pub(super) fn elements_of(&self, ty: Ty) -> Option<Seq> {
        let Ty::Adt(def, args) = self.table.resolve(ty) else {
            return None;
        };
        let element = *args.as_slice().first()?;
        if Some(def) == self.map.array_def() {
            return Some(Seq::Array(element, *args.as_slice().get(1)?));
        }
        if Some(def) == self.map.std_item("list", "List") {
            return Some(Seq::List(element));
        }
        if Some(def) == self.map.std_item("list", "Slice") {
            return Some(Seq::Slice(element));
        }
        (Some(def) == self.map.std_item("list", "MutSlice")).then_some(Seq::MutSlice(element))
    }

    pub(super) fn slice_of(&self, element: Ty) -> Ty {
        self.list_item("Slice", element)
    }

    pub(super) fn mut_slice_of(&self, element: Ty) -> Ty {
        self.list_item("MutSlice", element)
    }

    fn list_item(&self, name: &str, element: Ty) -> Ty {
        self.map
            .std_item("list", name)
            .map_or(Ty::Error, |def| Ty::Adt(def, TyList::new(&[element])))
    }

    /// The type a `Ref<T>` or `MutRef<T>` names the place of.
    pub(super) fn referred(&self, ty: Ty) -> Option<Ty> {
        match self.table.resolve(ty) {
            Ty::Adt(def, args)
                if Some(def) == self.map.std_item("list", "MutRef")
                    || Some(def) == self.map.std_item("list", "Ref")
                    || Some(def) == self.map.std_item("arena", "ArenaRef") =>
            {
                let item = args.as_slice().first();
                item.map(|&t| self.table.resolve(t))
            }
            _ => None,
        }
    }

    /// Whether `ty` is an `ArenaRef`.
    pub(super) fn is_arena_ref(&self, ty: Ty) -> bool {
        let def = self.map.std_item("arena", "ArenaRef");
        matches!(self.table.resolve(ty), Ty::Adt(found, _) if Some(found) == def)
    }

    /// Whether `ty` names a place that is only read.
    pub(super) fn is_read_reference(&self, ty: Ty) -> bool {
        let def = self.map.std_item("list", "Ref");
        matches!(self.table.resolve(ty), Ty::Adt(found, _) if Some(found) == def)
    }

    /// What `id` of type `ty` is read through: the place, for a reference.
    pub(super) fn dereferenced(&mut self, id: ExprId, ty: Ty) -> (ExprId, Ty) {
        let Some(referred) = self.referred(ty) else {
            return (id, ty);
        };
        let span = self.body.expr(id).span;
        (self.push(referred, span, ExprKind::Deref(id)), referred)
    }

    /// `id`, or the `List` or `String` inside it for an `ArenaList` or
    /// `ArenaString`, unless that type has the member `name` itself.
    pub(super) fn arena_value(&mut self, id: ExprId, ty: Ty, name: Option<Symbol>) -> (ExprId, Ty) {
        let (id, ty) = self.dereferenced(id, ty);
        let Ty::Adt(def, args) = self.table.resolve(ty) else {
            return (id, ty);
        };
        let def = Some(def);
        let inner = if def == self.map.std_item("arena", "ArenaList") {
            let element = args.as_slice().first();
            element.map(|&element| self.list_item("List", element))
        } else if def == self.map.std_item("arena", "ArenaString") {
            Some(Ty::String)
        } else {
            None
        };
        let Some(inner) = inner else {
            return (id, ty);
        };
        if name.is_some_and(|name| self.member_names(ty).contains(&name.as_str())) {
            return (id, ty);
        }
        let span = self.body.expr(id).span;
        let field = ExprKind::Field { base: id, field: 0 };
        (self.push(inner, span, field), inner)
    }

    /// The whole of `id` seen as a `ty`.
    pub(super) fn view(&mut self, id: ExprId, ty: Ty) -> ExprId {
        let span = self.body.expr(id).span;
        let kind = ExprKind::Slice {
            base: id,
            start: None,
            end: None,
            inclusive: false,
        };
        self.push(ty, span, kind)
    }

    /// Coercion 6 of `id` to `expected`, if it is one.
    pub(super) fn borrow_as(&mut self, id: ExprId, expected: Ty) -> Option<ExprId> {
        let found = self.table.resolve(self.ty_of(id));
        if expected == Ty::StrSlice {
            return (found == Ty::String).then(|| self.view(id, Ty::StrSlice));
        }
        let Some(Seq::Slice(wanted)) = self.elements_of(expected) else {
            return None;
        };
        let element = match self.elements_of(found) {
            Some(Seq::Array(element, _) | Seq::MutSlice(element) | Seq::List(element)) => element,
            Some(Seq::Slice(_)) => return None,
            None if found == Ty::StrSlice => Ty::Int(IntTy::U8),
            None => return None,
        };
        let expected = self.table.resolve(expected);
        self.table
            .unify(wanted, element)
            .then(|| self.view(id, expected))
    }

    /// The `MutSlice` of an argument marked `var`, when the parameter is one.
    pub(super) fn lend_mutably(&mut self, id: ExprId, expected: Ty) -> Option<ExprId> {
        let Some(Seq::MutSlice(wanted)) = self.elements_of(expected) else {
            return None;
        };
        let Some(Seq::Array(element, _) | Seq::List(element)) = self.elements_of(self.ty_of(id))
        else {
            return None;
        };
        self.require_mutable(id);
        if !self.table.unify(wanted, element) {
            return None;
        }
        let ty = self.table.resolve(expected);
        Some(self.view(id, ty))
    }

    /// What slicing `ty` gives.
    fn sliced(&self, ty: Ty) -> Option<Ty> {
        match self.table.resolve(ty) {
            Ty::String | Ty::StrSlice => Some(Ty::StrSlice),
            ty => match self.elements_of(ty)? {
                Seq::MutSlice(element) => Some(self.mut_slice_of(element)),
                seq => Some(self.slice_of(seq.element())),
            },
        }
    }

    /// The range type `ty` is, by name.
    fn range_name(&self, ty: Ty) -> Option<(&'static str, Ty)> {
        let Ty::Adt(def, args) = self.table.resolve(ty) else {
            return None;
        };
        let name = [
            "Range",
            "RangeInclusive",
            "RangeFrom",
            "RangeTo",
            "RangeFull",
        ]
        .into_iter()
        .find(|name| self.map.std_item("range", name) == Some(def))?;
        let item = args.as_slice().first().copied().unwrap_or(Ty::INT);
        Some((name, item))
    }

    /// `base[range]`, or `None` when the index is not a range. `index` is the
    /// checked index when it was not written as a range.
    pub(super) fn slicing(
        &mut self,
        base: ExprId,
        written: &ast::Expr,
        index: Option<ExprId>,
        span: Span,
    ) -> Option<ExprId> {
        let ty = self.ty_of(base);
        let result = self.sliced(ty)?;
        let (stmts, bounds) = match (written, index) {
            (ast::Expr::RangeExpr(range), _) => (Vec::new(), self.written_bounds(range)),
            (_, Some(index)) => {
                let range = self.ty_of(index);
                let (name, item) = self.range_name(range)?;
                self.table.unify(Ty::INT, item);
                self.range_bounds(index, name, span)
            }
            _ => return None,
        };
        let kind = ExprKind::Slice {
            base,
            start: bounds.start,
            end: bounds.end,
            inclusive: bounds.inclusive,
        };
        let slice = self.push(result, span, kind);
        if stmts.is_empty() {
            return Some(slice);
        }
        let kind = ExprKind::Block {
            stmts,
            tail: Some(slice),
        };
        Some(self.push(result, span, kind))
    }

    fn written_bounds(&mut self, range: &ast::RangeExpr) -> Bounds {
        let inclusive = range
            .syntax()
            .children_with_tokens()
            .any(|e| e.kind() == SyntaxKind::DOT2_EQ);
        let start = range.start().map(|start| self.index_bound(&start));
        let end = range.end().map(|end| self.index_bound(&end));
        Bounds {
            start,
            end,
            inclusive,
        }
    }

    fn index_bound(&mut self, expr: &ast::Expr) -> ExprId {
        let id = self.expr(expr, Some(Ty::INT));
        let found = self.ty_of(id);
        if found != Ty::Never && !self.table.unify(Ty::INT, found) {
            let span = self.body.expr(id).span;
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
        id
    }

    /// The bounds held by a value of the range type `name`.
    fn range_bounds(&mut self, range: ExprId, name: &str, span: Span) -> (Vec<Stmt>, Bounds) {
        let ty = self.ty_of(range);
        let local = self.local(intern("range"), ty, false, span);
        let pat = self.pat_id(ty, span, PatKind::Binding { local, sub: None });
        let stmts = vec![Stmt::Let {
            pat,
            init: Some(range),
            otherwise: None,
        }];
        // `start` is the first field of each that has one, `end` the next.
        let (start, end) = match name {
            "Range" | "RangeInclusive" => (Some(0), Some(1)),
            "RangeFrom" => (Some(0), None),
            "RangeTo" => (None, Some(0)),
            _ => (None, None),
        };
        let mut field = |at: Option<u32>| {
            at.map(|field| {
                let base = self.push(ty, span, ExprKind::Local(local));
                self.push(Ty::INT, span, ExprKind::Field { base, field })
            })
        };
        let bounds = Bounds {
            start: field(start),
            end: field(end),
            inclusive: name == "RangeInclusive",
        };
        (stmts, bounds)
    }

    /// The array `expected` stands for where an array literal is written for a
    /// slice.
    pub(super) fn literal_for_slice(&self, expected: Option<Ty>) -> Option<Ty> {
        let expected = expected?;
        match self.elements_of(self.as_option(expected).unwrap_or(expected))? {
            Seq::Slice(element) => Some(element),
            _ => None,
        }
    }

    pub(super) fn coerce_borrow(&mut self, id: ExprId, expected: Ty, site: Site) -> Option<ExprId> {
        match site {
            Site::Borrow => self.borrow_as(id, expected),
            Site::Plain => None,
        }
    }
}
