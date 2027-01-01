//! Operators, assignment, places and casts.

use mote_base::{Code, Span, Symbol};
use mote_syntax::ast::{self, AstNode};
use mote_syntax::{SyntaxElement, SyntaxNode, SyntaxToken};

use super::index::Lifted;
use super::slice::Seq;
use super::{Checker, Site};
use crate::body::{BinaryOp, ExprId, ExprKind, Literal, UnaryOp};
use crate::defs::Pointer;
use crate::infer::VarKind;
use crate::lang::Lang;
use crate::ty::{DefKind, IntTy, Ty};

/// The kind of value an operator looks at.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Signed,
    Unsigned,
    Float,
    Bool,
    Char,
    Text,
    Other,
    /// Reported, or not known.
    Unknown,
}

impl Class {
    fn integer(self) -> bool {
        matches!(self, Class::Signed | Class::Unsigned)
    }
}

/// The right operand of an operator: as written, or checked already.
#[derive(Clone, Copy)]
pub(super) enum Operand<'a> {
    Written(&'a ast::Expr),
    Checked(ExprId),
}

/// Whether the expression is the literal `null`.
pub(super) fn is_null(expr: &ast::Expr) -> bool {
    matches!(expr, ast::Expr::Literal(l) if l.syntax().text().to_string().trim() == "null")
}

/// Whether a place can be changed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    Mutable,
    /// An element of a `Slice`, which is only read.
    ReadOnly,
    /// The root binding cannot change.
    Immutable(crate::body::LocalId),
    Temporary,
    /// A field of a class that is set only at construction.
    Fixed(Symbol),
}

/// The operator token of a node.
pub(crate) fn operator(node: &SyntaxNode) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(SyntaxElement::into_token)
        .find(|t| {
            let text = t.text();
            !text.trim().is_empty() && !text.starts_with('/')
                || text.starts_with("/=")
                || text == "/"
        })
}

pub(crate) fn binary_op(text: &str) -> Option<BinaryOp> {
    Some(match text {
        "+" => BinaryOp::Add,
        "-" => BinaryOp::Subtract,
        "*" => BinaryOp::Multiply,
        "/" => BinaryOp::Divide,
        "%" => BinaryOp::Remainder,
        "&" => BinaryOp::BitAnd,
        "|" => BinaryOp::BitOr,
        "^" => BinaryOp::BitXor,
        "<<" => BinaryOp::ShiftLeft,
        ">>" => BinaryOp::ShiftRight,
        "==" => BinaryOp::Equal,
        "!=" => BinaryOp::NotEqual,
        "<" => BinaryOp::Less,
        "<=" => BinaryOp::LessEqual,
        ">" => BinaryOp::Greater,
        ">=" => BinaryOp::GreaterEqual,
        "&&" => BinaryOp::And,
        "||" => BinaryOp::Or,
        _ => return None,
    })
}

impl Checker<'_, '_> {
    pub(super) fn operand(&mut self, operand: Operand<'_>, expected: Ty) -> ExprId {
        match operand {
            Operand::Written(expr) => self.expr(expr, Some(expected)),
            Operand::Checked(id) => id,
        }
    }

    fn class(&self, ty: Ty) -> Class {
        match self.table.resolve(ty) {
            Ty::Int(int) if int.signed() => Class::Signed,
            Ty::Int(_) => Class::Unsigned,
            Ty::Float(_) => Class::Float,
            Ty::Bool => Class::Bool,
            Ty::Char => Class::Char,
            Ty::String | Ty::StrSlice => Class::Text,
            var @ Ty::Var(_) => match self.table.kind(var) {
                Some(VarKind::Int) => Class::Signed,
                Some(VarKind::Float) => Class::Float,
                _ => Class::Unknown,
            },
            Ty::Error | Ty::Never | Ty::Len(..) | Ty::Expr(..) | Ty::Code(..) => Class::Unknown,
            Ty::Null
            | Ty::Adt(..)
            | Ty::Param(_)
            | Ty::Proj(..)
            | Ty::Fn(..)
            | Ty::Closure(..)
            | Ty::Dyn(..) => Class::Other,
        }
    }

    pub(super) fn undefined(&mut self, op: &str, ty: Ty, span: Span, help: &str) {
        if self.long_tuple(ty) {
            self.tuple_arity(ty, span);
            return;
        }
        let name = self.name_of_ty(ty);
        if self.is_param(ty) {
            self.report(
                Code::E3020,
                span,
                format!("`{name}` does not support `{op}`"),
                "A type parameter has only what its bounds promise.",
                "bound it by the trait of the operator",
            );
            return;
        }
        self.report(
            Code::E2005,
            span,
            format!("`{op}` is not defined for `{name}`"),
            "An operator works on the scalar types and on types that implement its trait.",
            help,
        );
    }

    pub(super) fn prefix(
        &mut self,
        prefix: &ast::PrefixExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let (Some(token), Some(operand)) = (operator(prefix.syntax()), prefix.operand()) else {
            return self.poison(span);
        };
        let id = self.expr(&operand, expected);
        let ty = self.ty_of(id);
        let class = self.class(ty);
        let (op, fits) = match token.text() {
            "-" => (
                UnaryOp::Negate,
                matches!(class, Class::Signed | Class::Float),
            ),
            "!" => (UnaryOp::Not, class == Class::Bool),
            _ => (UnaryOp::BitNot, class.integer()),
        };
        if class == Class::Other {
            let (lang, method) = Lang::of_unary(op);
            if let Some(call) = self.operator_call(lang, method, id, None, span) {
                return call;
            }
        }
        if op == UnaryOp::Negate
            && matches!(self.body.expr(id).kind, ExprKind::Literal(Literal::Int(_)))
            && !self.negated.insert(id)
        {
            self.negated.remove(&id);
        }
        if !fits && class != Class::Unknown {
            let help = match op {
                UnaryOp::Not if class.integer() => "use `~` to flip the bits",
                _ => "use an operand of a fitting type",
            };
            self.negated.remove(&id);
            self.undefined(token.text(), ty, span, help);
            return self.poison(span);
        }
        self.push(ty, span, ExprKind::Unary { op, operand: id })
    }

    pub(super) fn binary(
        &mut self,
        binary: &ast::BinaryExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let (Some(token), Some(lhs), Some(rhs)) =
            (operator(binary.syntax()), binary.lhs(), binary.rhs())
        else {
            return self.poison(span);
        };
        let text = token.text().to_string();
        let Some(op) = binary_op(&text) else {
            return self.coalesce(&lhs, &rhs, span, expected);
        };
        if matches!(op, BinaryOp::And | BinaryOp::Or) {
            let side = |this: &mut Self, value: &ast::Expr| {
                let id = this.expr(value, Some(Ty::Bool));
                this.coerce_as(id, Ty::Bool, Site::Plain, Code::E2008, "not a condition")
            };
            let lhs = side(self, &lhs);
            let rhs = self.branching(|c| side(c, &rhs));
            return self.push(Ty::Bool, span, ExprKind::Binary { op, lhs, rhs });
        }
        let compares = matches!(
            op,
            BinaryOp::Equal
                | BinaryOp::NotEqual
                | BinaryOp::Less
                | BinaryOp::LessEqual
                | BinaryOp::Greater
                | BinaryOp::GreaterEqual
        );
        let hint = expected.filter(|_| !compares);
        let equality = matches!(op, BinaryOp::Equal | BinaryOp::NotEqual);
        let equal = op == BinaryOp::Equal;
        // `null == x`.
        if equality && is_null(&lhs) && !is_null(&rhs) {
            let right = self.expr(&rhs, None);
            self.select();
            let right_ty = self.ty_of(right);
            if self.as_option(right_ty).is_some() {
                return self.is_null(right, equal, span);
            }
            if right_ty != Ty::Error {
                self.undefined(
                    &text,
                    right_ty,
                    span,
                    "only an optional is compared with `null`",
                );
            }
            return self.poison(span);
        }
        let left = self.expr(&lhs, hint);
        let left_ty = self.ty_of(left);
        let optional = self.as_option(left_ty).is_some();
        if equality && optional && is_null(&rhs) {
            return self.is_null(left, equal, span);
        }
        let mut written = Operand::Written(&rhs);
        // `==` also compares a `T` with a `T?`.
        if equality && !optional && !is_null(&rhs) && self.class(left_ty) != Class::Unknown {
            let right = self.expr(&rhs, Some(left_ty));
            self.select();
            written = Operand::Checked(right);
            let right_ty = self.ty_of(right);
            if self.as_option(right_ty).is_some() {
                let left = self.coerce(left, right_ty, Site::Plain);
                if let Some((lang, method)) = Lang::of_operator(op)
                    && let Some(call) = self.operator_call(lang, method, left, Some(written), span)
                {
                    return call;
                }
            }
        }
        let left_ty = self.ty_of(left);
        // A `StrSlice` compares by the traits `std` gives it, and a `String`
        // beside one is read as a `StrSlice`.
        let (mut left, mut left_ty) = (left, left_ty);
        let mut sliced_text = false;
        if compares && matches!(self.table.resolve(left_ty), Ty::String | Ty::StrSlice) {
            let mut right = self.operand(written, left_ty);
            let (of_left, of_right) = (self.ty_of(left), self.ty_of(right));
            let slices = [of_left, of_right].map(|t| self.table.resolve(t) == Ty::StrSlice);
            let owned = [of_left, of_right].map(|t| self.table.resolve(t) == Ty::String);
            if slices[0] && owned[1] {
                right = self.view(right, Ty::StrSlice);
            } else if slices[1] && owned[0] {
                left = self.view(left, Ty::StrSlice);
                left_ty = Ty::StrSlice;
            }
            let right_ty = self.ty_of(right);
            sliced_text = self.table.resolve(left_ty) == Ty::StrSlice
                && self.table.resolve(right_ty) == Ty::StrSlice;
            written = Operand::Checked(right);
        }
        // `std` says what a `String` and a text add to.
        let of_string =
            (compares || op == BinaryOp::Add) && self.table.resolve(left_ty) == Ty::String;
        let by_trait = self.class(left_ty) == Class::Other || sliced_text || of_string;
        if by_trait
            && let Some((lang, method)) = Lang::of_operator(op)
            && let Some(call) = self.operator_call(lang, method, left, Some(written), span)
        {
            return call;
        }
        let (right, result) = self.operands(op, &text, left, left_ty, written, span);
        let result = if compares && result != Ty::Error {
            Ty::Bool
        } else {
            result
        };
        let kind = ExprKind::Binary {
            op,
            lhs: left,
            rhs: right,
        };
        self.push(result, span, kind)
    }

    /// Checks the right operand against the left and the operator against
    /// both. Gives the operand and the type computed in.
    fn operands(
        &mut self,
        op: BinaryOp,
        text: &str,
        left: ExprId,
        left_ty: Ty,
        rhs: Operand<'_>,
        span: Span,
    ) -> (ExprId, Ty) {
        use BinaryOp as B;
        if matches!(op, B::ShiftLeft | B::ShiftRight) {
            let right = match rhs {
                Operand::Written(expr) => self.expr(expr, None),
                Operand::Checked(id) => id,
            };
            let right_ty = self.ty_of(right);
            for (ty, class) in [
                (left_ty, self.class(left_ty)),
                (right_ty, self.class(right_ty)),
            ] {
                if !class.integer() && class != Class::Unknown {
                    self.undefined(text, ty, span, "shift integers");
                    return (right, Ty::Error);
                }
            }
            return (right, left_ty);
        }
        let right = self.operand(rhs, left_ty);
        let right_ty = self.ty_of(right);
        if right_ty != Ty::Never && !self.table.unify(left_ty, right_ty) {
            if let Some(ty) = [left_ty, right_ty]
                .into_iter()
                .find(|&ty| self.is_param(ty))
            {
                self.undefined(text, ty, span, "use a concrete type");
                return (right, Ty::Error);
            }
            // A literal of the other class has its own message.
            let literal = [(left, right_ty), (right, left_ty)]
                .into_iter()
                .find(|&(id, other)| {
                    matches!(self.body.expr(id).kind, ExprKind::Literal(Literal::Int(_)))
                        && self.class(other) == Class::Float
                });
            if let Some((id, other)) = literal {
                let found = self.ty_of(id);
                self.mismatch(id, other, found, Code::E2004, "operands differ");
            } else {
                let (a, b) = (self.name_of_ty(left_ty), self.name_of_ty(right_ty));
                self.report(
                    Code::E2004,
                    span,
                    format!("the operands of `{text}` are `{a}` and `{b}`"),
                    "Both operands of an operator have the same type.",
                    format!("cast one side, as in `value as {a}`"),
                );
            }
            return (right, Ty::Error);
        }
        let class = self.class(left_ty);
        if class == Class::Unknown {
            return (right, self.table.resolve(left_ty));
        }
        let fits = match op {
            B::Add | B::Subtract | B::Multiply | B::Divide | B::Remainder => {
                class.integer() || class == Class::Float
            }
            B::BitAnd | B::BitOr | B::BitXor => class.integer() || class == Class::Bool,
            B::Equal | B::NotEqual => {
                class.integer() || matches!(class, Class::Float | Class::Bool | Class::Char)
            }
            _ => class.integer() || matches!(class, Class::Float | Class::Bool | Class::Char),
        };
        if fits {
            return (right, left_ty);
        }
        let adt = matches!(self.table.resolve(left_ty), Ty::Adt(..));
        if class == Class::Text {
            self.unsupported(span, "operators on strings");
        } else if adt {
            self.undefined(text, left_ty, span, "compare the parts with `match`");
        } else {
            self.undefined(text, left_ty, span, "use operands of a fitting type");
        }
        (right, Ty::Error)
    }

    /// The name of a field reached through a class reference, and whether it
    /// is `var`.
    fn class_field(&mut self, base: ExprId, field: u32) -> Option<(Symbol, bool)> {
        let ty = self.ty_of(base);
        let Ty::Adt(def, _) = self.table.resolve(ty) else {
            return None;
        };
        if !self.map.is_class(def) {
            return None;
        }
        let adt = self.adt(def)?;
        let field = adt.variants.first()?.fields.get(field as usize)?;
        Some((field.name, field.mutable))
    }

    /// Whether a value of `ty` is a reference to a class object.
    pub(super) fn is_class_ty(&mut self, ty: Ty) -> bool {
        matches!(self.table.resolve(ty), Ty::Adt(def, _) if self.map.is_class(def))
    }

    /// Where the value `id` is, asked in order to change it.
    pub(super) fn place(&mut self, id: ExprId) -> Place {
        match self.body.expr(id).kind {
            ExprKind::Local(local) => {
                self.changed.push(local);
                let name = self.body.local(local).name;
                // The receiver of a class method is one reference among many.
                if name.as_str() == "self" && self.is_class_ty(self.body.local(local).ty) {
                    return Place::Fixed(name);
                }
                if self.body.local(local).mutable {
                    Place::Mutable
                } else {
                    Place::Immutable(local)
                }
            }
            ExprKind::Field { base, field } => match self.class_field(base, field) {
                Some((_, true)) => Place::Mutable,
                Some((name, false)) => Place::Fixed(name),
                None => self.place(base),
            },
            // An element of a `MutSlice` is written whatever holds the slice.
            ExprKind::Index { base, .. } => {
                if let ExprKind::Index { written, .. } = &mut self.body.exprs[id as usize].kind {
                    *written = true;
                }
                match self.elements_of(self.ty_of(base)) {
                    Some(Seq::Slice(_)) => Place::ReadOnly,
                    Some(Seq::MutSlice(_)) => {
                        self.place(base);
                        Place::Mutable
                    }
                    _ => self.place(base),
                }
            }
            ExprKind::Deref(reference) if self.is_read_reference(self.ty_of(reference)) => {
                Place::ReadOnly
            }
            // An `ArenaRef` names a shared place, written like a class field.
            ExprKind::Deref(reference) if self.is_arena_ref(self.ty_of(reference)) => {
                Place::Mutable
            }
            // A `MutRef` names a place that may change.
            ExprKind::Deref(reference) => {
                self.place(reference);
                Place::Mutable
            }
            // A reported expression is not reported again.
            ExprKind::Error => Place::Mutable,
            _ => Place::Temporary,
        }
    }

    pub(super) fn assign(&mut self, assign: &ast::AssignExpr, span: Span) -> ExprId {
        let (Some(token), Some(target), Some(value)) =
            (operator(assign.syntax()), assign.target(), assign.value())
        else {
            return self.poison(span);
        };
        let place = self.place_expr(&target);
        let through = self.writes_through_index(place);
        let held = if through {
            self.place_through_index(place)
        } else {
            self.place(place)
        };
        match held {
            Place::Mutable => {}
            // A declaration without a value is assigned once.
            Place::Immutable(local)
                if self.body.local(local).deferred
                    && token.text() == "="
                    && matches!(self.body.expr(place).kind, ExprKind::Local(_)) => {}
            Place::Immutable(local) => {
                let name = self.body.local(local).name;
                let at = self.body.expr(place).span;
                let declared = self.body.local(local).span;
                self.diags.push(
                    crate::report::error(
                        Code::E2041,
                        at,
                        format!("`{name}` cannot be changed"),
                        "Only a `var` binding or parameter changes.",
                        "declare it with `var`",
                    )
                    .secondary(declared, "declared here"),
                );
            }
            Place::ReadOnly => {
                let at = self.body.expr(place).span;
                self.report(
                    Code::E2042,
                    at,
                    "an element of a `Slice` cannot be assigned to",
                    "A `Slice` is read only.",
                    "take a `MutSlice`",
                );
            }
            Place::Fixed(name) if name.as_str() == "self" => {
                let at = self.body.expr(place).span;
                self.report(
                    Code::E2041,
                    at,
                    "`self` of a class cannot be replaced",
                    "A method is called on an object through a reference that stays.",
                    "change the `var` fields of the object",
                );
            }
            Place::Fixed(name) => {
                let at = self.body.expr(place).span;
                self.report(
                    Code::E2041,
                    at,
                    format!("the field `{name}` cannot be changed"),
                    "A class field is assigned after construction only when it is `var`.",
                    "declare the field with `var`",
                );
            }
            Place::Temporary => {
                let at = self.body.expr(place).span;
                self.report(
                    Code::E2042,
                    at,
                    "this cannot be assigned to",
                    "A variable or a field of one is assigned.",
                    "assign to a variable",
                );
            }
        }
        let text = token.text().to_string();
        if !through {
            return self.store(place, &text, &value, span);
        }
        if let Some((receiver, at)) = self.indexed(place)
            && text == "="
        {
            return self.assign_index(receiver, at, &value, span);
        }
        let mut lifted = Lifted::default();
        let place = self.lift(place, &mut lifted);
        let write = self.store(place, &text, &value, span);
        self.written_back(lifted, write, span)
    }

    /// The assignment `text` of `value` to a place that may change.
    fn store(&mut self, place: ExprId, text: &str, value: &ast::Expr, span: Span) -> ExprId {
        let place_ty = self.ty_of(place);
        if text == "??=" {
            return self.coalesce_assign(place, value, span);
        }
        let (value, op) = if text == "=" {
            let id = self.expr(value, Some(place_ty));
            (self.coerce(id, place_ty, Site::Plain), None)
        } else if let Some(op) = binary_op(text.trim_end_matches('=')) {
            if self.class(place_ty) == Class::Other
                && let Some(method) = Lang::assign_method(op)
            {
                let lang = Lang::Assign(op);
                if let Some(call) =
                    self.operator_call(lang, &method, place, Some(Operand::Written(value)), span)
                {
                    return call;
                }
                // `a op= b` is `a = a op b` without the compound trait.
                if let Some((lang, method)) = Lang::of_operator(op)
                    && let Some(call) =
                        self.operator_call(lang, method, place, Some(Operand::Written(value)), span)
                {
                    let value = self.coerce(call, place_ty, Site::Plain);
                    let kind = ExprKind::Assign {
                        op: None,
                        place,
                        value,
                    };
                    return self.push(Ty::Null, span, kind);
                }
            }
            (
                self.operands(op, text, place, place_ty, Operand::Written(value), span)
                    .0,
                Some(op),
            )
        } else {
            self.unsupported(span, "optional values");
            (self.expr(value, None), None)
        };
        self.push(Ty::Null, span, ExprKind::Assign { op, place, value })
    }

    /// What `ty` allows, if it is a thin pointer.
    fn pointer_of(&self, ty: Ty) -> Option<Pointer> {
        match self.table.resolve(ty) {
            Ty::Adt(def, _) => self.map.pointer(def),
            _ => None,
        }
    }

    /// Checks a cast to or from a thin pointer, and says whether it is one.
    fn pointer_cast(&mut self, operand: ExprId, source: Ty, target: Ty, span: Span) -> bool {
        let address = Ty::Int(IntTy::USize);
        let allowed = match (self.pointer_of(source), self.pointer_of(target)) {
            (Some(_), None) => self.table.resolve(target) == address,
            (None, Some(_)) if self.table.resolve(source) == address => {
                self.unsafe_operation(Code::E4200, span, "making a pointer from an address");
                if matches!(
                    self.body.expr(operand).kind,
                    ExprKind::Literal(Literal::Int(0))
                ) {
                    self.report(
                        Code::E4204,
                        span,
                        "a pointer is never null",
                        "No pointer holds the address 0.",
                        "use `Option` of the pointer type and `null`",
                    );
                }
                true
            }
            (Some(from), Some(to)) if !from.raw || to.raw => {
                if to.writes && !from.writes {
                    self.unsafe_operation(
                        Code::E4200,
                        span,
                        "a cast that adds permission to write",
                    );
                }
                true
            }
            _ => false,
        };
        if !allowed {
            let (a, b) = (self.name_of_ty(source), self.name_of_ty(target));
            self.report(
                Code::E2006,
                span,
                format!("cannot cast `{a}` to `{b}`"),
                "A pointer converts to another pointer and to and from `USize`. Typed pointers \
                 come from bytes by `bind_memory`.",
                "cast through `USize` or call `bind_memory`",
            );
        }
        allowed
    }

    pub(super) fn cast(&mut self, cast: &ast::CastExpr, span: Span) -> ExprId {
        let (Some(operand), Some(written)) = (cast.expr(), cast.ty()) else {
            return self.poison(span);
        };
        let target = self.lower_type(&written);
        let target = self.table.zonk(target);
        if let Some(object) = crate::dyns::dyn_of(target) {
            let operand = self.expr(&operand, object.signature());
            return self.as_dyn(operand, target, span);
        }
        // A literal cast to a pointer is an address.
        let expected = self.pointer_of(target).map(|_| Ty::Int(IntTy::USize));
        let operand = self.expr(&operand, expected);
        let source = self.ty_of(operand);
        if let Some(address) = expected
            && matches!(self.table.resolve(source), Ty::Var(_))
        {
            self.table.unify(address, source);
        }
        let source = self.table.zonk(source);
        let (from, to) = (self.class(source), self.class(target));
        if source != target
            && from != Class::Unknown
            && to != Class::Unknown
            && (self.pointer_of(source).is_some() || self.pointer_of(target).is_some())
        {
            if !self.pointer_cast(operand, source, target, span) {
                return self.poison(span);
            }
            return self.push(target, span, ExprKind::Cast(operand));
        }
        let allowed = source == target
            || from == Class::Unknown
            || to == Class::Unknown
            || (from.integer() && (to.integer() || to == Class::Float))
            || (from == Class::Float && (to.integer() || to == Class::Float))
            || (matches!(from, Class::Bool | Class::Char) && to.integer())
            || (self.table.resolve(source) == Ty::Int(crate::ty::IntTy::U8) && to == Class::Char)
            || (to.integer() && self.c_like(source));
        if !allowed {
            if let Some(ty) = [source, target].into_iter().find(|&ty| self.is_param(ty)) {
                self.undefined("as", ty, span, "use a concrete type");
                return self.poison(span);
            }
            let (a, b) = (self.name_of_ty(source), self.name_of_ty(target));
            self.report(
                Code::E2006,
                span,
                format!("cannot cast `{a}` to `{b}`"),
                "`as` converts between numbers and from booleans, characters and unit enums.",
                "compare or `match` to get the value",
            );
            return self.poison(span);
        }
        self.push(target, span, ExprKind::Cast(operand))
    }

    fn is_param(&self, ty: Ty) -> bool {
        matches!(self.table.resolve(ty), Ty::Param(_) | Ty::Proj(..))
    }

    fn c_like(&mut self, ty: Ty) -> bool {
        let Ty::Adt(def, _) = self.table.resolve(ty) else {
            return false;
        };
        self.kind_of(def) == Some(DefKind::Enum) && self.adt(def).is_some_and(|a| a.is_c_like())
    }
}
