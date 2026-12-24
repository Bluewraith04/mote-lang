//! Optionals and `Result`: `null`, wrapping, `!`, `??`, `?.` and `?`.
//!
//! Each operator is written into the body as a `match`.

use mote_base::{Code, Span, intern};
use mote_syntax::ast::{self, AstNode};
use mote_syntax::{SyntaxKind, SyntaxNode};

use super::Checker;
use super::Site;
use crate::body::{Arm, Callee, ExprId, ExprKind, Literal, LocalId, PatId, PatKind, Stmt};
use crate::infer::VarKind;
use crate::lang::Lang;
use crate::solve::Solver;
use crate::traits::{Predicate, trait_member};
use crate::ty::{DefId, Ty, TyList};

const SOME: u32 = 0;
const NONE: u32 = 1;
const OK: u32 = 0;
const ERR: u32 = 1;

/// One `?.` of a chain: the optional and the pattern that names its value.
pub(super) struct Link {
    value: ExprId,
    pat: PatId,
    pub local: LocalId,
}

/// The expression a postfix expression is applied to.
fn below(expr: &ast::Expr) -> Option<ast::Expr> {
    use ast::Expr as E;
    match expr {
        E::FieldExpr(e) => e.receiver(),
        E::MethodCall(e) => e.receiver(),
        E::CallExpr(e) => e.callee(),
        E::IndexExpr(e) => e.receiver(),
        E::UnwrapExpr(e) => e.inner(),
        E::TryExpr(e) => e.inner(),
        E::OptChainExpr(e) => e.receiver(),
        _ => None,
    }
}

/// The nodes of a postfix chain, the whole first.
pub(super) fn spine(expr: &ast::Expr) -> Vec<SyntaxNode> {
    let mut nodes = vec![expr.syntax().clone()];
    let mut next = below(expr);
    while let Some(expr) = next {
        nodes.push(expr.syntax().clone());
        next = below(&expr);
    }
    nodes
}

pub(super) fn has_opt_chain(nodes: &[SyntaxNode]) -> bool {
    nodes.iter().any(|n| n.kind() == SyntaxKind::OPT_CHAIN_EXPR)
}

impl Checker<'_, '_> {
    pub(super) fn option_def(&self) -> Option<DefId> {
        self.map.std_item("option", "Option")
    }

    fn result_def(&self) -> Option<DefId> {
        self.map.std_item("result", "Result")
    }

    /// `T?` of `inner`.
    pub(super) fn option_of(&self, inner: Ty) -> Ty {
        self.option_def()
            .map_or(Ty::Error, |def| Ty::Adt(def, TyList::new(&[inner])))
    }

    /// The `T` of a `T?`.
    pub(super) fn as_option(&self, ty: Ty) -> Option<Ty> {
        match self.table.resolve(ty) {
            Ty::Adt(def, args) if Some(def) == self.option_def() => {
                args.as_slice().first().copied()
            }
            _ => None,
        }
    }

    pub(super) fn as_result(&self, ty: Ty) -> Option<(Ty, Ty)> {
        match self.table.resolve(ty) {
            Ty::Adt(def, args) if Some(def) == self.result_def() => match *args.as_slice() {
                [ok, error] => Some((ok, error)),
                _ => None,
            },
            _ => None,
        }
    }

    fn option_depth(&self, mut ty: Ty) -> u32 {
        let mut depth = 0;
        while let Some(inner) = self.as_option(ty) {
            depth += 1;
            ty = inner;
        }
        depth
    }

    /// The value of `id` where the optional `expected` is needed, wrapped in
    /// `Some` or turned into `None`; `None` when it is not to be changed.
    pub(super) fn wrap(
        &mut self,
        id: ExprId,
        expected: Ty,
        site: Site,
        code: Code,
        message: &str,
    ) -> Option<ExprId> {
        let inner = self.as_option(expected)?;
        let found = self.table.resolve(self.body.expr(id).ty);
        match found {
            Ty::Error | Ty::Never => return None,
            Ty::Var(_) if matches!(self.table.kind(found), Some(VarKind::Any)) => return None,
            Ty::Null => {
                let span = self.body.expr(id).span;
                let none = self.none(expected, span);
                let kind = ExprKind::Block {
                    stmts: vec![Stmt::Expr(id)],
                    tail: Some(none),
                };
                return Some(self.push(expected, span, kind));
            }
            _ => {}
        }
        if self.option_depth(expected) <= self.option_depth(found) {
            return None;
        }
        let id = self.coerce_as(id, inner, site, code, message);
        let span = self.body.expr(id).span;
        Some(self.some(id, expected, span))
    }

    fn variant_of(
        &mut self,
        adt: Option<DefId>,
        ty: Ty,
        variant: u32,
        fields: Vec<(u32, ExprId)>,
        span: Span,
    ) -> ExprId {
        let Some(adt) = adt else {
            return self.poison(span);
        };
        let kind = ExprKind::Construct {
            adt,
            variant,
            fields,
            base: None,
        };
        self.push(ty, span, kind)
    }

    /// The enum and variant of `None`.
    pub(super) fn none_variant(&self, ty: Ty) -> Option<(DefId, u32)> {
        self.as_option(ty)?;
        Some((self.option_def()?, NONE))
    }

    pub(super) fn some(&mut self, value: ExprId, ty: Ty, span: Span) -> ExprId {
        self.variant_of(self.option_def(), ty, SOME, vec![(0, value)], span)
    }

    pub(super) fn none(&mut self, ty: Ty, span: Span) -> ExprId {
        self.variant_of(self.option_def(), ty, NONE, Vec::new(), span)
    }

    /// A pattern of a variant with one field, and the local it binds.
    fn binding_arm(
        &mut self,
        adt: Option<DefId>,
        ty: Ty,
        variant: u32,
        inner: Ty,
        span: Span,
    ) -> (PatId, LocalId) {
        let local = self.local(intern("value"), inner, false, span);
        let bind = self.pat_id(inner, span, PatKind::Binding { local, sub: None });
        (self.variant_pat(adt, ty, variant, bind, span), local)
    }

    /// A variant of one field, matched by `field`.
    pub(super) fn variant_pat(
        &mut self,
        adt: Option<DefId>,
        ty: Ty,
        variant: u32,
        field: PatId,
        span: Span,
    ) -> PatId {
        let kind = match adt {
            Some(adt) => PatKind::Variant {
                adt,
                variant,
                fields: vec![field],
            },
            None => PatKind::Error,
        };
        self.pat_id(ty, span, kind)
    }

    fn read(&mut self, local: LocalId, span: Span) -> ExprId {
        let ty = self.body.local(local).ty;
        self.push(ty, span, ExprKind::Local(local))
    }

    fn matched(
        &mut self,
        scrutinee: ExprId,
        arms: [(PatId, ExprId); 2],
        ty: Ty,
        span: Span,
    ) -> ExprId {
        let kind = ExprKind::Match {
            scrutinee,
            in_place: false,
            arms: arms
                .into_iter()
                .map(|(pat, body)| Arm {
                    pat,
                    guard: None,
                    body,
                })
                .collect(),
        };
        self.push(ty, span, kind)
    }

    fn wild(&mut self, ty: Ty, span: Span) -> PatId {
        self.pat_id(ty, span, PatKind::Wild)
    }

    /// The optional type of `id` and the type inside, or a report under `code`.
    fn optional_operand(&mut self, id: ExprId, code: Code, operator: &str) -> Option<(Ty, Ty)> {
        let ty = self.ty_of(id);
        if let Some(inner) = self.as_option(ty) {
            return Some((ty, inner));
        }
        let span = self.body.expr(id).span;
        match ty {
            Ty::Error | Ty::Never => {}
            Ty::Var(_) if self.table.kind(ty) == Some(VarKind::Any) => self.report(
                Code::E2009,
                span,
                format!("the type must be known before `{operator}`"),
                "Types are inferred from left to right.",
                "write the type of the value",
            ),
            _ => {
                let name = self.name_of_ty(ty);
                let help = if self.as_result(ty).is_some() {
                    "use `match` or `?`".to_string()
                } else {
                    format!("remove `{operator}`")
                };
                self.report(
                    code,
                    span,
                    format!("`{operator}` needs an optional, found `{name}`"),
                    "`!`, `??` and `?.` work on a `T?`.",
                    help,
                );
            }
        }
        None
    }

    /// `x == null` and `x != null`.
    pub(super) fn is_null(&mut self, value: ExprId, equal: bool, span: Span) -> ExprId {
        let ty = self.ty_of(value);
        let inner = self.as_option(ty).unwrap_or(Ty::Error);
        let none = self.pat_id(
            ty,
            span,
            match self.option_def() {
                Some(adt) => PatKind::Variant {
                    adt,
                    variant: NONE,
                    fields: Vec::new(),
                },
                None => PatKind::Error,
            },
        );
        debug_assert!(inner != Ty::Never);
        let rest = self.wild(ty, span);
        let yes = self.push(Ty::Bool, span, ExprKind::Literal(Literal::Bool(equal)));
        let no = self.push(Ty::Bool, span, ExprKind::Literal(Literal::Bool(!equal)));
        self.matched(value, [(none, yes), (rest, no)], Ty::Bool, span)
    }

    /// `e!`.
    pub(super) fn unwrap(
        &mut self,
        expr: &ast::UnwrapExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let Some(inner) = expr.inner() else {
            return self.poison(span);
        };
        let hint = expected.map(|ty| self.option_of(ty));
        let value = self.expr(&inner, hint);
        self.select();
        let Some((ty, inner)) = self.optional_operand(value, Code::E2027, "!") else {
            return self.poison(span);
        };
        let (some, local) = self.binding_arm(self.option_def(), ty, SOME, inner, span);
        let read = self.read(local, span);
        let rest = self.wild(ty, span);
        let fault = self.push(Ty::Never, span, ExprKind::UnwrappedNull);
        self.matched(value, [(some, read), (rest, fault)], inner, span)
    }

    /// `a ?? b`.
    pub(super) fn coalesce(
        &mut self,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let hint = expected
            .filter(|&ty| self.as_option(ty).is_none())
            .map(|ty| self.option_of(ty));
        let value = self.expr(lhs, hint);
        self.select();
        let Some((ty, inner)) = self.optional_operand(value, Code::E2028, "??") else {
            self.expr(rhs, None);
            return self.poison(span);
        };
        let null = super::ops::is_null(rhs);
        let other = self.expr(rhs, Some(if null { ty } else { inner }));
        let other_ty = self.ty_of(other);
        let keeps = self.as_option(other_ty).is_some()
            && self.option_depth(other_ty) >= self.option_depth(ty);
        let result = if keeps { ty } else { inner };
        let other = self.coerce(other, result, Site::Plain);
        let (some, local) = self.binding_arm(self.option_def(), ty, SOME, inner, span);
        let mut read = self.read(local, span);
        if keeps {
            read = self.some(read, ty, span);
        }
        let rest = self.wild(ty, span);
        self.matched(value, [(some, read), (rest, other)], result, span)
    }

    /// `a ??= b`, where `place` is `a`.
    pub(super) fn coalesce_assign(
        &mut self,
        place: ExprId,
        value: &ast::Expr,
        span: Span,
    ) -> ExprId {
        let Some((ty, inner)) = self.optional_operand(place, Code::E2028, "??=") else {
            self.expr(value, None);
            return self.poison(span);
        };
        let value = self.expr(value, Some(ty));
        let value = self.coerce(value, ty, Site::Plain);
        let kind = ExprKind::Assign {
            op: None,
            place,
            value,
        };
        let assign = self.push(Ty::Null, span, kind);
        let (some, _) = self.binding_arm(self.option_def(), ty, SOME, inner, span);
        let keep = self.push(Ty::Null, span, ExprKind::Literal(Literal::Null));
        let rest = self.wild(ty, span);
        self.matched(place, [(some, keep), (rest, assign)], Ty::Null, span)
    }

    /// A postfix chain that holds a `?.`: what follows one runs only on a
    /// value.
    pub(super) fn chain(
        &mut self,
        expr: &ast::Expr,
        spine: Vec<SyntaxNode>,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let outer_spine = std::mem::replace(&mut self.spine, spine);
        let outer_links = std::mem::take(&mut self.links);
        let hint = expected.and_then(|ty| self.as_option(ty));
        let mut result = self.expr(expr, hint);
        let links = std::mem::replace(&mut self.links, outer_links);
        self.spine = outer_spine;
        let mut ty = self.ty_of(result);
        if links.is_empty() || matches!(ty, Ty::Error) {
            return result;
        }
        if self.as_option(ty).is_none() {
            ty = self.option_of(ty);
            result = self.some(result, ty, span);
        }
        for link in links.into_iter().rev() {
            let scrutinee = self.body.expr(link.value).ty;
            let rest = self.wild(scrutinee, span);
            let none = self.none(ty, span);
            result = self.matched(link.value, [(link.pat, result), (rest, none)], ty, span);
        }
        result
    }

    /// The value a `?.` applies to, or `None` when it was reported.
    pub(super) fn chain_receiver(&mut self, opt: &ast::OptChainExpr, span: Span) -> Option<ExprId> {
        let receiver = opt.receiver()?;
        let value = self.expr(&receiver, None);
        self.select();
        let (ty, inner) = self.optional_operand(value, Code::E2029, "?.")?;
        let (pat, local) = self.binding_arm(self.option_def(), ty, SOME, inner, span);
        self.links.push(Link { value, pat, local });
        Some(self.read(local, span))
    }

    /// `e?`.
    pub(super) fn try_expr(&mut self, expr: &ast::TryExpr, span: Span) -> ExprId {
        let Some(inner) = expr.inner() else {
            return self.poison(span);
        };
        if self.leaves_stage(None, span, "?") {
            return self.poison(span);
        }
        let value = self.expr(&inner, None);
        self.select();
        let ty = self.ty_of(value);
        let ret = self.table.resolve(self.ret);
        if let Some((ok, error)) = self.as_result(ty) {
            let Some((_, returned)) = self.as_result(ret) else {
                self.wrong_return(ret, self.as_option(ret).is_some(), ".ok()?", span);
                return self.poison(span);
            };
            let (good, local) = self.binding_arm(self.result_def(), ty, OK, ok, span);
            let read = self.read(local, span);
            let (bad, local) = self.binding_arm(self.result_def(), ty, ERR, error, span);
            let found = self.read(local, span);
            let converted = self.convert_error(found, error, returned, span);
            let failed = self.variant_of(self.result_def(), ret, ERR, vec![(0, converted)], span);
            let leave = self.push(Ty::Never, span, ExprKind::Return(Some(failed)));
            return self.matched(value, [(good, read), (bad, leave)], ok, span);
        }
        if let Some(some_ty) = self.as_option(ty) {
            if self.as_option(ret).is_none() {
                let mixed = self.as_result(ret).is_some();
                self.wrong_return(ret, mixed, ".ok_or(err)?", span);
                return self.poison(span);
            }
            let (good, local) = self.binding_arm(self.option_def(), ty, SOME, some_ty, span);
            let read = self.read(local, span);
            let none = self.none(ret, span);
            let leave = self.push(Ty::Never, span, ExprKind::Return(Some(none)));
            let rest = self.wild(ty, span);
            return self.matched(value, [(good, read), (rest, leave)], some_ty, span);
        }
        match ty {
            Ty::Error | Ty::Never => {}
            _ => {
                let name = self.name_of_ty(ty);
                self.report(
                    Code::E2023,
                    span,
                    format!("`?` needs a `Result` or an optional, found `{name}`"),
                    "`?` returns early on an `Err` or a `null`.",
                    "remove `?`",
                );
            }
        }
        self.poison(span)
    }

    fn wrong_return(&mut self, ret: Ty, mixed: bool, fix: &str, span: Span) {
        if ret == Ty::Error {
            return;
        }
        let name = self.name_of_ty(ret);
        if mixed {
            self.report(
                Code::E2025,
                span,
                format!("`?` mixes an optional and a `Result` in a function returning `{name}`"),
                "`?` returns the kind of failure it was given.",
                format!("write `{fix}`"),
            );
        } else {
            self.report(
                Code::E2024,
                span,
                format!("`?` in a function returning `{name}`"),
                "`?` returns early, so the function returns a `Result` or an optional.",
                "change the return type",
            );
        }
    }

    /// The error of type `from` as the type `to` of the function's `Err`.
    fn convert_error(&mut self, value: ExprId, from: Ty, to: Ty, span: Span) -> ExprId {
        if self.table.try_unify(to, from) {
            return value;
        }
        let name = intern("from");
        let conversion = self.map.lang.get(&Lang::From).copied();
        let member = conversion.and_then(|t| trait_member(self.map, t, name));
        let (Some(conversion), Some(member)) = (conversion, member.map(|m| m.def)) else {
            return self.poison(span);
        };
        let goal = Predicate::new(conversion, &[to, from]);
        let proved = Solver::new(self.cx, &self.env).prove(&mut self.table, &goal);
        if proved.is_err() {
            let (from_name, to_name) = (self.name_of_ty(from), self.name_of_ty(to));
            if from != Ty::Error && to != Ty::Error {
                self.report(
                    Code::E2026,
                    span,
                    format!("`?` cannot convert `{from_name}` to `{to_name}`"),
                    "The returned error type implements `From` of the error.",
                    format!("write `extend {to_name}: From<{from_name}>`"),
                );
            }
            return self.poison(span);
        }
        let kind = ExprKind::Call {
            callee: Callee::Function(member, TyList::new(&[to, from])),
            receiver: None,
            args: vec![(0, value)],
        };
        self.push(to, span, kind)
    }
}
