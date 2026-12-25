//! `comptime` expressions, `comptime if` and `comptime for`.
//!
//! A condition or a sequence that depends on a type parameter is checked and
//! run for each instance; the generic body skips what it selects.

use std::sync::Arc;

use mote_base::{Code, Span, Symbol, intern};
use mote_syntax::SyntaxKind;
use mote_syntax::ast::{self, AstNode, HasLoopBody, HasWhere};

use super::{Checker, Entry, Join, LoopInfo, LoopKind, Site};
use crate::body::{Callee, ExprId, ExprKind, Intrinsic, LocalId, PatId, PatKind, TypedBody};
use crate::collect::name_ref;
use crate::comptime::{ConstValue, Request, evaluate};
use crate::config::build_config;
use crate::report::{error, first_token};
use crate::ty::{IntTy, Ty, TyList};

/// One `comptime` construct being checked.
pub(super) struct Stage {
    /// The names declared before it.
    pub scope: usize,
    /// The loops around it.
    pub loops: usize,
}

impl Checker<'_, '_> {
    /// Reports a runtime local named by compile time code.
    pub(super) fn used_at_compile_time(
        &mut self,
        position: usize,
        local: LocalId,
        name: Symbol,
        at: Span,
    ) {
        let outside = self
            .stages
            .last()
            .is_some_and(|stage| position < stage.scope);
        if !outside {
            return;
        }
        let declared = self.body.local(local).span;
        let diag = error(
            Code::E6040,
            at,
            format!("`{name}` is a runtime value; compile time code uses constants"),
            "Compile time code reads constants and the locals it declares.",
            "make it a constant, or evaluate at run time",
        )
        .secondary(declared, "declared here");
        self.diags.push(diag);
    }

    /// Whether a jump to the loop at `target` would leave a `comptime` block.
    pub(super) fn leaves_stage(&mut self, target: Option<usize>, at: Span, what: &str) -> bool {
        let Some(stage) = self.stages.last() else {
            return false;
        };
        if target.is_some_and(|target| target >= stage.loops) {
            return false;
        }
        self.report(
            Code::E6041,
            at,
            format!("`{what}` leaves a `comptime` block"),
            "A `comptime` block is evaluated on its own, before the code around it runs.",
            "move the jump outside the block",
        );
        true
    }

    pub(super) fn stage(&mut self) {
        self.stages.push(Stage {
            scope: self.scope.len(),
            loops: self.loops.len(),
        });
    }

    pub(super) fn comptime_expr(
        &mut self,
        expr: &ast::ComptimeExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let Some(inner) = expr.expr() else {
            return self.poison(span);
        };
        if let ast::Expr::ForExpr(e) = &inner {
            return self.comptime_for(e, span);
        }
        if let ast::Expr::IfExpr(e) = &inner {
            return self.comptime_if(e, span, expected);
        }
        let outer = self.body.locals.len() as u32;
        let first = self.body.exprs.len() as ExprId;
        self.stage();
        let value = self.expr(&inner, expected);
        self.body
            .staged
            .push((first, self.body.exprs.len() as ExprId));
        self.stages.pop();
        let ty = self.ty_of(value);
        self.push(ty, span, ExprKind::Comptime { value, outer })
    }

    /// Checks only the branch that the condition selects.
    fn comptime_if(&mut self, expr: &ast::IfExpr, span: Span, expected: Option<Ty>) -> ExprId {
        let chained = expr.cond_chain().is_some();
        let Some(written) = expr.condition().filter(|_| !chained) else {
            let at = expr.condition().map_or(span, |c| self.span(c.syntax()));
            self.report(
                Code::E6042,
                at,
                "a `comptime if` takes one `Bool` condition",
                "The condition is evaluated while the program is compiled.",
                "write one expression of type `Bool`",
            );
            return self.poison(span);
        };
        // Both branches run, each in its mode.
        if is_mode_test(&written) {
            return self.if_expr(expr, span, expected);
        }
        let outer = self.body.locals.len() as u32;
        self.stage();
        let first = self.body.exprs.len() as ExprId;
        self.conditions += 1;
        let condition = self.expr(&written, Some(Ty::Bool));
        let condition = self.coerce_as(
            condition,
            Ty::Bool,
            Site::Plain,
            Code::E6042,
            "not a `comptime` condition",
        );
        self.conditions -= 1;
        self.stages.pop();
        self.body
            .staged
            .push((first, self.body.exprs.len() as ExprId));
        if self.left_to_instances(first as usize) {
            return self.poison(span);
        }
        let dependent = self.depends(first as usize);
        let at = self.body.expr(condition).span;
        if self.reads_mode(first as usize) {
            self.unsupported(at, "`@in_comptime()` combined with another condition");
            return self.poison(span);
        }
        let Some(value) = self.evaluate_now(condition, outer, at) else {
            return self.poison(span);
        };
        let ConstValue::Bool(holds) = value else {
            return self.poison(span);
        };
        let branch = |this: &mut Self, expected: Option<Ty>| {
            if holds {
                return match expr.then_branch() {
                    Some(then) => this.block(&then, expected),
                    None => this.poison(span),
                };
            }
            if let Some(chain) = expr.else_if() {
                let span = this.span(chain.syntax());
                return this.comptime_if(&chain, span, expected);
            }
            match expr.else_block() {
                Some(block) => this.block(&block, expected),
                None => this.push(
                    Ty::Null,
                    span,
                    ExprKind::Block {
                        stmts: Vec::new(),
                        tail: None,
                    },
                ),
            }
        };
        if dependent {
            self.selected(span, expected, branch)
        } else {
            branch(self, expected)
        }
    }

    /// The value of an expression of this body, computed now. Errors are kept
    /// for the body.
    pub(super) fn evaluate_now(
        &mut self,
        root: ExprId,
        outer: u32,
        at: Span,
    ) -> Option<ConstValue> {
        self.select();
        if self
            .diags
            .iter()
            .any(|d| d.code().info().severity == mote_base::Severity::Error)
        {
            return None;
        }
        let mut body = self.body.clone();
        body.root = root;
        body.params.clear();
        for (at, local) in body.locals.iter_mut().enumerate() {
            local.ty = if (at as u32) < outer {
                Ty::Null
            } else {
                self.table.default_of(local.ty)
            };
        }
        for expr in &mut body.exprs {
            expr.ty = self.table.default_of(expr.ty);
            if let ExprKind::Call {
                callee: Callee::Function(_, args),
                ..
            } = &mut expr.kind
            {
                let types: Vec<Ty> = args
                    .as_slice()
                    .iter()
                    .map(|&t| self.table.default_of(t))
                    .collect();
                *args = TyList::new(&types);
            }
        }
        for pat in &mut body.pats {
            pat.ty = self.table.default_of(pat.ty);
        }
        let args = self.instance.unwrap_or(TyList::EMPTY);
        let body: TypedBody =
            crate::typecheck::instantiate(self.cx, self.map, &body, args.as_slice());
        let base = crate::sig::declaration_site(self.cx, self.map, self.def)
            .map_or(at, |(file, offset)| Span::new(file, offset, offset));
        let request = Request {
            def: self.def,
            args,
            body: Arc::new(body),
            base,
        };
        match evaluate(self.cx, &request) {
            Ok(value) => Some(value),
            Err(diags) => {
                self.placed.extend(diags);
                None
            }
        }
    }
}

impl Checker<'_, '_> {
    /// Checks something that runs under a run time condition.
    pub(super) fn branching<R>(&mut self, check: impl FnOnce(&mut Self) -> R) -> R {
        self.branches += 1;
        let done = check(self);
        self.branches -= 1;
        done
    }

    /// The value and type of the `comptime for` binding a bare name stands
    /// for.
    pub(super) fn constant_named(&mut self, expr: &ast::Expr) -> Option<(ConstValue, Ty)> {
        let ast::Expr::PathExpr(path) = expr else {
            return None;
        };
        if first_token(path.syntax()).is_some_and(|t| t.kind() == SyntaxKind::DOT) {
            return None;
        }
        let name = path.segment()?.name()?;
        let (name, _) = name_ref(self.file, &name)?;
        match self.scope.iter().rfind(|(n, _)| *n == name)?.1 {
            Entry::Constant(at) => Some(self.constants[at].clone()),
            _ => None,
        }
    }

    /// A `break` or `continue` that acts on the loop at `target`.
    pub(super) fn jump(&mut self, target: usize, leaves: bool, at: Span) {
        let LoopKind::Unroll { branches } = self.loops[target].kind else {
            return;
        };
        if self.branches > branches {
            let word = if leaves { "break" } else { "continue" };
            self.report(
                Code::E6043,
                at,
                format!("`{word}` of a `comptime for` under a run time condition"),
                "The copies of the body are decided while the program is compiled.",
                "use `comptime if`, or a loop that runs at run time",
            );
            return;
        }
        self.jumped.push((self.loops[target].id, leaves));
    }

    /// Checks one copy of the body for each element of a sequence.
    fn comptime_for(&mut self, expr: &ast::ForExpr, span: Span) -> ExprId {
        let first = self.body.exprs.len() as ExprId;
        self.conditions += 1;
        let walked = self.sequence(expr, span);
        self.conditions -= 1;
        self.body
            .staged
            .push((first, self.body.exprs.len() as ExprId));
        let Some((elements, item)) = walked else {
            return self.poison(span);
        };
        let dependent = self.depends(first as usize);
        let copies = move |this: &mut Self, _: Option<Ty>| {
            let item = this.replaced(item);
            let scope = this.scope.len();
            let Some(pattern) = expr.pat() else {
                return this.poison(span);
            };
            let (pat, bindings) = this.pattern(&pattern, item, false);
            let id = this.next_loop;
            this.next_loop += 1;
            let label = expr
                .label()
                .and_then(|l| l.name())
                .and_then(|n| n.ident())
                .map(|t| intern(t.text()));
            let mut copies = Vec::new();
            for element in elements {
                this.unrolled += 1;
                if this.unrolled > this.cx.limits().comptime_unroll {
                    let limit = this.cx.limits().comptime_unroll;
                    this.report(
                        Code::E6005,
                        span,
                        format!("`comptime for` makes more than {limit} copies of its body"),
                        "Unrolling is bounded in one function.",
                        "use a loop that runs at run time",
                    );
                    break;
                }
                this.cx.check_cancelled();
                this.scope.truncate(scope);
                let mut values = Vec::new();
                if !this.destructure(pat, &element, &mut values) {
                    let at = this.span(pattern.syntax());
                    this.unsupported(at, "this pattern in a `comptime for`");
                    break;
                }
                for &(name, local) in &bindings {
                    let Some((_, value)) = values.iter().find(|(l, _)| *l == local) else {
                        continue;
                    };
                    let ty = this.body.local(local).ty;
                    this.constants.push((value.clone(), ty));
                    this.scope
                        .push((name, Entry::Constant(this.constants.len() - 1)));
                }
                this.loops.push(LoopInfo {
                    id,
                    label,
                    kind: LoopKind::Unroll {
                        branches: this.branches,
                    },
                    join: Join::new(None),
                });
                let reported = this.diags.len();
                if let Some(block) = expr.loop_body() {
                    let body = this.block(&block, None);
                    let ty = this.ty_of(body);
                    if ty != Ty::Never && !this.table.unify(Ty::Null, ty) {
                        this.coerce(body, Ty::Null, Site::Plain);
                    }
                    copies.push(body);
                }
                this.loops.pop();
                let stops = this.jumped.iter().find(|(l, _)| *l == id).map(|&(_, b)| b);
                this.jumped.retain(|(l, _)| *l != id);
                // The other copies would report the same errors.
                if stops == Some(true) || this.diags.len() > reported {
                    break;
                }
            }
            this.scope.truncate(scope);
            this.push(Ty::Null, span, ExprKind::Unroll { id, copies })
        };
        if dependent {
            self.selected(span, None, copies)
        } else {
            copies(self, None)
        }
    }

    /// The values a `comptime for` walks and their type.
    fn sequence(&mut self, expr: &ast::ForExpr, span: Span) -> Option<(Vec<ConstValue>, Ty)> {
        let mut source = expr.iterable()?;
        while let ast::Expr::ParenExpr(paren) = &source {
            source = paren.inner()?;
        }
        let outer = self.body.locals.len() as u32;
        let from = self.body.exprs.len();
        if let ast::Expr::RangeExpr(written) = &source {
            let (Some(start), Some(end)) = (written.start(), written.end()) else {
                let at = self.span(written.syntax());
                self.unsupported(at, "`for` over an open range");
                return None;
            };
            self.stage();
            let start = self.expr(&start, None);
            let item = self.ty_of(start);
            let end = self.expr(&end, Some(item));
            let end = self.coerce(end, item, Site::Plain);
            self.stages.pop();
            let item = self.table.default_of(item);
            let Ty::Int(int) = item else {
                if item != Ty::Error {
                    let at = self.body.expr(start).span;
                    self.unsupported(at, "ranges of types other than integers");
                }
                return None;
            };
            if self.left_to_instances(from) {
                return None;
            }
            let at = self.body.expr(start).span;
            let ConstValue::Int(first) = self.evaluate_now(start, outer, at)? else {
                return None;
            };
            let at = self.body.expr(end).span;
            let ConstValue::Int(last) = self.evaluate_now(end, outer, at)? else {
                return None;
            };
            let inclusive = written
                .syntax()
                .children_with_tokens()
                .any(|e| e.kind() == SyntaxKind::DOT2_EQ);
            return Some((self.integers(int, first, last, inclusive), item));
        }
        self.stage();
        let mut value = self.expr(&source, None);
        self.stages.pop();
        let ty = self.table.default_of(self.ty_of(value));
        if ty == Ty::Error {
            return None;
        }
        let item = match ty {
            Ty::Adt(def, args)
                if self.map.array_def() == Some(def)
                    || self.map.std_item("list", "List") == Some(def)
                    || self.map.std_item("list", "Slice") == Some(def) =>
            {
                args.as_slice()[0]
            }
            // Anything else `for` walks is collected into a list first.
            _ => {
                let walk = self.walk(value)?;
                let item = self.item_of(&walk);
                let item = self.table.default_of(item);
                let (Some(collect), Some(list)) = (
                    self.map.std_item("list", "collect"),
                    self.map.std_item("list", "List"),
                ) else {
                    mote_base::ice!("`std.list` is missing");
                };
                let call = ExprKind::Call {
                    callee: Callee::Function(collect, TyList::new(&[ty])),
                    receiver: None,
                    args: vec![(0, value)],
                };
                let of = Ty::Adt(list, TyList::new(&[item]));
                value = self.push(of, span, call);
                item
            }
        };
        if self.left_to_instances(from) {
            return None;
        }
        let (ConstValue::Struct(elements) | ConstValue::List(elements)) =
            self.evaluate_now(value, outer, span)?
        else {
            return None;
        };
        Some((elements, item))
    }

    /// The integers of a range, one more than the unroll limit at most.
    fn integers(&self, int: IntTy, first: u128, last: u128, inclusive: bool) -> Vec<ConstValue> {
        let pointer = u32::from(build_config(self.cx).target.spec().pointer_width);
        let width = match int {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 => 64,
            IntTy::I128 | IntTy::U128 => 128,
            IntTy::ISize | IntTy::USize => pointer,
        };
        let mask: u128 = if width >= 128 {
            u128::MAX
        } else {
            (1 << width) - 1
        };
        // Signed values are ordered by flipping the sign bit.
        let flip = if int.signed() { 1 << (width - 1) } else { 0 };
        let (from, to) = (first ^ flip, last ^ flip);
        let count = match to.checked_sub(from) {
            Some(count) => count.saturating_add(u128::from(inclusive)),
            None => 0,
        };
        let most = u128::from(self.cx.limits().comptime_unroll) + 1;
        (0..count.min(most))
            .map(|i| ConstValue::Int(first.wrapping_add(i) & mask))
            .collect()
    }

    /// Splits a value by a pattern that matches every value.
    fn destructure(
        &self,
        pat: PatId,
        value: &ConstValue,
        found: &mut Vec<(LocalId, ConstValue)>,
    ) -> bool {
        match &self.body.pats[pat as usize].kind {
            PatKind::Wild | PatKind::Error => true,
            PatKind::Binding { local, sub } => {
                found.push((*local, value.clone()));
                sub.is_none_or(|sub| self.destructure(sub, value, found))
            }
            PatKind::Variant { fields, .. } => match value {
                ConstValue::Struct(values) => fields
                    .iter()
                    .zip(values)
                    .all(|(&pat, value)| self.destructure(pat, value, found)),
                _ => false,
            },
            PatKind::Array { prefix, suffix, .. } => match value {
                ConstValue::Struct(values) if values.len() >= prefix.len() + suffix.len() => {
                    let from_end = &values[values.len() - suffix.len()..];
                    let front = prefix.iter().zip(values);
                    front
                        .chain(suffix.iter().zip(from_end))
                        .all(|(&pat, value)| self.destructure(pat, value, found))
                }
                _ => false,
            },
            _ => false,
        }
    }
}

impl Checker<'_, '_> {
    /// Whether the copy of a `comptime for` body being checked has been left.
    pub(super) fn copy_left(&self) -> bool {
        self.loops.last().is_some_and(|innermost| {
            matches!(innermost.kind, LoopKind::Unroll { .. })
                && self.jumped.iter().any(|&(id, _)| id == innermost.id)
        })
    }
}

impl Checker<'_, '_> {
    /// Whether an expression from `first` on depends on a type parameter.
    pub(super) fn depends(&self, first: usize) -> bool {
        self.body.exprs[first..].iter().any(|expr| {
            let named = match &expr.kind {
                ExprKind::Call {
                    callee: Callee::Function(_, args),
                    ..
                } => *args,
                ExprKind::Intrinsic { types, .. } => *types,
                _ => TyList::EMPTY,
            };
            has_param(self.table.default_of(expr.ty))
                || named
                    .as_slice()
                    .iter()
                    .any(|&t| has_param(self.table.default_of(t)))
        })
    }

    fn reads_mode(&self, first: usize) -> bool {
        self.body.exprs[first..].iter().any(|expr| {
            matches!(
                expr.kind,
                ExprKind::Intrinsic {
                    which: Intrinsic::InComptime,
                    ..
                }
            )
        })
    }

    /// Whether what depends on a parameter is left to the instances.
    pub(super) fn left_to_instances(&mut self, first: usize) -> bool {
        let left = self.instance.is_none() && self.depends(first);
        self.body.dependent |= left;
        left
    }

    /// A type as the code being checked names it.
    pub(super) fn replaced(&self, ty: Ty) -> Ty {
        match self.instance {
            Some(args) if self.replacing => ty.substitute(args.as_slice()),
            _ => ty,
        }
    }

    /// Checks what an instance selects with the parameters replaced by the
    /// instance's arguments.
    fn selected(
        &mut self,
        span: Span,
        expected: Option<Ty>,
        check: impl FnOnce(&mut Self, Option<Ty>) -> ExprId,
    ) -> ExprId {
        let Some(args) = self.instance.filter(|_| !self.replacing) else {
            return check(self, expected);
        };
        let outer: Vec<Ty> = self.body.locals.iter().map(|l| l.ty).collect();
        for local in &mut self.body.locals {
            local.ty = self.table.zonk(local.ty).substitute(args.as_slice());
        }
        let ret = self.ret;
        self.ret = ret.substitute(args.as_slice());
        self.replacing = true;
        let found = check(
            self,
            expected.map(|t| self.table.zonk(t).substitute(args.as_slice())),
        );
        self.replacing = false;
        self.ret = ret;
        for (local, ty) in self.body.locals.iter_mut().zip(outer) {
            local.ty = ty;
        }
        match expected {
            // The code around it names the parameters.
            Some(expected) if self.ty_of(found) != Ty::Never => self.push(
                expected,
                span,
                ExprKind::Block {
                    stmts: Vec::new(),
                    tail: Some(found),
                },
            ),
            _ => found,
        }
    }
}

pub(super) fn has_param(ty: Ty) -> bool {
    matches!(ty, Ty::Param(_) | Ty::Proj(..))
        || ty
            .arguments()
            .is_some_and(|list| list.as_slice().iter().any(|&t| has_param(t)))
}

/// Whether the expression is `@in_comptime()` or its negation.
fn is_mode_test(expr: &ast::Expr) -> bool {
    let written = expr.syntax().text();
    let text: String = written.chars().filter(|c| !c.is_whitespace()).collect();
    matches!(text.as_str(), "@in_comptime()" | "!@in_comptime()")
}

impl Checker<'_, '_> {
    /// The value of the const parameter a bare name stands for.
    pub(super) fn const_parameter(&mut self, expr: &ast::Expr, span: Span) -> Option<ExprId> {
        let ast::Expr::PathExpr(path) = expr else {
            return None;
        };
        let name = path.segment()?.name()?;
        let (name, _) = name_ref(self.file, &name)?;
        if self.scope.iter().any(|(n, _)| *n == name) {
            return None;
        }
        let params = &self.generics.params;
        let at = params.iter().position(|p| p.name == name)?;
        let ty = params[at].constant?;
        let types = TyList::new(&[self.replaced(Ty::Param(at as u32))]);
        let which = Intrinsic::ConstParameter;
        Some(self.push(ty, span, ExprKind::Intrinsic { which, types }))
    }
}

impl Checker<'_, '_> {
    /// Checks the `where { .. }` conditions of a function, which hold for
    /// each instance.
    pub(super) fn const_constraints(&mut self, function: &ast::FnItem) {
        let Some(clause) = function.where_clause() else {
            return;
        };
        for constraint in clause.predicates().filter_map(|p| p.value()) {
            let Some(block) = constraint.block() else {
                continue;
            };
            let span = self.span(constraint.syntax());
            let outer = self.body.locals.len() as u32;
            let first = self.body.exprs.len() as ExprId;
            self.stage();
            self.conditions += 1;
            let value = self.block(&block, Some(Ty::Bool));
            let value = self.coerce(value, Ty::Bool, Site::Plain);
            self.conditions -= 1;
            self.stages.pop();
            self.body
                .staged
                .push((first, self.body.exprs.len() as ExprId));
            if self.instance.is_none() && !self.generics.params.is_empty() {
                self.body.dependent = true;
                continue;
            }
            if let Some(ConstValue::Bool(false)) = self.evaluate_now(value, outer, span) {
                self.report(
                    Code::E3012,
                    span,
                    "this condition on the const parameters is false",
                    "A `where` condition holds for every instance.",
                    "use arguments for which it holds",
                );
            }
        }
    }
}
