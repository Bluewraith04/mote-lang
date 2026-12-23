//! `comptime` expressions, `comptime if` and `comptime for`.
//!
//! A condition or a sequence that depends on a type parameter is checked and
//! run for each instance; the generic body skips what it selects.

use std::sync::Arc;

use mote_base::{Code, Span, Symbol};
use mote_syntax::ast::{self, AstNode};

use super::{Checker, Site};
use crate::body::{Callee, ExprId, ExprKind, LocalId, TypedBody};
use crate::comptime::{ConstValue, Request, evaluate};
use crate::report::error;
use crate::ty::{Ty, TyList};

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

    fn stage(&mut self) {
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
        if let ast::Expr::IfExpr(e) = &inner {
            return self.comptime_if(e, span, expected);
        }
        let outer = self.body.locals.len() as u32;
        self.stage();
        let value = self.expr(&inner, expected);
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
        let outer = self.body.locals.len() as u32;
        self.stage();
        let condition = self.expr(&written, Some(Ty::Bool));
        let condition = self.coerce_as(
            condition,
            Ty::Bool,
            Site::Plain,
            Code::E6042,
            "not a `comptime` condition",
        );
        self.stages.pop();
        let at = self.body.expr(condition).span;
        let Some(value) = self.evaluate_now(condition, outer, at) else {
            return self.poison(span);
        };
        let ConstValue::Bool(holds) = value else {
            return self.poison(span);
        };
        if holds {
            return match expr.then_branch() {
                Some(then) => self.block(&then, expected),
                None => self.poison(span),
            };
        }
        if let Some(chain) = expr.else_if() {
            let span = self.span(chain.syntax());
            return self.comptime_if(&chain, span, expected);
        }
        match expr.else_block() {
            Some(block) => self.block(&block, expected),
            None => self.push(
                Ty::Null,
                span,
                ExprKind::Block {
                    stmts: Vec::new(),
                    tail: None,
                },
            ),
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
        let body: TypedBody = crate::typecheck::instantiate(self.cx, self.map, &body, &[]);
        let base = crate::sig::declaration_site(self.cx, self.map, self.def)
            .map_or(at, |(file, offset)| Span::new(file, offset, offset));
        let request = Request {
            def: self.def,
            args: TyList::EMPTY,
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
