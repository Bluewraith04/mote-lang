//! Writes through `Index`: `a[i] = v` calls `IndexMut.set`, and a write
//! inside `a[i]` reads the value, changes it and writes it back.

use mote_base::{Code, Span, intern};
use mote_syntax::ast;

use super::Checker;
use super::ops::{Operand, Place};
use crate::body::{Callee, ExprId, ExprKind, PatKind, Stmt};
use crate::lang::Lang;
use crate::traits::trait_member;
use crate::ty::Ty;

/// The statements that read what a place holds, and those that write it back.
#[derive(Default)]
pub(super) struct Lifted {
    pub before: Vec<Stmt>,
    /// The innermost write first.
    after: Vec<(ExprId, ExprId, ExprId)>,
}

impl Checker<'_, '_> {
    /// The receiver and index of a call of `Index.index`.
    pub(super) fn indexed(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        let &trait_ = self.map.lang.get(&Lang::Index)?;
        let member = trait_member(self.map, trait_, intern("index"))?.def;
        match &self.body.expr(id).kind {
            ExprKind::Call {
                callee: Callee::Function(function, _),
                receiver: Some(receiver),
                args,
            } if *function == member => Some((*receiver, args.first()?.1)),
            _ => None,
        }
    }

    /// Whether writing to the place goes through `Index`.
    pub(super) fn writes_through_index(&self, id: ExprId) -> bool {
        if self.indexed(id).is_some() {
            return true;
        }
        match self.body.expr(id).kind {
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                self.writes_through_index(base)
            }
            _ => false,
        }
    }

    /// Whether what the write changes in the end may change.
    pub(super) fn place_through_index(&mut self, id: ExprId) -> Place {
        if let Some((receiver, _)) = self.indexed(id) {
            return self.place_through_index(receiver);
        }
        match self.body.expr(id).kind {
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                self.place_through_index(base)
            }
            _ => self.place(id),
        }
    }

    /// The value of `id` in a variable of its own, unless it is one already.
    fn hoist(&mut self, id: ExprId, lifted: &mut Lifted) -> ExprId {
        if matches!(
            self.body.expr(id).kind,
            ExprKind::Local(_) | ExprKind::Literal(_)
        ) {
            return id;
        }
        let (ty, span) = (self.body.expr(id).ty, self.body.expr(id).span);
        let local = self.local(intern("value"), ty, true, span);
        let pat = self.pat_id(ty, span, PatKind::Binding { local, sub: None });
        lifted.before.push(Stmt::Let {
            pat,
            init: Some(id),
            otherwise: None,
        });
        self.push(ty, span, ExprKind::Local(local))
    }

    /// The place with each value read through `Index` held in a variable.
    pub(super) fn lift(&mut self, id: ExprId, lifted: &mut Lifted) -> ExprId {
        if let Some((receiver, at)) = self.indexed(id) {
            let receiver = self.lift(receiver, lifted);
            let at = self.hoist(at, lifted);
            if let ExprKind::Call {
                receiver: of, args, ..
            } = &mut self.body.exprs[id as usize].kind
            {
                *of = Some(receiver);
                args[0].1 = at;
            }
            let value = self.hoist(id, lifted);
            lifted.after.insert(0, (receiver, at, value));
            return value;
        }
        match self.body.expr(id).kind {
            ExprKind::Field { base, .. } => {
                let held = self.lift(base, lifted);
                if let ExprKind::Field { base, .. } = &mut self.body.exprs[id as usize].kind {
                    *base = held;
                }
            }
            ExprKind::Index { base, index, .. } => {
                let held = self.lift(base, lifted);
                let at = self.hoist(index, lifted);
                if let ExprKind::Index { base, index, .. } = &mut self.body.exprs[id as usize].kind
                {
                    (*base, *index) = (held, at);
                }
            }
            _ => {}
        }
        id
    }

    /// `receiver[at] = value`.
    pub(super) fn set_index(
        &mut self,
        receiver: ExprId,
        at: ExprId,
        value: Operand<'_>,
        span: Span,
    ) -> ExprId {
        if let Some(call) = self.set_call(receiver, at, value, span) {
            return call;
        }
        let ty = self.ty_of(receiver);
        let name = self.name_of_ty(ty);
        self.report(
            Code::E2042,
            span,
            format!("`{name}` cannot be written by index"),
            "`a[i] = v` calls `IndexMut.set`.",
            format!("implement `IndexMut` for `{name}`"),
        );
        self.poison(span)
    }

    /// `receiver[at] = value`, where `receiver` may itself be read by index.
    pub(super) fn assign_index(
        &mut self,
        receiver: ExprId,
        at: ExprId,
        value: &ast::Expr,
        span: Span,
    ) -> ExprId {
        let mut lifted = Lifted::default();
        let receiver = self.lift(receiver, &mut lifted);
        let at = self.hoist(at, &mut lifted);
        let write = self.set_index(receiver, at, Operand::Written(value), span);
        self.written_back(lifted, write, span)
    }

    /// The block that reads, writes and then stores what was read.
    pub(super) fn written_back(&mut self, lifted: Lifted, write: ExprId, span: Span) -> ExprId {
        let mut stmts = lifted.before;
        stmts.push(Stmt::Expr(write));
        for (receiver, at, value) in lifted.after {
            let store = self.set_index(receiver, at, Operand::Checked(value), span);
            stmts.push(Stmt::Expr(store));
        }
        self.push(Ty::Null, span, ExprKind::Block { stmts, tail: None })
    }
}
