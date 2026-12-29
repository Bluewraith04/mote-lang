//! Closures stay in the frame that creates them.
//!
//! A closure that captures holds the addresses of locals. It is called, bound
//! to a local, or passed to a `read` or `var` parameter whose type is a type
//! parameter with a callable bound. Such a parameter is held to the same.

use mote_base::{Code, Diag};
use mote_db::Cx;

use crate::body::{Callee, Condition, ExprId, ExprKind, LocalId, PatKind, Stmt, TypedBody};
use crate::callable;
use crate::defs::DefMap;
use crate::lang::Lang;
use crate::report::error;
use crate::sig::{Convention, FnSig, item_signature};
use crate::traits::{Predicate, elaborate, predicates_of};
use crate::ty::{DefId, Ty};

/// The type parameters of `def` that a `read` or `var` parameter lends a
/// callable to.
fn lent_parameters(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Vec<u32> {
    if map.def(def).is_none() {
        return Vec::new();
    }
    let item = item_signature(cx, def);
    let Some(signature) = item.as_fn() else {
        return Vec::new();
    };
    lent_by(map, signature, &elaborate(cx, &predicates_of(cx, def).list))
}

/// [`lent_parameters`] of a signature with its bounds.
pub(crate) fn lent_by(map: &DefMap, signature: &FnSig, bounds: &[Predicate]) -> Vec<u32> {
    signature
        .receiver
        .into_iter()
        .chain(signature.params.iter().map(|p| (p.convention, p.ty)))
        .filter_map(|(convention, ty)| match ty {
            Ty::Param(at) if convention != Convention::Move && is_callable(map, bounds, ty) => {
                Some(at)
            }
            _ => None,
        })
        .collect()
}

/// Whether a bound says that values of `ty` are called.
fn is_callable(map: &DefMap, bounds: &[Predicate], ty: Ty) -> bool {
    bounds
        .iter()
        .any(|p| p.self_ty() == ty && is_call_trait(map, p.trait_))
}

fn is_call_trait(map: &DefMap, trait_: DefId) -> bool {
    matches!(
        map.lang_of(trait_),
        Some(Lang::Call | Lang::CallMut | Lang::CallOnce)
    )
}

struct Escape<'a, 'db> {
    cx: &'a Cx<'db>,
    map: &'a DefMap,
    body: &'a TypedBody,
    /// The type parameters whose values are lent to this body.
    lent: Vec<u32>,
    /// What the closure being walked captures.
    captures: &'a [LocalId],
    diags: &'a mut Vec<Diag>,
}

impl<'a> Escape<'a, '_> {
    fn confined(&self, ty: Ty) -> bool {
        match ty {
            Ty::Param(at) => self.lent.contains(&at),
            _ => callable::captures(ty),
        }
    }

    /// Walks an expression; `stays` says that its value goes no further than
    /// this frame.
    fn expr(&mut self, id: ExprId, stays: bool) {
        mote_base::stack_guard(|| self.expr_inner(id, stays));
    }

    fn expr_inner(&mut self, id: ExprId, stays: bool) {
        let body = self.body;
        let expr = body.expr(id);
        // What holds other expressions hands the question on to them.
        let passes_on = matches!(
            expr.kind,
            ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. }
        );
        if !stays && !passes_on && self.confined(expr.ty) {
            self.diags.push(error(
                Code::E8775,
                expr.span,
                "this compiler does not support escaping closures",
                "A closure that captures is called, bound to a local or lent to a \
                 parameter of a callable type parameter.",
                "keep the closure in this function, or capture nothing",
            ));
            return;
        }
        match &expr.kind {
            ExprKind::Error
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Const(_)
            | ExprKind::Intrinsic { .. }
            | ExprKind::UnwrappedNull
            | ExprKind::Continue { .. } => {}
            ExprKind::With { bindings, body } => {
                for binding in bindings {
                    self.expr(binding.init, false);
                    self.expr(binding.close, true);
                }
                self.expr(*body, stays);
            }
            ExprKind::Closure { index } => {
                let closure = &body.closures[*index as usize];
                let around = std::mem::replace(&mut self.captures, &closure.captures);
                self.expr(closure.root, false);
                self.captures = around;
            }
            ExprKind::CallValue { callee, args, .. } => {
                self.expr(*callee, true);
                for &arg in args {
                    self.expr(arg, false);
                }
            }
            ExprKind::FnValue(value) => self.expr(*value, false),
            ExprKind::Call {
                callee,
                receiver,
                args,
            } => self.call(*callee, *receiver, args),
            ExprKind::Block { stmts, tail } => {
                for stmt in stmts {
                    self.statement(stmt);
                }
                if let Some(tail) = *tail {
                    self.expr(tail, stays);
                }
            }
            ExprKind::If {
                conditions,
                then,
                otherwise,
            } => {
                self.conditions(conditions);
                self.expr(*then, stays);
                if let Some(otherwise) = *otherwise {
                    self.expr(otherwise, stays);
                }
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(*scrutinee, false);
                for arm in arms {
                    if let Some(guard) = arm.guard {
                        self.expr(guard, false);
                    }
                    self.expr(arm.body, stays);
                }
            }
            ExprKind::Assign { place, value, .. } => {
                self.expr(*place, true);
                // What a closure captures outlives the closure's own locals.
                let outlives = matches!(
                    body.expr(*place).kind,
                    ExprKind::Local(local) if self.captures.contains(&local)
                );
                let local = matches!(body.expr(*place).kind, ExprKind::Local(_));
                self.expr(*value, local && !outlives);
            }
            ExprKind::Construct { fields, base, .. } => {
                for &(_, value) in fields {
                    self.expr(value, false);
                }
                if let Some(base) = *base {
                    self.expr(base, false);
                }
            }
            ExprKind::Field { base, .. } => self.expr(*base, false),
            ExprKind::Index { base, index, .. } => {
                self.expr(*base, false);
                self.expr(*index, false);
            }
            ExprKind::Array { elements } => {
                for &element in elements {
                    self.expr(element, false);
                }
            }
            ExprKind::Repeat { value } => self.expr(*value, false),
            ExprKind::Len(base) => self.expr(*base, false),
            ExprKind::Comptime { value, .. } => self.expr(*value, false),
            ExprKind::Unroll { copies, .. } => {
                for &copy in copies {
                    self.expr(copy, true);
                }
            }
            ExprKind::Unary { operand, .. } => self.expr(*operand, false),
            ExprKind::Binary { lhs, rhs, .. } | ExprKind::Wrapping { lhs, rhs, .. } => {
                self.expr(*lhs, false);
                self.expr(*rhs, false);
            }
            ExprKind::Cast(operand) | ExprKind::Deref(operand) => self.expr(*operand, false),
            ExprKind::Slice {
                base, start, end, ..
            } => {
                for part in [Some(*base), *start, *end].into_iter().flatten() {
                    self.expr(part, false);
                }
            }
            ExprKind::Loop { body, .. } => self.expr(*body, true),
            ExprKind::While {
                conditions, body, ..
            } => {
                self.conditions(conditions);
                self.expr(*body, true);
            }
            ExprKind::ForEach {
                init, next, body, ..
            } => {
                self.expr(*init, false);
                self.expr(*next, false);
                self.expr(*body, true);
            }
            ExprKind::For {
                start, end, body, ..
            } => {
                self.expr(*start, false);
                self.expr(*end, false);
                self.expr(*body, true);
            }
            ExprKind::Break { value, .. } | ExprKind::Return(value) => {
                if let Some(value) = *value {
                    self.expr(value, false);
                }
            }
        }
    }

    fn call(&mut self, callee: Callee, receiver: Option<ExprId>, args: &[(u32, ExprId)]) {
        let Callee::Function(def, _) = callee else {
            for &(_, arg) in receiver.map(|r| (0, r)).iter().chain(args) {
                self.expr(arg, false);
            }
            return;
        };
        let lent = lent_parameters(self.cx, self.map, def);
        let item = item_signature(self.cx, def);
        let Some(signature) = item.as_fn() else {
            return;
        };
        let takes = |ty: Ty| matches!(ty, Ty::Param(at) if lent.contains(&at));
        let borrowed = |convention: Convention, ty: Ty| convention != Convention::Move && takes(ty);
        let called = self
            .map
            .def(def)
            .and_then(|d| d.owner)
            .is_some_and(|owner| is_call_trait(self.map, owner));
        // `T.method(value, ..)` passes the receiver as the first argument.
        let mut declared: Vec<(Convention, Ty)> = Vec::new();
        if receiver.is_none() {
            declared.extend(signature.receiver);
        }
        let receiver_at = declared.len() as u32;
        declared.extend(signature.params.iter().map(|p| (p.convention, p.ty)));
        if let Some(receiver) = receiver {
            let stays = called
                || signature
                    .receiver
                    .is_some_and(|(convention, ty)| borrowed(convention, ty));
            self.expr(receiver, stays);
        }
        for &(at, arg) in args {
            let stays = called && receiver.is_none() && at == 0 && receiver_at == 1
                || declared
                    .get(at as usize)
                    .is_some_and(|&(convention, ty)| borrowed(convention, ty));
            self.expr(arg, stays);
        }
    }

    fn statement(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Expr(expr) => self.expr(*expr, true),
            Stmt::Let {
                pat,
                init,
                otherwise,
            } => {
                let bound = matches!(
                    self.body.pat(*pat).kind,
                    PatKind::Binding { sub: None, .. } | PatKind::Wild
                );
                if let Some(init) = *init {
                    self.expr(init, bound);
                }
                if let Some(otherwise) = *otherwise {
                    self.expr(otherwise, false);
                }
            }
        }
    }

    fn conditions(&mut self, conditions: &[Condition]) {
        for condition in conditions {
            match condition {
                Condition::Test(value) | Condition::Let { value, .. } => {
                    self.expr(*value, false);
                }
            }
        }
    }
}

/// Reports the closures of a body that would leave its frame.
pub(crate) fn check(
    cx: &Cx<'_>,
    map: &DefMap,
    lent: &[u32],
    body: &TypedBody,
    diags: &mut Vec<Diag>,
) {
    if body.exprs.is_empty() || lent.is_empty() && body.closures.is_empty() {
        return;
    }
    let mut escape = Escape {
        cx,
        map,
        body,
        lent: lent.to_vec(),
        captures: &[],
        diags,
    };
    escape.expr(body.root, false);
}
