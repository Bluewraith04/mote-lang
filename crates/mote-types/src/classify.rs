//! Which closures borrow what they capture and which own it.
//!
//! A closure borrows when every use of its value, followed through copies into
//! locals, calls it or lends it to a `read` or `var` parameter whose type is a
//! type parameter with a callable bound. Otherwise it owns what it captures.

use mote_db::Cx;

use crate::body::{Callee, Condition, ExprId, ExprKind, LocalId, PatId, PatKind, Stmt, TypedBody};
use crate::defs::DefMap;
use crate::lang::Lang;
use crate::sig::{Convention, FnSig, item_signature};
use crate::traits::{Predicate, elaborate, predicates_of};
use crate::ty::{DefId, Ty, TyList};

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
fn lent_by(map: &DefMap, signature: &FnSig, bounds: &[Predicate]) -> Vec<u32> {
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

/// Where the value of an expression goes.
#[derive(Clone, Copy)]
enum To {
    /// It is called, lent or discarded.
    Nowhere,
    Local(LocalId),
    /// Anywhere that may keep it.
    Away,
}

/// The values of a body as nodes: its locals, then its closures. An edge from
/// `a` to `b` says that `b` escapes where `a` does.
struct Graph<'a, 'db> {
    cx: &'a Cx<'db>,
    map: &'a DefMap,
    body: &'a TypedBody,
    edges: Vec<Vec<usize>>,
    escaping: Vec<usize>,
}

impl Graph<'_, '_> {
    fn closure_node(&self, index: u32) -> usize {
        self.body.locals.len() + index as usize
    }

    /// The value of `node` goes to `to`.
    fn flow(&mut self, node: usize, to: To) {
        match to {
            To::Nowhere => {}
            To::Local(local) => self.edges[local as usize].push(node),
            To::Away => self.escaping.push(node),
        }
    }

    fn expr(&mut self, id: ExprId, to: To) {
        mote_base::stack_guard(|| self.expr_inner(id, to));
    }

    fn away(&mut self, ids: impl IntoIterator<Item = ExprId>) {
        for id in ids {
            self.expr(id, To::Away);
        }
    }

    fn expr_inner(&mut self, id: ExprId, to: To) {
        let body = self.body;
        match &body.expr(id).kind {
            ExprKind::Error
            | ExprKind::Literal(_)
            | ExprKind::Const(_)
            | ExprKind::Intrinsic { .. }
            | ExprKind::UnwrappedNull
            | ExprKind::Continue { .. } => {}
            ExprKind::Local(local) => self.flow(*local as usize, to),
            ExprKind::Closure { index } => {
                let node = self.closure_node(*index);
                let closure = &body.closures[*index as usize];
                self.flow(node, if closure.bound { To::Away } else { to });
                // What an owning closure captures goes where it goes.
                for &captured in &closure.captures {
                    self.edges[node].push(captured as usize);
                }
                self.expr(closure.root, To::Away);
            }
            ExprKind::CallValue { callee, args, .. } => {
                self.expr(*callee, To::Nowhere);
                self.away(args.iter().copied());
            }
            ExprKind::Call {
                callee,
                receiver,
                args,
            } => self.call(*callee, *receiver, args),
            ExprKind::With {
                bindings,
                body: inner,
            } => {
                for binding in bindings {
                    self.expr(binding.init, To::Away);
                    self.expr(binding.close, To::Nowhere);
                }
                self.expr(*inner, to);
            }
            ExprKind::Block { stmts, tail } => {
                for stmt in stmts {
                    self.statement(stmt);
                }
                if let Some(tail) = *tail {
                    self.expr(tail, to);
                }
            }
            ExprKind::If {
                conditions,
                then,
                otherwise,
            } => {
                self.conditions(conditions);
                self.expr(*then, to);
                if let Some(otherwise) = *otherwise {
                    self.expr(otherwise, to);
                }
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                // A local matched whole is copied into the bindings.
                let whole = match body.expr(*scrutinee).kind {
                    ExprKind::Local(local) => arms
                        .iter()
                        .all(|arm| self.bound_whole(arm.pat).is_some())
                        .then_some(local),
                    _ => None,
                };
                match whole {
                    Some(local) => {
                        for arm in arms {
                            if let Some(To::Local(binding)) = self.bound_whole(arm.pat) {
                                self.flow(local as usize, To::Local(binding));
                            }
                        }
                    }
                    None => self.expr(*scrutinee, To::Away),
                }
                for arm in arms {
                    if let Some(guard) = arm.guard {
                        self.expr(guard, To::Away);
                    }
                    self.expr(arm.body, to);
                }
            }
            ExprKind::Assign { place, value, .. } => {
                self.expr(*place, To::Nowhere);
                let to = match body.expr(*place).kind {
                    ExprKind::Local(local) => To::Local(local),
                    _ => To::Away,
                };
                self.expr(*value, to);
            }
            ExprKind::Construct { fields, base, .. } => {
                self.away(fields.iter().map(|&(_, value)| value));
                self.away(*base);
            }
            ExprKind::Array { elements } => self.away(elements.iter().copied()),
            ExprKind::Field { base: operand, .. }
            | ExprKind::Payload { base: operand, .. }
            | ExprKind::Unary { operand, .. }
            | ExprKind::Repeat { value: operand }
            | ExprKind::Comptime { value: operand, .. }
            | ExprKind::Len(operand)
            | ExprKind::Cast(operand)
            | ExprKind::Dyn(operand)
            | ExprKind::Deref(operand)
            | ExprKind::FnValue(operand) => self.expr(*operand, To::Away),
            ExprKind::Index { base, index, .. } => self.away([*base, *index]),
            ExprKind::Binary { lhs, rhs, .. } | ExprKind::Wrapping { lhs, rhs, .. } => {
                self.away([*lhs, *rhs]);
            }
            ExprKind::Slice {
                base, start, end, ..
            } => self.away([Some(*base), *start, *end].into_iter().flatten()),
            ExprKind::Unroll { copies, .. } => {
                for &copy in copies {
                    self.expr(copy, To::Nowhere);
                }
            }
            ExprKind::Loop { body, .. } => self.expr(*body, To::Nowhere),
            ExprKind::While {
                conditions, body, ..
            } => {
                self.conditions(conditions);
                self.expr(*body, To::Nowhere);
            }
            ExprKind::ForEach {
                init, next, body, ..
            } => {
                self.away([*init, *next]);
                self.expr(*body, To::Nowhere);
            }
            ExprKind::For {
                start, end, body, ..
            } => {
                self.away([*start, *end]);
                self.expr(*body, To::Nowhere);
            }
            ExprKind::Break { value, .. } | ExprKind::Return(value) => self.away(*value),
        }
    }

    /// Where a pattern that names the whole value or nothing puts it.
    fn bound_whole(&self, pat: PatId) -> Option<To> {
        match self.body.pat(pat).kind {
            PatKind::Binding { local, sub: None } => Some(To::Local(local)),
            PatKind::Wild => Some(To::Nowhere),
            _ => None,
        }
    }

    fn call(&mut self, callee: Callee, receiver: Option<ExprId>, args: &[(u32, ExprId)]) {
        let values = receiver.into_iter().chain(args.iter().map(|&(_, arg)| arg));
        let Callee::Function(def, _) = callee else {
            self.away(values);
            return;
        };
        let lent = lent_parameters(self.cx, self.map, def);
        let item = item_signature(self.cx, def);
        let Some(signature) = item.as_fn() else {
            self.away(values);
            return;
        };
        let takes = |ty: Ty| matches!(ty, Ty::Param(at) if lent.contains(&at));
        let borrowed = |convention: Convention, ty: Ty| convention != Convention::Move && takes(ty);
        let called = self
            .map
            .def(def)
            .and_then(|d| d.owner)
            .is_some_and(|owner| is_call_trait(self.map, owner));
        let to = |stays: bool| if stays { To::Nowhere } else { To::Away };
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
            self.expr(receiver, to(stays));
        }
        for &(at, arg) in args {
            let stays = called && receiver.is_none() && at == 0 && receiver_at == 1
                || declared
                    .get(at as usize)
                    .is_some_and(|&(convention, ty)| borrowed(convention, ty));
            self.expr(arg, to(stays));
        }
    }

    fn statement(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Expr(expr) => self.expr(*expr, To::Nowhere),
            Stmt::Let {
                pat,
                init,
                otherwise,
            } => {
                let to = self.bound_whole(*pat).unwrap_or(To::Away);
                if let Some(init) = *init {
                    self.expr(init, to);
                }
                self.away(*otherwise);
            }
        }
    }

    fn conditions(&mut self, conditions: &[Condition]) {
        for condition in conditions {
            match condition {
                Condition::Test(value) | Condition::Let { value, .. } => {
                    self.expr(*value, To::Away);
                }
            }
        }
    }

    /// Whether each closure of the body escapes.
    fn escapes(mut self) -> Vec<bool> {
        let mut seen = vec![false; self.edges.len()];
        let mut work = std::mem::take(&mut self.escaping);
        while let Some(node) = work.pop() {
            if !std::mem::replace(&mut seen[node], true) {
                work.extend_from_slice(&self.edges[node]);
            }
        }
        seen.split_off(self.body.locals.len())
    }
}

/// `ty` with the closures of `around` that own their captures marked.
fn marked(ty: Ty, around: DefId, owning: &[bool]) -> Ty {
    let Some(list) = ty.arguments() else {
        return ty;
    };
    let types: Vec<Ty> = list
        .as_slice()
        .iter()
        .map(|&t| mote_base::stack_guard(|| marked(t, around, owning)))
        .collect();
    let changed = types != list.as_slice();
    let ty = if changed {
        ty.with_arguments(TyList::new(&types))
    } else {
        ty
    };
    match crate::callable::closure(ty) {
        Some(c) if c.around == around && owning.get(c.index as usize) == Some(&true) => {
            crate::callable::owning(ty)
        }
        _ => ty,
    }
}

/// Marks, in every type of the body of `def`, the closures that own what they
/// capture.
pub(crate) fn classify(cx: &Cx<'_>, map: &DefMap, def: DefId, body: &mut TypedBody) {
    if body.closures.is_empty() || body.exprs.is_empty() {
        return;
    }
    let nodes = body.locals.len() + body.closures.len();
    let mut graph = Graph {
        cx,
        map,
        body,
        edges: vec![Vec::new(); nodes],
        escaping: Vec::new(),
    };
    graph.expr(body.root, To::Away);
    for &(_, default) in &body.defaults {
        graph.expr(default, To::Away);
    }
    let mut owning = graph.escapes();
    // A closure that captures nothing has nothing to own.
    for (owns, closure) in owning.iter_mut().zip(&body.closures) {
        *owns &= !closure.captures.is_empty();
    }
    if !owning.contains(&true) {
        return;
    }
    let mark = |ty: &mut Ty| *ty = marked(*ty, def, &owning);
    let mark_list = |list: &mut TyList| {
        let types: Vec<Ty> = list
            .as_slice()
            .iter()
            .map(|&t| marked(t, def, &owning))
            .collect();
        *list = TyList::new(&types);
    };
    for expr in &mut body.exprs {
        mark(&mut expr.ty);
        match &mut expr.kind {
            ExprKind::Call {
                callee: Callee::Function(_, args),
                ..
            } => mark_list(args),
            ExprKind::Intrinsic { types, .. } => mark_list(types),
            _ => {}
        }
    }
    body.pats.iter_mut().for_each(|p| mark(&mut p.ty));
    body.locals.iter_mut().for_each(|l| mark(&mut l.ty));
}
