//! Assignment of bindings declared without a value: each is assigned before
//! it is read, and a `let` only once.

use mote_base::FxHashSet;
use mote_base::{Code, Diag};

use crate::body::{Condition, ExprId, ExprKind, LocalId, LoopId, Stmt, TypedBody};
use crate::report::error;
use crate::ty::Ty;

/// Which of the tracked bindings have a value on the paths to a point.
#[derive(Clone, PartialEq)]
struct Assigned {
    definitely: Vec<bool>,
    maybe: Vec<bool>,
}

/// `None` where no path arrives.
type State = Option<Assigned>;

fn join(a: State, b: State) -> State {
    match (a, b) {
        (None, other) | (other, None) => other,
        (Some(mut a), Some(b)) => {
            for (x, y) in a.definitely.iter_mut().zip(b.definitely) {
                *x &= y;
            }
            for (x, y) in a.maybe.iter_mut().zip(b.maybe) {
                *x |= y;
            }
            Some(a)
        }
    }
}

struct Loop {
    id: LoopId,
    breaks: State,
    continues: State,
}

struct Flow<'a> {
    body: &'a TypedBody,
    /// The bindings declared without a value.
    tracked: Vec<LocalId>,
    state: State,
    loops: Vec<Loop>,
    /// The expressions already reported; loops are walked more than once.
    reported: FxHashSet<ExprId>,
    diags: &'a mut Vec<Diag>,
}

impl Flow<'_> {
    fn slot(&self, local: LocalId) -> Option<usize> {
        self.tracked.iter().position(|&l| l == local)
    }

    fn read(&mut self, at: ExprId, local: LocalId) {
        let (Some(slot), Some(state)) = (self.slot(local), &self.state) else {
            return;
        };
        if state.definitely[slot] || !self.reported.insert(at) {
            return;
        }
        let data = self.body.local(local);
        self.diags.push(
            error(
                Code::E4014,
                self.body.expr(at).span,
                format!("`{}` may have no value here", data.name),
                "A binding is assigned on every path before it is read.",
                "give it a value on each path",
            )
            .secondary(data.span, "declared without a value"),
        );
    }

    fn write(&mut self, at: ExprId, local: LocalId) {
        let (Some(slot), Some(state)) = (self.slot(local), &mut self.state) else {
            return;
        };
        let again = state.maybe[slot];
        state.definitely[slot] = true;
        state.maybe[slot] = true;
        let data = self.body.local(local);
        if again && !data.mutable && self.reported.insert(at) {
            self.diags.push(
                error(
                    Code::E2041,
                    self.body.expr(at).span,
                    format!("`{}` may be assigned twice", data.name),
                    "Only a `var` binding or parameter changes.",
                    "declare it with `var`",
                )
                .secondary(data.span, "declared here"),
            );
        }
    }

    fn expr(&mut self, id: ExprId) {
        mote_base::stack_guard(|| self.expr_inner(id));
        if self.body.expr(id).ty == Ty::Never {
            self.state = None;
        }
    }

    fn expr_inner(&mut self, id: ExprId) {
        let body = self.body;
        match &body.expr(id).kind {
            ExprKind::Error | ExprKind::Literal(_) | ExprKind::UnwrappedNull => {}
            ExprKind::Local(local) => self.read(id, *local),
            ExprKind::Construct { fields, base, .. } => {
                for &(_, value) in fields {
                    self.expr(value);
                }
                if let Some(base) = *base {
                    self.expr(base);
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Payload { base, .. } => self.expr(*base),
            ExprKind::Index { base, index, .. } => {
                self.expr(*base);
                self.expr(*index);
            }
            ExprKind::Array { elements } => {
                for &element in elements {
                    self.expr(element);
                }
            }
            ExprKind::Repeat { value } => self.expr(*value),
            ExprKind::Len(base) => self.expr(*base),
            ExprKind::Comptime { value, .. } => self.expr(*value),
            ExprKind::Const(_) | ExprKind::Intrinsic { .. } => {}
            ExprKind::With { bindings, body } => {
                for binding in bindings {
                    self.expr(binding.init);
                }
                self.expr(*body);
                for binding in bindings {
                    self.expr(binding.close);
                }
            }
            ExprKind::Closure { index } => self.closure(id, *index),
            ExprKind::CallValue { callee, args, .. } => {
                self.expr(*callee);
                for &arg in args {
                    self.expr(arg);
                }
            }
            ExprKind::FnValue(value) => self.expr(*value),
            ExprKind::Unroll { id, copies } => self.unroll(*id, copies),
            ExprKind::Call { receiver, args, .. } => {
                if let Some(receiver) = *receiver {
                    self.expr(receiver);
                }
                for &(_, arg) in args {
                    self.expr(arg);
                }
            }
            ExprKind::Unary { operand, .. } => self.expr(*operand),
            ExprKind::Binary { op, lhs, rhs } => {
                self.expr(*lhs);
                let short = matches!(op, crate::body::BinaryOp::And | crate::body::BinaryOp::Or);
                let skipped = short.then(|| self.state.clone());
                self.expr(*rhs);
                if let Some(skipped) = skipped {
                    self.state = join(self.state.take(), skipped);
                }
            }
            ExprKind::Assign { op, place, value } => match body.expr(*place).kind {
                ExprKind::Local(local) if op.is_none() => {
                    self.expr(*value);
                    self.write(*place, local);
                }
                _ => {
                    self.expr(*place);
                    self.expr(*value);
                }
            },
            ExprKind::Wrapping { lhs, rhs, .. } => {
                self.expr(*lhs);
                self.expr(*rhs);
            }
            ExprKind::Cast(operand) | ExprKind::Dyn(operand) | ExprKind::Deref(operand) => {
                self.expr(*operand)
            }
            ExprKind::Slice {
                base, start, end, ..
            } => {
                for part in [Some(*base), *start, *end].into_iter().flatten() {
                    self.expr(part);
                }
            }
            ExprKind::Block { stmts, tail } => {
                for stmt in stmts {
                    self.statement(stmt);
                }
                if let Some(tail) = *tail {
                    self.expr(tail);
                }
            }
            ExprKind::If {
                conditions,
                then,
                otherwise,
            } => {
                let failed = self.conditions(conditions);
                self.expr(*then);
                let taken = std::mem::replace(&mut self.state, failed);
                if let Some(otherwise) = *otherwise {
                    self.expr(otherwise);
                }
                self.state = join(taken, self.state.take());
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(*scrutinee);
                let mut before = self.state.clone();
                let mut after = None;
                for arm in arms {
                    self.state = before.clone();
                    if let Some(guard) = arm.guard {
                        self.expr(guard);
                        before = join(before, self.state.clone());
                    }
                    self.expr(arm.body);
                    after = join(after, self.state.take());
                }
                self.state = after;
            }
            ExprKind::Loop { id, body } => self.repeat(*id, None, *body),
            ExprKind::While {
                id,
                conditions,
                body,
            } => self.repeat(*id, Some(conditions), *body),
            ExprKind::ForEach {
                id,
                init,
                next,
                body,
                ..
            } => {
                self.expr(*init);
                self.expr(*next);
                self.repeat(*id, Some(&[]), *body);
            }
            ExprKind::For {
                id,
                start,
                end,
                body,
                ..
            } => {
                self.expr(*start);
                self.expr(*end);
                self.repeat(*id, Some(&[]), *body);
            }
            ExprKind::Break { target, value } => {
                if let Some(value) = *value {
                    self.expr(value);
                }
                let state = self.state.take();
                if let Some(found) = self.loops.iter_mut().find(|l| l.id == *target) {
                    found.breaks = join(found.breaks.take(), state);
                }
            }
            ExprKind::Continue { target } => {
                let state = self.state.take();
                if let Some(found) = self.loops.iter_mut().find(|l| l.id == *target) {
                    found.continues = join(found.continues.take(), state);
                }
            }
            ExprKind::Return(value) => {
                if let Some(value) = *value {
                    self.expr(value);
                }
                self.state = None;
            }
        }
    }

    /// A closure reads what it captures where it is written. Its body runs
    /// apart from the code around it.
    fn closure(&mut self, at: ExprId, index: u32) {
        let body = self.body;
        let closure = &body.closures[index as usize];
        for &local in &closure.captures {
            self.read(at, local);
        }
        let around = self.state.clone();
        let loops = std::mem::take(&mut self.loops);
        self.expr(closure.root);
        self.loops = loops;
        self.state = around;
    }

    fn statement(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Expr(expr) => self.expr(*expr),
            Stmt::Let {
                pat,
                init,
                otherwise,
            } => {
                if let Some(init) = *init {
                    self.expr(init);
                } else if let crate::body::PatKind::Binding { local, .. } = self.body.pat(*pat).kind
                    && let (Some(slot), Some(state)) = (self.slot(local), &mut self.state)
                {
                    // A declaration in a loop starts over.
                    state.definitely[slot] = false;
                    state.maybe[slot] = false;
                }
                if let Some(otherwise) = *otherwise {
                    let matched = self.state.clone();
                    self.expr(otherwise);
                    self.state = matched;
                }
            }
        }
    }

    /// Walks a condition chain and gives the state where it fails.
    fn conditions(&mut self, conditions: &[Condition]) -> State {
        let mut failed = None;
        for condition in conditions {
            match condition {
                Condition::Test(value) | Condition::Let { value, .. } => self.expr(*value),
            }
            failed = join(failed, self.state.clone());
        }
        failed
    }

    /// The copies of a `comptime for`, one after another. `continue` leads to
    /// the next copy and `break` out of the last.
    fn unroll(&mut self, id: LoopId, copies: &[ExprId]) {
        let mut breaks = None;
        for &copy in copies {
            self.loops.push(Loop {
                id,
                breaks: None,
                continues: None,
            });
            self.expr(copy);
            let Some(finished) = self.loops.pop() else {
                return;
            };
            self.state = join(self.state.take(), finished.continues);
            breaks = join(breaks, finished.breaks);
        }
        self.state = join(self.state.take(), breaks);
    }

    /// A loop. `conditions` is `None` where only `break` leaves it.
    fn repeat(&mut self, id: LoopId, conditions: Option<&[Condition]>, body: ExprId) {
        let before = self.state.clone();
        let mut entry = before.clone();
        loop {
            self.state = entry.clone();
            self.loops.push(Loop {
                id,
                breaks: None,
                continues: None,
            });
            let failed = match conditions {
                // A `for` may run no times.
                Some([]) => self.state.clone(),
                Some(conditions) => self.conditions(conditions),
                None => None,
            };
            self.expr(body);
            let Some(finished) = self.loops.pop() else {
                return;
            };
            let again = join(self.state.take(), finished.continues);
            let next = join(before.clone(), again);
            if next == entry {
                self.state = join(failed, finished.breaks);
                return;
            }
            entry = next;
        }
    }
}

/// Checks the bindings of a body that are declared without a value.
pub(crate) fn check(body: &TypedBody, diags: &mut Vec<Diag>) {
    let tracked: Vec<LocalId> = (0..body.locals.len() as LocalId)
        .filter(|&l| body.local(l).deferred)
        .collect();
    if tracked.is_empty() {
        return;
    }
    let nothing = vec![false; tracked.len()];
    let mut flow = Flow {
        body,
        state: Some(Assigned {
            definitely: nothing.clone(),
            maybe: nothing,
        }),
        tracked,
        loops: Vec::new(),
        reported: FxHashSet::default(),
        diags,
    };
    flow.expr(body.root);
}
