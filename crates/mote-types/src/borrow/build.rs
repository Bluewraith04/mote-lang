//! The control flow of a body as the uses it makes of its places. What one
//! walk of the tree can tell is reported here: conflicts within a call or a
//! construct, and moves of what cannot be moved.

use mote_base::{Code, Diag, FxHashSet, Span};
use mote_db::Cx;

use super::{Block, Event, How, Loan, Ownership, Place, Step};
use crate::body::{
    BinaryOp, Callee, Condition, ExprId, ExprKind, Literal, LocalId, LoopId, PatId, PatKind, Stmt,
    TypedBody,
};
use crate::callable;
use crate::coherence::shown;
use crate::copy::{implements_drop, is_move_only, refused, refused_arguments};
use crate::defs::DefMap;
use crate::generics::GenericParam;
use crate::lang::Lang;
use crate::report::{error, refusal, warning};
use crate::sig::{Convention, item_signature};
use crate::traits::conformance;
use crate::ty::{DefId, DefKind, Ty};

/// Whose value a local names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    Owned,
    /// A `read` parameter.
    Lent,
    /// A `var` parameter.
    Changed,
    /// Part of a value that stays where it is.
    Borrowed,
    /// A `var` binding of a match, which names the matched storage.
    Matched,
    /// The binding of a `with`.
    Scoped,
    /// A local of the function a closure is written in.
    Captured,
}

/// A place in use by the expression around.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Claim {
    Read,
    Var,
    /// The receiver of a `var self` method while its arguments are evaluated.
    Receiver,
    /// The value a match with `var` bindings works on.
    Matched,
}

/// Where the loans of a value come from.
#[derive(Clone, Copy)]
enum Source {
    Loan(usize),
    Holder(LocalId),
}

type Sources = Vec<Source>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// The value is taken.
    Value,
    Read,
    Var,
}

struct Loop {
    id: LoopId,
    head: usize,
    exit: usize,
    scopes: usize,
}

pub(super) struct Built {
    pub graphs: Vec<Vec<Block>>,
    pub loans: Vec<Loan>,
    pub ownership: Ownership,
}

struct Builder<'a, 'db> {
    cx: &'a Cx<'db>,
    map: &'a DefMap,
    body: &'a TypedBody,
    def: DefId,
    params: &'a [GenericParam],
    bindings: Vec<Binding>,
    graph: Vec<Block>,
    at: usize,
    done: Vec<Vec<Block>>,
    loans: Vec<Loan>,
    scopes: Vec<Vec<LocalId>>,
    loops: Vec<Loop>,
    claims: Vec<(Place, Claim, Span)>,
    /// The bindings of the arm whose guard is walked.
    guarded: Vec<LocalId>,
    /// The `var` bindings of in-place patterns.
    in_place: Vec<(LocalId, Span)>,
    /// The locals that the body or one of its closures changes.
    changed: FxHashSet<LocalId>,
    /// The locals that the closure being walked changes.
    written: FxHashSet<LocalId>,
    ownership: Ownership,
    reported: FxHashSet<(Code, Span)>,
    diags: &'a mut Vec<Diag>,
}

impl Builder<'_, '_> {
    fn report(&mut self, diag: Diag, code: Code, at: Span) {
        if self.reported.insert((code, at)) {
            self.diags.push(diag);
        }
    }

    fn moved_type(&self, ty: Ty) -> bool {
        is_move_only(self.cx, self.map, self.params, ty)
    }

    // The graph.

    fn emit(&mut self, event: Event) {
        self.graph[self.at].events.push(event);
    }

    fn block(&mut self) -> usize {
        self.graph.push(Block::default());
        self.graph.len() - 1
    }

    fn edge(&mut self, from: usize, to: usize) {
        self.graph[from].next.push(to);
    }

    /// Continues in a block that follows the current one.
    fn step(&mut self) -> usize {
        let next = self.block();
        self.edge(self.at, next);
        self.at = next;
        next
    }

    // Places.

    /// The place `id` names, with the types of the values it is a part of.
    fn place_of(&self, id: ExprId) -> Option<(Place, Vec<Ty>)> {
        match self.body.expr(id).kind {
            ExprKind::Local(local) => Some((Place::local(local), Vec::new())),
            ExprKind::Field { base, field } => self.part(base, Step::Field(field)),
            ExprKind::Index { base, index } => {
                let constant = match self.body.expr(index).kind {
                    ExprKind::Literal(Literal::Int(value)) => Some(value),
                    _ => None,
                };
                self.part(base, Step::Index(constant))
            }
            ExprKind::Borrow(operand) => self.place_of(operand),
            _ => None,
        }
    }

    fn part(&self, base: ExprId, step: Step) -> Option<(Place, Vec<Ty>)> {
        let (mut place, mut within) = self.place_of(base)?;
        place.path.push(step);
        within.push(self.body.expr(base).ty);
        Some((place, within))
    }

    /// Walks the indices written in a place.
    fn indices(&mut self, id: ExprId) {
        match self.body.expr(id).kind {
            ExprKind::Field { base, .. } | ExprKind::Borrow(base) => self.indices(base),
            ExprKind::Index { base, index } => {
                self.indices(base);
                self.expr(index, Mode::Value);
            }
            _ => {}
        }
    }

    /// E4001, E4002 and E4052: what the expression around already claims.
    fn against_claims(&mut self, place: &Place, how: How, at: Span) {
        let name = self.body.local(place.root).name;
        let found = self.claims.iter().find(|(claimed, claim, _)| {
            claimed.overlaps(place)
                && match claim {
                    Claim::Read | Claim::Receiver => how != How::Read,
                    Claim::Var | Claim::Matched => true,
                }
        });
        if let Some(&(_, claim, since)) = found {
            let (code, message, why, fix) = if claim == Claim::Matched {
                (
                    Code::E4002,
                    format!("`{name}` is used while its `var` bindings name it"),
                    "The value of a match with `var` bindings is borrowed to the end of it.",
                    "use the bindings, or use the value after the match",
                )
            } else {
                (
                    Code::E4001,
                    format!("`{name}` is passed as `var` and used again in one call"),
                    "What a call may change is given to it once.",
                    "copy the value into a variable before the call",
                )
            };
            let diag = error(code, at, message, why, fix).secondary(since, "claimed here");
            self.report(diag, code, at);
        }
        if how != How::Read && self.guarded.contains(&place.root) {
            let diag = error(
                Code::E4052,
                at,
                format!("a guard cannot change `{name}`"),
                "A guard that fails leaves the value to the arms after it.",
                "change it in the body of the arm",
            );
            self.report(diag, Code::E4052, at);
        }
    }

    /// E4011 and E4012: what may not be moved out of.
    fn movable(&mut self, place: &Place, within: &[Ty], at: Span) -> bool {
        let name = self.body.local(place.root).name;
        let element = place.path.iter().any(|s| matches!(s, Step::Index(_)));
        let owner = match self.bindings[place.root as usize] {
            Binding::Owned if element => "an element stays in its array",
            Binding::Owned => "",
            Binding::Lent => "a `read` parameter belongs to the caller",
            Binding::Changed => "a `var` parameter belongs to the caller",
            Binding::Borrowed => "the binding names part of a value that stays",
            Binding::Matched => "a `var` binding names part of the matched value",
            Binding::Scoped => "a `with` binding is closed where its block ends",
            Binding::Captured => "a closure borrows what it captures",
        };
        if !owner.is_empty() {
            let diag = error(
                Code::E4011,
                at,
                format!("cannot move out of `{name}`: {owner}"),
                "Only the owner of a value gives it away.",
                "use it in place, or replace it with `mem.replace`",
            );
            self.report(diag, Code::E4011, at);
        }
        let part = within
            .iter()
            .any(|&ty| implements_drop(self.cx, self.map, ty));
        if part {
            let diag = error(
                Code::E4012,
                at,
                format!("cannot move a field out of `{name}`, whose type has `Drop`"),
                "`drop` is given the whole value.",
                "move the whole value, or replace the field with `mem.replace`",
            );
            self.report(diag, Code::E4012, at);
        }
        owner.is_empty() && !part
    }

    fn access(&mut self, place: Place, within: &[Ty], mut how: How, expr: ExprId) {
        let at = self.body.expr(expr).span;
        self.against_claims(&place, how, at);
        if how == How::Move {
            // What stays is not reported again as moved.
            if !self.movable(&place, within, at) {
                how = How::Read;
            }
        }
        let root = place.root;
        if how != How::Read {
            self.written.insert(root);
            self.changed.insert(root);
        }
        self.emit(Event::Use {
            place,
            how,
            at,
            expr,
        });
        self.emit(Event::Needed(root));
    }

    // Locals and scopes.

    fn declare(&mut self, local: LocalId, binding: Binding) {
        self.bindings[local as usize] = binding;
        self.emit(Event::Declare(local));
        if let Some(scope) = self.scopes.last_mut() {
            scope.push(local);
        }
    }

    fn hold(&mut self, holder: LocalId, sources: &[Source], more: bool) {
        let (mut loans, mut from) = (Vec::new(), Vec::new());
        for source in sources {
            match *source {
                Source::Loan(loan) => loans.push(loan),
                Source::Holder(local) => from.push(local),
            }
        }
        self.emit(Event::Hold {
            holder,
            loans,
            from,
            more,
        });
    }

    /// Ends the locals of the scopes from `depth` on, the innermost first.
    fn leave(&mut self, depth: usize, at: Span) {
        let ended: Vec<LocalId> = self.scopes[depth..]
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev().copied())
            .collect();
        for local in ended {
            self.emit(Event::End { local, at });
        }
    }

    fn open(&mut self) {
        self.scopes.push(Vec::new());
    }

    fn close(&mut self, at: Span) {
        self.leave(self.scopes.len() - 1, at);
        self.scopes.pop();
    }

    /// E4004 for a value that borrows from the scope it leaves.
    fn outlived(&mut self, sources: &[Source], end: Span) {
        for source in sources {
            let Source::Loan(loan) = *source else {
                continue;
            };
            let (root, at) = (self.loans[loan].place.root, self.loans[loan].at);
            // A bound method holds its receiver in a local without a name,
            // which is a copy that the frame keeps.
            let named = self.body.local(root).name.as_str() != "_";
            if named && self.scopes.last().is_some_and(|s| s.contains(&root)) {
                let name = self.body.local(root).name;
                let diag = error(
                    Code::E4004,
                    at,
                    format!("`{name}` does not live as long as this borrow"),
                    "A borrow ends before what it borrows does.",
                    "declare it further out",
                )
                .secondary(end, "its scope ends here");
                self.report(diag, Code::E4004, at);
            }
        }
    }

    // Patterns.

    fn bound_by(&self, pat: PatId, found: &mut Vec<LocalId>) {
        match &self.body.pat(pat).kind {
            PatKind::Binding { local, sub } => {
                found.push(*local);
                if let Some(sub) = *sub {
                    self.bound_by(sub, found);
                }
            }
            PatKind::Variant { fields, .. } => {
                for &field in fields {
                    self.bound_by(field, found);
                }
            }
            PatKind::Array { prefix, suffix, .. } => {
                for &element in prefix.iter().chain(suffix) {
                    self.bound_by(element, found);
                }
            }
            PatKind::Or(alternatives) => {
                if let Some(&first) = alternatives.first() {
                    self.bound_by(first, found);
                }
            }
            _ => {}
        }
    }

    // Matching.

    /// Walks a matched value and says what place it is.
    fn scrutinee(&mut self, value: ExprId, in_place: bool) -> Option<(Place, Vec<Ty>)> {
        let Some((place, within)) = self.place_of(value) else {
            self.expr(value, Mode::Value);
            return None;
        };
        self.indices(value);
        let how = if in_place { How::Write } else { How::Read };
        self.access(place.clone(), &within, how, value);
        Some((place, within))
    }

    /// Declares the bindings of a pattern that has matched `value`.
    fn matched(
        &mut self,
        pat: PatId,
        value: ExprId,
        place: Option<&(Place, Vec<Ty>)>,
        in_place: bool,
    ) {
        let mut bound = Vec::new();
        self.bound_by(pat, &mut bound);
        let takes = bound
            .iter()
            .any(|&l| self.moved_type(self.body.local(l).ty));
        let mut binding = Binding::Owned;
        let mut loan = None;
        if let Some((place, within)) = place {
            let root = place.root;
            let owned = self.bindings[root as usize] == Binding::Owned
                && self.body.local(root).mutable
                && !place.path.iter().any(|s| matches!(s, Step::Index(_)));
            if in_place {
                binding = Binding::Matched;
            } else if takes && owned {
                let mut within = within.clone();
                within.push(self.body.expr(value).ty);
                self.movable(place, &within, self.body.pat(pat).span);
                self.ownership.taking.insert(pat);
                self.emit(Event::Use {
                    place: place.clone(),
                    how: How::Move,
                    at: self.body.pat(pat).span,
                    expr: value,
                });
            } else if takes {
                binding = Binding::Borrowed;
                loan = Some(self.loans.len());
                self.loans.push(Loan {
                    place: place.clone(),
                    exclusive: false,
                    at: self.body.pat(pat).span,
                });
            }
        }
        for local in bound {
            let declared = self.body.local(local);
            if in_place && declared.mutable {
                self.in_place.push((local, declared.span));
            }
            let moved = self.moved_type(self.body.local(local).ty);
            // What is copied is the binding's own.
            let binding = match binding {
                Binding::Borrowed if !moved => Binding::Owned,
                other => other,
            };
            if matches!(binding, Binding::Borrowed | Binding::Matched) {
                self.ownership.borrowed.insert(local);
            }
            self.declare(local, binding);
            if binding == Binding::Borrowed
                && let Some(loan) = loan
            {
                self.hold(local, &[Source::Loan(loan)], false);
            }
        }
    }

    /// A chain of conditions; it goes to `failed` where one does not hold.
    /// Returns how many claims the chain made.
    fn conditions(&mut self, conditions: &[Condition], failed: usize) -> usize {
        let mut claimed = 0;
        for condition in conditions {
            match *condition {
                Condition::Test(value) => {
                    self.expr(value, Mode::Read);
                    self.edge(self.at, failed);
                    self.step();
                }
                Condition::Let {
                    pat,
                    value,
                    in_place,
                } => {
                    let place = self.scrutinee(value, in_place);
                    self.edge(self.at, failed);
                    self.step();
                    self.matched(pat, value, place.as_ref(), in_place);
                    if in_place && let Some((place, _)) = place {
                        let at = self.body.expr(value).span;
                        self.claims.push((place, Claim::Matched, at));
                        claimed += 1;
                    }
                }
            }
        }
        claimed
    }

    // Calls.

    /// One argument; a place it names stays claimed until the call is over.
    fn argument(&mut self, arg: ExprId, convention: Convention) -> Sources {
        let place = self.place_of(arg);
        let sources = match convention {
            Convention::Move => self.expr(arg, Mode::Value),
            Convention::Read => self.expr(arg, Mode::Read),
            Convention::Var => self.expr(arg, Mode::Var),
        };
        let at = self.body.expr(arg).span;
        match (convention, place) {
            (Convention::Read, Some((place, _))) => self.claims.push((place, Claim::Read, at)),
            (Convention::Var, Some((place, _))) => self.claims.push((place, Claim::Var, at)),
            _ => {}
        }
        for source in &sources {
            if let Source::Loan(loan) = *source {
                let loan = &self.loans[loan];
                let claim = if loan.exclusive {
                    Claim::Var
                } else {
                    Claim::Read
                };
                self.claims.push((loan.place.clone(), claim, loan.at));
            }
        }
        sources
    }

    /// What holds loans among the values of a call is needed until it returns.
    fn needed(&mut self, sources: &[Source]) {
        for source in sources {
            if let Source::Holder(local) = *source {
                self.emit(Event::Needed(local));
            }
        }
    }

    fn call(&mut self, callee: Callee, receiver: Option<ExprId>, args: &[(u32, ExprId)]) {
        let mut declared = Vec::new();
        let mut own = None;
        if let Callee::Function(def, _) = callee
            && self.map.def(def).is_some()
            && let Some(signature) = item_signature(self.cx, def).as_fn()
        {
            own = signature.receiver.map(|(convention, _)| convention);
            if receiver.is_none() {
                declared.extend(own);
            }
            declared.extend(signature.params.iter().map(|p| p.convention));
        }
        let claims = self.claims.len();
        let mut sources = Vec::new();
        // A `var self` receiver is claimed once its arguments are evaluated.
        let mut later = None;
        if let Some(receiver) = receiver {
            let convention = own.unwrap_or(Convention::Read);
            match self.place_of(receiver) {
                Some((place, within)) if convention == Convention::Var => {
                    self.indices(receiver);
                    self.access(place.clone(), &within, How::Read, receiver);
                    let at = self.body.expr(receiver).span;
                    self.claims.push((place.clone(), Claim::Receiver, at));
                    later = Some((place, within, receiver));
                }
                _ => sources.extend(self.argument(receiver, convention)),
            }
        }
        for &(at, arg) in args {
            let convention = match callee {
                Callee::Function(..) => declared.get(at as usize).copied(),
                Callee::Builtin(_) => Some(Convention::Read),
            };
            let convention = convention.unwrap_or(Convention::Move);
            // An argument that is part of the receiver is not a copy of it
            // unless the value is a plain one.
            if convention == Convention::Read
                && let Some((receiver, ..)) = &later
                && let Some((place, _)) = self.place_of(arg)
                && receiver.overlaps(&place)
                && !matches!(
                    self.body.expr(arg).ty,
                    Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float(_)
                )
            {
                let span = self.body.expr(arg).span;
                self.against_claims_of(receiver.clone(), span);
            }
            sources.extend(self.argument(arg, convention));
        }
        self.claims.truncate(claims);
        if let Some((place, within, receiver)) = later {
            self.access(place, &within, How::Write, receiver);
        }
        self.needed(&sources);
    }

    /// E4001 for an argument that is part of a `var self` receiver.
    fn against_claims_of(&mut self, receiver: Place, at: Span) {
        let name = self.body.local(receiver.root).name;
        let diag = error(
            Code::E4001,
            at,
            format!("`{name}` is passed as `var` and used again in one call"),
            "What a call may change is given to it once.",
            "copy the value into a variable before the call",
        );
        self.report(diag, Code::E4001, at);
    }

    fn call_value(&mut self, callee: ExprId, args: &[ExprId], spread: bool) {
        let ty = self.body.expr(callee).ty;
        let mutates = callable::closure(ty).is_some_and(|c| c.mutates);
        let mode = if mutates { Mode::Var } else { Mode::Read };
        let claims = self.claims.len();
        let mut sources = self.expr(callee, mode);
        let conventions: Vec<Convention> = callable::callable(ty)
            .map(|c| c.parameters().map(|(convention, _)| convention).collect())
            .unwrap_or_default();
        for (at, &arg) in args.iter().enumerate() {
            let convention = conventions.get(at).copied().filter(|_| !spread);
            sources.extend(self.argument(arg, convention.unwrap_or(Convention::Read)));
        }
        self.claims.truncate(claims);
        self.needed(&sources);
    }

    /// The loans a closure takes on what it captures, and the graph of its
    /// body.
    fn closure(&mut self, id: ExprId, index: u32) -> Sources {
        let body = self.body;
        let closure = &body.closures[index as usize];
        let shape = callable::callable(body.expr(id).ty);

        let around = (
            std::mem::take(&mut self.graph),
            self.at,
            self.bindings.clone(),
            std::mem::take(&mut self.scopes),
            std::mem::take(&mut self.loops),
            std::mem::take(&mut self.claims),
            std::mem::take(&mut self.guarded),
            std::mem::take(&mut self.written),
        );
        self.graph = vec![Block::default()];
        self.at = 0;
        for &local in &closure.captures {
            self.bindings[local as usize] = Binding::Captured;
        }
        self.open();
        for (at, &param) in closure.params.iter().enumerate() {
            let convention = shape
                .and_then(|c| c.parameters().nth(at))
                .map_or(Convention::Read, |(convention, _)| convention);
            self.declare(param, parameter(convention));
        }
        self.expr(closure.root, Mode::Value);
        let written = std::mem::take(&mut self.written);
        let graph = std::mem::take(&mut self.graph);
        self.done.push(graph);
        (
            self.graph,
            self.at,
            self.bindings,
            self.scopes,
            self.loops,
            self.claims,
            self.guarded,
            self.written,
        ) = around;

        let span = body.expr(id).span;
        let mut sources = Vec::new();
        for &local in &closure.captures {
            let exclusive = written.contains(&local);
            let how = if exclusive { How::Write } else { How::Read };
            self.access(Place::local(local), &[], how, id);
            sources.push(Source::Loan(self.loans.len()));
            // A capture that is itself a closure brings its own loans.
            sources.push(Source::Holder(local));
            self.loans.push(Loan {
                place: Place::local(local),
                exclusive,
                at: span,
            });
        }
        sources
    }

    // Expressions.

    /// Walks `id` and says where the loans of its value come from.
    fn expr(&mut self, id: ExprId, mode: Mode) -> Sources {
        let sources = mote_base::stack_guard(|| self.expr_inner(id, mode));
        if self.body.expr(id).ty == Ty::Never {
            // Nothing runs after it.
            self.at = self.block();
        }
        sources
    }

    fn values(&mut self, ids: impl IntoIterator<Item = ExprId>) -> Sources {
        let mut sources = Vec::new();
        for id in ids {
            sources.extend(self.expr(id, Mode::Value));
        }
        sources
    }

    fn expr_inner(&mut self, id: ExprId, mode: Mode) -> Sources {
        let body = self.body;
        let expr = body.expr(id);
        if let Some((place, within)) = self.place_of(id) {
            self.indices(id);
            let how = match mode {
                Mode::Var => How::Write,
                Mode::Read => How::Read,
                Mode::Value if body.forced.contains(&id) || self.moved_type(expr.ty) => How::Move,
                Mode::Value => How::Read,
            };
            if how == How::Move {
                self.ownership.moves.insert(id);
            }
            let holder = place.path.is_empty().then_some(place.root);
            self.access(place, &within, how, id);
            return holder.map(Source::Holder).into_iter().collect();
        }
        match &expr.kind {
            ExprKind::Error
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Const(_)
            | ExprKind::Intrinsic { .. }
            | ExprKind::Comptime { .. }
            | ExprKind::UnwrappedNull => Vec::new(),
            ExprKind::Construct { fields, base, .. } => {
                self.values(fields.iter().map(|&(_, value)| value).chain(*base))
            }
            ExprKind::Field { base, .. } => {
                self.expr(*base, Mode::Read);
                Vec::new()
            }
            ExprKind::Index { base, index } => {
                self.expr(*base, Mode::Read);
                self.expr(*index, Mode::Value);
                if mode == Mode::Value && self.moved_type(expr.ty) {
                    let diag = error(
                        Code::E4011,
                        expr.span,
                        "cannot move an element out of an array",
                        "Only the owner of a value gives it away.",
                        "use it in place",
                    );
                    self.report(diag, Code::E4011, expr.span);
                }
                Vec::new()
            }
            ExprKind::Array { elements } => self.values(elements.iter().copied()),
            ExprKind::Repeat { value } => self.values([*value]),
            ExprKind::Len(base) | ExprKind::Borrow(base) => {
                self.expr(*base, Mode::Read);
                Vec::new()
            }
            ExprKind::Cast(operand) => self.expr(*operand, Mode::Value),
            ExprKind::FnValue(value) => self.expr(*value, Mode::Value),
            ExprKind::Unary { operand, .. } => {
                self.expr(*operand, Mode::Read);
                Vec::new()
            }
            ExprKind::Wrapping { lhs, rhs, .. } => {
                self.expr(*lhs, Mode::Read);
                self.expr(*rhs, Mode::Read);
                Vec::new()
            }
            ExprKind::Binary { op, lhs, rhs } => {
                self.expr(*lhs, Mode::Read);
                if matches!(op, BinaryOp::And | BinaryOp::Or) {
                    let join = self.block();
                    self.edge(self.at, join);
                    self.step();
                    self.expr(*rhs, Mode::Read);
                    self.edge(self.at, join);
                    self.at = join;
                } else {
                    self.expr(*rhs, Mode::Read);
                }
                Vec::new()
            }
            ExprKind::Assign { op, place, value } => {
                self.assign(op.is_some(), *place, *value);
                Vec::new()
            }
            ExprKind::Call {
                callee,
                receiver,
                args,
            } => {
                self.call(*callee, *receiver, args);
                Vec::new()
            }
            ExprKind::CallValue {
                callee,
                args,
                spread,
            } => {
                self.call_value(*callee, args, *spread);
                Vec::new()
            }
            ExprKind::Closure { index } => self.closure(id, *index),
            ExprKind::Block { stmts, tail } => {
                self.open();
                for stmt in stmts {
                    self.statement(stmt);
                }
                let sources = tail.map_or_else(Vec::new, |tail| self.expr(tail, mode));
                self.outlived(&sources, expr.span);
                self.close(expr.span);
                sources
            }
            ExprKind::If {
                conditions,
                then,
                otherwise,
            } => {
                let failed = self.block();
                let join = self.block();
                let claims = self.claims.len();
                self.open();
                self.conditions(conditions, failed);
                let mut sources = self.expr(*then, mode);
                self.close(expr.span);
                self.claims.truncate(claims);
                self.edge(self.at, join);
                self.at = failed;
                if let Some(otherwise) = *otherwise {
                    sources.extend(self.expr(otherwise, mode));
                }
                self.edge(self.at, join);
                self.at = join;
                sources
            }
            ExprKind::Match {
                scrutinee,
                in_place,
                arms,
            } => {
                let place = self.scrutinee(*scrutinee, *in_place);
                let claims = self.claims.len();
                if *in_place && let Some((place, _)) = &place {
                    let at = body.expr(*scrutinee).span;
                    self.claims.push((place.clone(), Claim::Matched, at));
                }
                let join = self.block();
                let mut dispatch = self.at;
                let mut sources = Vec::new();
                for arm in arms {
                    let next = self.block();
                    self.at = self.block();
                    self.edge(dispatch, self.at);
                    self.edge(dispatch, next);
                    self.open();
                    if let Some(guard) = arm.guard {
                        let mut bound = Vec::new();
                        self.bound_by(arm.pat, &mut bound);
                        for &local in &bound {
                            self.declare(local, Binding::Borrowed);
                        }
                        self.guarded = bound;
                        self.expr(guard, Mode::Read);
                        self.guarded.clear();
                        self.edge(self.at, next);
                        self.step();
                    }
                    self.matched(arm.pat, *scrutinee, place.as_ref(), *in_place);
                    sources.extend(self.expr(arm.body, mode));
                    self.close(expr.span);
                    self.edge(self.at, join);
                    dispatch = next;
                }
                self.claims.truncate(claims);
                self.at = join;
                sources
            }
            ExprKind::Loop { id, body } => {
                self.repeat(*id, expr.span, |_, _| {}, *body);
                Vec::new()
            }
            ExprKind::While {
                id,
                conditions,
                body,
            } => {
                self.repeat(
                    *id,
                    expr.span,
                    |builder, exit| {
                        builder.conditions(conditions, exit);
                    },
                    *body,
                );
                Vec::new()
            }
            ExprKind::ForEach {
                id,
                iter,
                init,
                next,
                some,
                body,
                ..
            } => {
                self.open();
                self.expr(*init, Mode::Value);
                self.declare(*iter, Binding::Owned);
                self.repeat(
                    *id,
                    expr.span,
                    |builder, exit| {
                        builder.expr(*next, Mode::Value);
                        builder.edge(builder.at, exit);
                        builder.step();
                        builder.matched(*some, *next, None, false);
                    },
                    *body,
                );
                self.close(expr.span);
                Vec::new()
            }
            ExprKind::For {
                id,
                pat,
                start,
                end,
                body,
                ..
            } => {
                self.expr(*start, Mode::Value);
                self.expr(*end, Mode::Value);
                self.repeat(
                    *id,
                    expr.span,
                    |builder, exit| {
                        builder.edge(builder.at, exit);
                        builder.step();
                        builder.matched(*pat, *start, None, false);
                    },
                    *body,
                );
                Vec::new()
            }
            ExprKind::Break { target, value } => {
                if let Some(value) = *value {
                    self.expr(value, Mode::Value);
                }
                let found = self.loops.iter().rfind(|l| l.id == *target);
                if let Some((exit, scopes)) = found.map(|l| (l.exit, l.scopes)) {
                    self.leave(scopes, expr.span);
                    self.edge(self.at, exit);
                }
                Vec::new()
            }
            ExprKind::Continue { target } => {
                let found = self.loops.iter().rfind(|l| l.id == *target);
                if let Some((head, scopes)) = found.map(|l| (l.head, l.scopes)) {
                    self.leave(scopes, expr.span);
                    self.edge(self.at, head);
                }
                Vec::new()
            }
            ExprKind::Return(value) => {
                if let Some(value) = *value {
                    self.expr(value, Mode::Value);
                }
                self.leave(0, expr.span);
                Vec::new()
            }
            ExprKind::With {
                bindings,
                body: inner,
            } => {
                self.open();
                for binding in bindings {
                    self.expr(binding.init, Mode::Value);
                    self.declare(binding.local, Binding::Scoped);
                }
                let sources = self.expr(*inner, mode);
                for binding in bindings.iter().rev() {
                    self.expr(binding.close, Mode::Read);
                }
                self.close(expr.span);
                sources
            }
            ExprKind::Unroll { id, copies } => {
                let exit = self.block();
                for &copy in copies {
                    let head = self.block();
                    self.loops.push(Loop {
                        id: *id,
                        head,
                        exit,
                        scopes: self.scopes.len(),
                    });
                    self.expr(copy, Mode::Read);
                    self.loops.pop();
                    self.edge(self.at, head);
                    self.at = head;
                }
                self.edge(self.at, exit);
                self.at = exit;
                Vec::new()
            }
        }
    }

    /// A loop whose turns start with `enter`, which may leave for the exit.
    fn repeat(&mut self, id: LoopId, at: Span, enter: impl FnOnce(&mut Self, usize), body: ExprId) {
        let exit = self.block();
        let head = self.step();
        self.loops.push(Loop {
            id,
            head,
            exit,
            scopes: self.scopes.len(),
        });
        let claims = self.claims.len();
        self.open();
        enter(self, exit);
        self.expr(body, Mode::Read);
        self.close(at);
        self.claims.truncate(claims);
        self.loops.pop();
        self.edge(self.at, head);
        self.at = exit;
    }

    fn assign(&mut self, compound: bool, place: ExprId, value: ExprId) {
        let mode = if compound { Mode::Read } else { Mode::Value };
        let sources = self.expr(value, mode);
        let Some((target, within)) = self.place_of(place) else {
            self.expr(place, Mode::Var);
            return;
        };
        self.indices(place);
        if compound {
            self.access(target, &within, How::Write, place);
            return;
        }
        let at = self.body.expr(place).span;
        self.against_claims(&target, How::Write, at);
        let (root, part) = (target.root, !target.path.is_empty());
        self.written.insert(root);
        self.changed.insert(root);
        self.emit(Event::Init {
            place: target,
            at,
            expr: place,
        });
        self.hold(root, &sources, part);
    }

    fn statement(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Expr(expr) => {
                self.expr(*expr, Mode::Read);
            }
            Stmt::Let {
                pat,
                init,
                otherwise,
            } => {
                let plain = match self.body.pat(*pat).kind {
                    PatKind::Binding { local, sub: None } => Some(local),
                    _ => None,
                };
                if let Some(local) = plain {
                    let sources = init.map_or_else(Vec::new, |init| self.expr(init, Mode::Value));
                    self.declare(local, Binding::Owned);
                    if !sources.is_empty() {
                        self.hold(local, &sources, false);
                    }
                    return;
                }
                if matches!(self.body.pat(*pat).kind, PatKind::Wild) {
                    if let Some(init) = *init {
                        self.expr(init, Mode::Read);
                    }
                    return;
                }
                let place = init.and_then(|init| self.scrutinee(init, false));
                if let Some(otherwise) = *otherwise {
                    let matched = self.block();
                    self.edge(self.at, matched);
                    self.step();
                    self.expr(otherwise, Mode::Read);
                    self.at = matched;
                }
                if let Some(init) = *init {
                    self.matched(*pat, init, place.as_ref(), false);
                }
            }
        }
    }

    // What the types of a body may be.

    /// W4003 for a `var` binding that nothing is written through.
    fn unused_var_borrows(&mut self) {
        for (local, at) in std::mem::take(&mut self.in_place) {
            let name = self.body.local(local).name.as_str();
            if self.changed.contains(&local) || name.starts_with('_') {
                continue;
            }
            let diag = warning(
                Code::W4003,
                at,
                format!("nothing is written through `{name}`"),
                "A `var` binding is there to change what it names.",
                "remove `var`",
            );
            self.report(diag, Code::W4003, at);
        }
    }

    /// E2016, E3010 and E3083.
    fn types(&mut self) {
        let drop = self.map.lang_item(Lang::Drop);
        for expr in &self.body.exprs {
            if let ExprKind::Repeat { value } = expr.kind
                && is_move_only(self.cx, self.map, self.params, self.body.expr(value).ty)
                && self.reported.insert((Code::E2016, expr.span))
            {
                self.diags.push(error(
                    Code::E2016,
                    expr.span,
                    "`[value; n]` copies its value, and this one is moved",
                    "A moved value has one owner.",
                    "write each element",
                ));
            }
            let mut found = refused(self.cx, self.map, self.params, expr.ty);
            if let ExprKind::Call {
                callee: Callee::Function(method, args),
                ..
            } = expr.kind
                && let Some(data) = self.map.def(method)
            {
                found = found
                    .or_else(|| refused_arguments(self.cx, self.map, self.params, method, args));
                let drops = data.owner.is_some_and(|owner| {
                    drop == Some(owner)
                        || conformance(self.cx, owner).is_some_and(|c| drop == Some(c.trait_))
                });
                if drops && self.reported.insert((Code::E3083, expr.span)) {
                    self.diags.push(error(
                        Code::E3083,
                        expr.span,
                        "`drop` is not called by hand",
                        "A value is dropped once, where its owner lets go of it.",
                        "write `mem.drop(move value)` to drop it early",
                    ));
                }
            }
            if let Some((param, moved)) = found
                && self.reported.insert((Code::E3010, expr.span))
            {
                let moved = shown(self.map, self.cx, self.def, moved);
                self.diags.push(refusal(param, &moved, expr.span));
            }
        }
    }
}

fn parameter(convention: Convention) -> Binding {
    match convention {
        Convention::Read => Binding::Lent,
        Convention::Var => Binding::Changed,
        Convention::Move => Binding::Owned,
    }
}

pub(super) fn build(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    params: &[GenericParam],
    body: &TypedBody,
    diags: &mut Vec<Diag>,
) -> Built {
    let mut builder = Builder {
        cx,
        map,
        body,
        def,
        params,
        bindings: vec![Binding::Owned; body.locals.len()],
        graph: vec![Block::default()],
        at: 0,
        done: Vec::new(),
        loans: Vec::new(),
        scopes: Vec::new(),
        loops: Vec::new(),
        claims: Vec::new(),
        guarded: Vec::new(),
        in_place: Vec::new(),
        changed: FxHashSet::default(),
        written: FxHashSet::default(),
        ownership: Ownership::default(),
        reported: FxHashSet::default(),
        diags,
    };
    let mut conventions = Vec::new();
    // An expression written in a signature has no parameters of its own, and
    // asking for that signature from it would go in a circle.
    let function =
        !body.params.is_empty() && map.def(def).is_some_and(|d| d.kind == DefKind::Function);
    if function && let Some(signature) = item_signature(cx, def).as_fn() {
        conventions.extend(signature.receiver.map(|(convention, _)| convention));
        conventions.extend(signature.params.iter().map(|p| p.convention));
    }
    builder.open();
    for (at, &param) in body.params.iter().enumerate() {
        let convention = conventions.get(at).copied().unwrap_or(Convention::Read);
        builder.declare(param, parameter(convention));
    }
    for &(_, default) in &body.defaults {
        builder.expr(default, Mode::Value);
    }
    builder.expr(body.root, Mode::Value);
    builder.types();
    builder.unused_var_borrows();
    let mut graphs = builder.done;
    graphs.push(builder.graph);
    Built {
        graphs,
        loans: builder.loans,
        ownership: builder.ownership,
    }
}
