//! The control flow of a body as the uses it makes of its places. What one
//! walk of the tree can tell is reported here: conflicts within a call or a
//! construct, and moves of what cannot be moved.

use mote_base::{Code, Diag, FxHashMap, FxHashSet, Span, Symbol};
use mote_db::Cx;

use super::lints::{self, Candidates};
use super::{Block, Escape, Event, How, Loan, LoanKind, Ownership, Place, Step, stores_borrow};
use crate::body::{
    BinaryOp, Callee, Condition, ExprId, ExprKind, Literal, LocalId, LoopId, PatId, PatKind, Stmt,
    TypedBody,
};
use crate::callable;
use crate::coherence::shown;
use crate::comptime::has_indirections;
use crate::copy::{
    declared_borrow, implements_drop, is_borrow, is_exclusive_borrow, is_move_only, refused,
    refused_arguments,
};
use crate::defs::DefMap;
use crate::generics::{GenericParam, mentions};
use crate::lang::Lang;
use crate::report::{error, refusal, warning};
use crate::sig::{Convention, item_signature};
use crate::traits::{Predicate, conformance, predicates_of};
use crate::ty::{DefId, DefKind, Ty, TyList};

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
    /// A value that an owning closure holds.
    Held,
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
    /// A borrow of a value that lives to the end of its statement.
    Temporary(Span),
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
    /// The parameters `@borrows_from` allows a result to borrow from.
    pub sources: Option<Vec<u32>>,
    /// The captures that an owning closure changes, by its expression.
    pub taken: FxHashSet<(ExprId, LocalId)>,
    pub ownership: Ownership,
}

struct Builder<'a, 'db> {
    cx: &'a Cx<'db>,
    map: &'a DefMap,
    body: &'a TypedBody,
    def: DefId,
    params: &'a [GenericParam],
    /// A type parameter taken to be a borrow type.
    assumed: Option<u32>,
    bindings: Vec<Binding>,
    graph: Vec<Block>,
    at: usize,
    done: Vec<Vec<Block>>,
    loans: Vec<Loan>,
    /// The parameter each local is, where a result may borrow from it.
    source_param: Vec<Option<u32>>,
    /// Whether the body being walked returns a borrow of the function's.
    returns_borrow: bool,
    /// What a closure stores into its captures: the local, and the borrow it
    /// then holds.
    kept: Vec<(LocalId, Sources)>,
    /// Whether the closure body being walked moves out of what it holds.
    consumed: bool,
    /// The captures that an owning closure changes, by its expression.
    taken: FxHashSet<(ExprId, LocalId)>,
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
    /// The locals used so far, in the order the walk met them.
    used: Vec<LocalId>,
    /// Where in `used` the statement being walked begins.
    since: usize,
    /// The locals that something borrows beyond the statement that does.
    pinned: FxHashSet<LocalId>,
    ownership: Ownership,
    candidates: Candidates,
    reported: FxHashSet<(Code, Span)>,
    /// The closures that E2016 refused as type arguments.
    refused_closures: FxHashSet<Ty>,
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
        match &event {
            Event::Use { place, .. } | Event::Init { place, .. } => self.used.push(place.root),
            Event::Needed(local) => self.used.push(*local),
            Event::Hold { loans, .. } | Event::Leaves { loans, .. } => {
                let roots = loans.iter().map(|&loan| self.loans[loan].place.root);
                self.pinned.extend(roots);
            }
            Event::Declare(_) | Event::End { .. } => {}
        }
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
            ExprKind::Payload { base, field, .. } => self.part(base, Step::Payload(field)),
            ExprKind::Index { base, index, .. } => {
                let constant = match self.body.expr(index).kind {
                    ExprKind::Literal(Literal::Int(value)) => Some(value),
                    _ => None,
                };
                self.part(base, Step::Index(constant))
            }
            ExprKind::Deref(reference) => self.part(reference, Step::Deref),
            _ => None,
        }
    }

    /// Whether a value of `ty` is a reference to a class object.
    fn is_reference(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Adt(def, _) if self.map.is_class(def))
    }

    /// Whether `id` is a place reached through a class reference, which others
    /// may hold and write through.
    fn is_shared(&self, id: ExprId) -> bool {
        match self.body.expr(id).kind {
            ExprKind::Field { base, .. } => {
                self.is_reference(self.body.expr(base).ty) || self.is_shared(base)
            }
            ExprKind::Payload { base, .. } | ExprKind::Index { base, .. } => self.is_shared(base),
            ExprKind::Deref(reference) => {
                let def = self.map.std_item("arena", "ArenaRef");
                matches!(self.body.expr(reference).ty, Ty::Adt(found, _) if Some(found) == def)
                    || self.is_shared(reference)
            }
            _ => false,
        }
    }

    /// Whether `id` is stored in a field read by `@variant_field`. A class
    /// object that such a field refers to is not.
    fn through_payload(&self, id: ExprId) -> bool {
        match self.body.expr(id).kind {
            ExprKind::Payload { .. } => true,
            ExprKind::Field { base, .. } => {
                !self.is_reference(self.body.expr(base).ty) && self.through_payload(base)
            }
            ExprKind::Index { base, .. } => self.through_payload(base),
            _ => false,
        }
    }

    /// E4011 for a move or a write of such a field.
    fn payload_stays(&mut self, at: Span) {
        let diag = error(
            Code::E4011,
            at,
            "cannot move or change a field read by `@variant_field`",
            "The field is only read or borrowed.",
            "`match` the value to take or change it",
        );
        self.report(diag, Code::E4011, at);
    }

    /// E4011 for a move out of a shared place.
    fn leaves_shared(&mut self, at: Span) {
        let diag = error(
            Code::E4011,
            at,
            "cannot move out of a field of a class",
            "Other references to the object see its fields.",
            "use it in place, or replace it with `mem.replace`",
        );
        self.report(diag, Code::E4011, at);
    }

    /// E4016 for a borrow of a shared place.
    fn borrows_shared(&mut self, at: Span) {
        let diag = error(
            Code::E4016,
            at,
            "cannot borrow from a field of a class",
            "Another reference to the object may replace what the borrow reads.",
            "copy the field to a local first",
        );
        self.report(diag, Code::E4016, at);
    }

    // Borrows.

    /// Whether a value of `ty` is a view of elements that stand elsewhere.
    fn is_view(&self, ty: Ty) -> bool {
        match ty {
            Ty::StrSlice => true,
            Ty::Adt(def, _) => [
                self.map.std_item("list", "Slice"),
                self.map.std_item("list", "MutSlice"),
            ]
            .contains(&Some(def)),
            _ => false,
        }
    }

    /// Whether `ty` is a thin pointer. It borrows nothing, but while one is
    /// held it keeps what it was made from borrowed.
    fn is_address(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Adt(def, _) if self.map.pointer(def).is_some())
    }

    fn borrows(&self, ty: Ty) -> bool {
        is_borrow(self.cx, self.map, ty) || self.assumed.is_some_and(|at| mentions(ty, at))
    }

    /// E4005 for a borrow given to a generic function that keeps it.
    fn kept_by_callee(&mut self, id: ExprId, def: DefId, args: TyList) {
        for (at, &arg) in args.as_slice().iter().enumerate() {
            if !self.borrows(arg) || !stores_borrow(self.cx, (def, at as u32)) {
                continue;
            }
            let (Some(data), span) = (self.map.def(def), self.body.expr(id).span) else {
                continue;
            };
            let name = data.name;
            let diag = error(
                Code::E4005,
                span,
                format!("`{name}` keeps a value of this borrow type past the call"),
                "A borrow is not stored where it outlives the call.",
                "give it an owned value",
            );
            self.report(diag, Code::E4005, span);
        }
    }

    /// Whether a place is reached through a view or a `MutRef`.
    fn through_reference(&self, place: &Place, within: &[Ty]) -> bool {
        place
            .path
            .iter()
            .zip(within)
            .any(|(step, &base)| match step {
                Step::Deref => true,
                Step::Index(_) => self.is_view(base),
                Step::Field(_) | Step::Payload(_) => false,
            })
    }

    fn loan(&mut self, place: Place, exclusive: bool, at: Span, kind: LoanKind) -> Source {
        let param = self.source_param[place.root as usize];
        self.loans.push(Loan {
            place,
            exclusive,
            at,
            kind,
            param,
        });
        Source::Loan(self.loans.len() - 1)
    }

    /// The loans of a borrow of a place.
    fn borrow_of(&mut self, place: Place, within: &[Ty], exclusive: bool, at: Span) -> Sources {
        if self.through_reference(&place, within) {
            let root = place.root;
            let again = self.loan(place, exclusive, at, LoanKind::Again);
            vec![again, Source::Holder(root)]
        } else {
            vec![self.loan(place, exclusive, at, LoanKind::Place)]
        }
    }

    /// Whether `id` names a value that lives as long as the program.
    fn is_constant(&self, id: ExprId) -> bool {
        matches!(
            self.body.expr(id).kind,
            ExprKind::Literal(_) | ExprKind::Const(_)
        )
    }

    /// The loans of `base[start..end]`.
    fn sliced(&mut self, base: ExprId, exclusive: bool) -> Sources {
        if self.is_shared(base) {
            self.borrows_shared(self.body.expr(base).span);
        }
        let ty = self.body.expr(base).ty;
        let at = self.body.expr(base).span;
        let Some((place, within)) = self.place_of(base) else {
            let mut sources = self.expr(base, Mode::Read);
            if !self.borrows(ty) && !self.is_constant(base) && !self.is_shared(base) {
                sources.push(Source::Temporary(at));
            }
            return sources;
        };
        self.indices(base);
        let how = if exclusive { How::Write } else { How::Read };
        self.access(place.clone(), &within, how, base);
        if !self.is_view(ty) {
            return self.borrow_of(place, &within, exclusive, at);
        }
        // The elements stand where the view points, not in the local.
        let mut sources = vec![Source::Holder(place.root)];
        if exclusive {
            sources.push(self.loan(place, true, at, LoanKind::Again));
        }
        sources
    }

    /// What a result may borrow of an argument, which has the loans `held`.
    fn lent_by(&mut self, arg: ExprId, convention: Convention, held: &[Source], out: &mut Sources) {
        let ty = self.body.expr(arg).ty;
        let at = self.body.expr(arg).span;
        let place = self.place_of(arg);
        if self.is_shared(arg) && !self.borrows(ty) && has_indirections(self.cx, ty) {
            self.borrows_shared(at);
        }
        if self.borrows(ty) || self.is_address(ty) {
            out.extend_from_slice(held);
            if let Some((place, _)) = &place
                && is_exclusive_borrow(self.cx, self.map, ty)
            {
                out.push(self.loan(place.clone(), true, at, LoanKind::Again));
            }
        }
        // A value that is itself a view holds no elements.
        let reference = self.is_view(ty)
            || callable::closure(ty).is_some()
            // A `FixedArena` borrows its bytes and lends its own places.
            || matches!(ty, Ty::Adt(def, _) if declared_borrow(self.cx, def)
                && self.map.std_item("arena", "FixedArena") != Some(def));
        if reference || convention == Convention::Move || !has_indirections(self.cx, ty) {
            return;
        }
        match place {
            Some((place, within)) => {
                let exclusive = convention == Convention::Var;
                out.extend(self.borrow_of(place, &within, exclusive, at));
            }
            None if !self.is_constant(arg) && !self.is_shared(arg) => {
                out.push(Source::Temporary(at));
            }
            None => {}
        }
    }

    /// E4004 for a borrow of a temporary that outlives its statement.
    fn temporaries(&mut self, sources: &[Source]) {
        for source in sources {
            let Source::Temporary(at) = *source else {
                continue;
            };
            let diag = error(
                Code::E4004,
                at,
                "this temporary does not live as long as the borrow of it",
                "A temporary is dropped at the end of its statement.",
                "bind the value to a variable first",
            );
            self.report(diag, Code::E4004, at);
        }
    }

    /// Notes that a value with these loans goes where it may outlive them.
    fn leaves(&mut self, to: Escape, sources: &[Source], at: Span) {
        self.temporaries(sources);
        let (loans, from) = split(sources);
        self.emit(Event::Leaves {
            to,
            loans,
            from,
            at,
        });
    }

    /// E4005 for a borrow stored into a place that outlives the body.
    fn stored(&mut self, place: &Place, within: &[Ty], sources: &[Source], at: Span) {
        let binding = self.bindings[place.root as usize];
        if binding == Binding::Captured {
            self.stored_in_capture(place.root, sources, at);
            return;
        }
        let outside = matches!(binding, Binding::Lent | Binding::Changed | Binding::Matched);
        if outside || self.through_reference(place, within) {
            self.leaves(Escape::Stored, sources, at);
        }
    }

    /// A closure may store into a capture what the function around it can
    /// follow: a borrow of another capture.
    fn stored_in_capture(&mut self, root: LocalId, sources: &[Source], at: Span) {
        let own = sources.iter().any(|source| {
            let of = match *source {
                Source::Loan(loan) => self.loans[loan].place.root,
                Source::Holder(local) => local,
                Source::Temporary(_) => return true,
            };
            self.bindings[of as usize] != Binding::Captured
        });
        if own {
            let name = self.body.local(root).name;
            let diag = error(
                Code::E4005,
                at,
                format!("a borrow of the closure's own value is stored in `{name}`"),
                "What is captured outlives a call of the closure.",
                "store an owned value",
            );
            self.report(diag, Code::E4005, at);
        } else {
            self.kept.push((root, sources.to_vec()));
        }
    }

    fn part(&self, base: ExprId, step: Step) -> Option<(Place, Vec<Ty>)> {
        // What is behind a class reference is no part of the local.
        if matches!(step, Step::Field(_)) && self.is_reference(self.body.expr(base).ty) {
            return None;
        }
        let (mut place, mut within) = self.place_of(base)?;
        place.path.push(step);
        within.push(self.body.expr(base).ty);
        Some((place, within))
    }

    /// Walks the indices written in a place.
    fn indices(&mut self, id: ExprId) {
        match self.body.expr(id).kind {
            ExprKind::Field { base, .. }
            | ExprKind::Payload { base, .. }
            | ExprKind::Deref(base) => self.indices(base),
            ExprKind::Index { base, index, .. } => {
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
        let referred = place.path.contains(&Step::Deref);
        let owner = match self.bindings[place.root as usize] {
            _ if referred => "a `MutRef` names a value owned elsewhere",
            Binding::Owned if element => "an element stays in its array",
            Binding::Owned => "",
            Binding::Lent => "a `read` parameter belongs to the caller",
            Binding::Changed => "a `var` parameter belongs to the caller",
            Binding::Borrowed => "the binding names part of a value that stays",
            Binding::Matched => "a `var` binding names part of the matched value",
            Binding::Scoped => "a `with` binding is closed where its block ends",
            Binding::Captured => "a closure borrows what it captures",
            Binding::Held => {
                self.consumed = true;
                ""
            }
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
        if how != How::Read && self.through_payload(expr) {
            self.payload_stays(at);
            how = How::Read;
        }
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
        self.temporaries(sources);
        let (loans, from) = split(sources);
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
            if self.loans[loan].kind != LoanKind::Place {
                continue;
            }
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
            PatKind::Array {
                prefix,
                suffix,
                named,
                ..
            } => {
                for &element in prefix.iter().chain(named.iter()).chain(suffix) {
                    self.bound_by(element, found);
                }
            }
            PatKind::Deref(inner) => self.bound_by(*inner, found),
            PatKind::Or(alternatives) => {
                if let Some(&first) = alternatives.first() {
                    self.bound_by(first, found);
                }
            }
            _ => {}
        }
    }

    // Matching.

    /// Walks a matched value and says what place it is and where its loans
    /// come from.
    fn scrutinee(&mut self, value: ExprId, in_place: bool) -> Matched {
        let Some((place, within)) = self.place_of(value) else {
            let sources = self.expr(value, Mode::Value);
            return Matched {
                place: None,
                sources,
            };
        };
        self.indices(value);
        let how = if in_place { How::Write } else { How::Read };
        self.access(place.clone(), &within, how, value);
        Matched {
            sources: vec![Source::Holder(place.root)],
            place: Some((place, within)),
        }
    }

    /// The bindings that name the value behind a `MutRef`, and those that name
    /// the rest of a matched value.
    fn kinds_of(&self, pat: PatId, referred: &mut Vec<LocalId>, rest: &mut Vec<LocalId>) {
        match &self.body.pat(pat).kind {
            PatKind::Deref(inner) => self.bound_by(*inner, referred),
            PatKind::Binding { sub: Some(sub), .. } => self.kinds_of(*sub, referred, rest),
            PatKind::Variant { fields, .. } => {
                for &field in fields {
                    self.kinds_of(field, referred, rest);
                }
            }
            PatKind::Array {
                prefix,
                suffix,
                named,
                ..
            } => {
                if let Some(named) = *named {
                    self.bound_by(named, rest);
                }
                for &element in prefix.iter().chain(suffix) {
                    self.kinds_of(element, referred, rest);
                }
            }
            PatKind::Or(alternatives) => {
                if let Some(&first) = alternatives.first() {
                    self.kinds_of(first, referred, rest);
                }
            }
            _ => {}
        }
    }

    /// Declares the bindings of a pattern that has matched `value`.
    fn matched(&mut self, pat: PatId, value: ExprId, found: &Matched, in_place: bool) {
        let place = found.place.as_ref();
        let (mut referred, mut rest) = (Vec::new(), Vec::new());
        self.kinds_of(pat, &mut referred, &mut rest);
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
                && !place
                    .path
                    .iter()
                    .any(|s| matches!(s, Step::Index(_) | Step::Payload(_)));
            if in_place {
                binding = Binding::Matched;
            } else if takes && owned && rest.is_empty() {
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
                let at = self.body.pat(pat).span;
                loan = Some(self.loan(place.clone(), false, at, LoanKind::Place));
            }
        }
        // The rest of an array is a slice of it.
        let mut slice = Vec::new();
        if let Some((place, within)) = place
            && !rest.is_empty()
            && !self.is_view(self.body.expr(value).ty)
        {
            let at = self.body.pat(pat).span;
            slice = self.borrow_of(place.clone(), within, false, at);
        }
        if matches!(binding, Binding::Borrowed | Binding::Matched)
            && let Some((place, _)) = place
        {
            self.pinned.insert(place.root);
        }
        if !referred.is_empty()
            && let Some((place, _)) = place
        {
            self.pinned.insert(place.root);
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
            let binding = if referred.contains(&local) {
                Binding::Matched
            } else {
                binding
            };
            if matches!(binding, Binding::Borrowed | Binding::Matched) {
                self.ownership.borrowed.insert(local);
            }
            self.declare(local, binding);
            let mut sources = Vec::new();
            if binding == Binding::Borrowed {
                sources.extend(loan);
            }
            if self.borrows(self.body.local(local).ty) {
                sources.extend_from_slice(&found.sources);
            }
            if rest.contains(&local) {
                sources.extend_from_slice(&slice);
            }
            if !sources.is_empty() {
                self.hold(local, &sources, false);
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
                    let mut found = self.scrutinee(value, in_place);
                    self.edge(self.at, failed);
                    self.step();
                    found.keep_places();
                    self.matched(pat, value, &found, in_place);
                    if in_place && let Some((place, _)) = found.place {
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

    /// Walks a call and says where the loans of its result come from: the
    /// arguments, or those `@borrows_from` names.
    fn call(
        &mut self,
        id: ExprId,
        callee: Callee,
        receiver: Option<ExprId>,
        args: &[(u32, ExprId)],
    ) -> Sources {
        let ty = self.body.expr(id).ty;
        let result = self.borrows(ty) || self.is_address(ty);
        let mut lent = Vec::new();
        let mut named = None;
        let mut declared = Vec::new();
        let mut own = None;
        // `mem.replace` and `mem.set` store their second argument in their first.
        let mut stores = None;
        if let Callee::Function(def, args) = callee {
            let written = Some(def);
            if written == self.map.std_item("mem", "replace") {
                stores = Some(false);
            } else if written == self.map.std_item("mem", "set") {
                stores = Some(true);
            } else {
                self.kept_by_callee(id, def, args);
            }
        }
        let (mut dest, mut given) = (None, Vec::new());
        if let Callee::Function(def, _) = callee
            && self.map.def(def).is_some()
            && let Some(signature) = item_signature(self.cx, def).as_fn()
        {
            own = signature.receiver.map(|(convention, _)| convention);
            if receiver.is_none() {
                declared.extend(own);
            }
            declared.extend(signature.params.iter().map(|p| p.convention));
            named = signature.borrows_from.clone();
        }
        let lends = |at: u32| result && named.as_ref().is_none_or(|n| n.contains(&at));
        // Arguments of a method are counted after its receiver.
        let first = u32::from(receiver.is_some() && own.is_some());
        let claims = self.claims.len();
        let mut sources = Vec::new();
        // A `var self` receiver is claimed once its arguments are evaluated.
        let mut later = None;
        if let (Some(receiver), Callee::Function(def, _)) = (receiver, callee)
            && self.clones(def)
            && self
                .place_of(receiver)
                .is_some_and(|(place, _)| !self.used[self.since..].contains(&place.root))
        {
            self.candidates.cloned.push(receiver);
        }
        if let Some(receiver) = receiver {
            let mut convention = own.unwrap_or(Convention::Read);
            // A class receiver is not changed, only what it refers to.
            if convention == Convention::Var && self.is_reference(self.body.expr(receiver).ty) {
                convention = Convention::Read;
            }
            match self.place_of(receiver) {
                Some((place, within)) if convention == Convention::Var => {
                    self.indices(receiver);
                    self.access(place.clone(), &within, How::Read, receiver);
                    let at = self.body.expr(receiver).span;
                    self.claims.push((place.clone(), Claim::Receiver, at));
                    later = Some((place, within, receiver));
                    if lends(0) {
                        let held = [Source::Holder(self.loans_root(receiver))];
                        self.lent_by(receiver, convention, &held, &mut lent);
                    }
                }
                _ => {
                    let held = self.argument(receiver, convention);
                    if lends(0) {
                        self.lent_by(receiver, convention, &held, &mut lent);
                    }
                    sources.extend(held);
                }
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
            let held = self.argument(arg, convention);
            if lends(first + at) {
                self.lent_by(arg, convention, &held, &mut lent);
            }
            if stores.is_some() {
                match at {
                    0 => dest = self.place_of(arg),
                    _ => given.clone_from(&held),
                }
            }
            sources.extend(held);
        }
        self.claims.truncate(claims);
        // Walking the arguments shows which closures are called once.
        if let Callee::Function(def, args) = callee {
            self.once_by_callee(id, def, args);
            self.moved_by_callee(id, def, args);
        }
        match stores {
            // What a `MutRef` refers to may stand anywhere.
            Some(true) if !given.is_empty() => {
                let span = self.body.expr(id).span;
                self.leaves(Escape::Stored, &given, span);
            }
            Some(false) if !given.is_empty() => {
                if let Some((place, within)) = dest {
                    let span = self.body.expr(id).span;
                    self.stored(&place, &within, &given, span);
                }
            }
            _ => {}
        }
        if let Some((place, within, receiver)) = later {
            self.access(place, &within, How::Write, receiver);
            // What a method that changes its receiver takes may stay in it.
            for &(_, arg) in args {
                self.keeps(arg, None);
            }
        }
        self.needed(&sources);
        lent
    }

    /// The local a place expression is a part of.
    fn loans_root(&self, id: ExprId) -> LocalId {
        match self.place_of(id) {
            Some((place, _)) => place.root,
            None => mote_base::ice!("the receiver is not a place"),
        }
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

    fn call_value(&mut self, id: ExprId, callee: ExprId, args: &[ExprId], spread: bool) -> Sources {
        let result = self.borrows(self.body.expr(id).ty);
        let mut lent = Vec::new();
        let ty = self.body.expr(callee).ty;
        let closure = callable::closure(ty);
        let object = crate::dyns::call_trait(self.map, ty);
        let mutates = closure.is_some_and(|c| c.mutates) || object == Some(Lang::CallMut);
        let mode = if mutates { Mode::Var } else { Mode::Read };
        let claims = self.claims.len();
        let mut sources = self.expr(callee, mode);
        // A call of what can be called once gives it away.
        let once = self.body.forced.contains(&callee)
            || self.called_once(ty)
            || object == Some(Lang::CallOnce);
        if once && let Some((place, within)) = self.place_of(callee) {
            self.access(place, &within, How::Move, callee);
        }
        let conventions: Vec<Convention> = callable::callable(ty)
            .map(|c| c.parameters().map(|(convention, _)| convention).collect())
            .unwrap_or_default();
        if result {
            lent.extend_from_slice(&sources);
        }
        for (at, &arg) in args.iter().enumerate() {
            let convention = conventions.get(at).copied().filter(|_| !spread);
            let convention = convention.unwrap_or(Convention::Read);
            let held = self.argument(arg, convention);
            if result {
                self.lent_by(arg, convention, &held, &mut lent);
            }
            sources.extend(held);
        }
        self.claims.truncate(claims);
        self.needed(&sources);
        lent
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
        // What a closure returns is not the function's result.
        let returns_borrow = std::mem::take(&mut self.returns_borrow);
        let kept = std::mem::take(&mut self.kept);
        let owning = callable::closure(body.expr(id).ty).is_some_and(|c| c.owning);
        let binding = if owning {
            Binding::Held
        } else {
            Binding::Captured
        };
        for &local in &closure.captures {
            self.bindings[local as usize] = binding;
        }
        let consumed = std::mem::take(&mut self.consumed);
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
        self.returns_borrow = returns_borrow;
        // A closure inside this one stores into what both capture.
        self.kept.extend(kept);
        if std::mem::replace(&mut self.consumed, consumed) {
            self.ownership.once.insert(index);
        }
        if owning {
            for (local, kept) in std::mem::take(&mut self.kept) {
                self.hold(local, &kept, true);
            }
            self.take_captures(id, &closure.captures, &written);
            return Vec::new();
        }

        let span = body.expr(id).span;
        let mut sources = Vec::new();
        for &local in &closure.captures {
            let exclusive = written.contains(&local);
            let how = if exclusive { How::Write } else { How::Read };
            self.access(Place::local(local), &[], how, id);
            sources.push(self.loan(Place::local(local), exclusive, span, LoanKind::Place));
            // A capture that is itself a closure brings its own loans.
            sources.push(Source::Holder(local));
        }
        for (local, kept) in std::mem::take(&mut self.kept) {
            self.hold(local, &kept, true);
        }
        sources
    }

    /// Whether `ty` is a closure of this body that moves out of what it holds.
    fn called_once(&self, ty: Ty) -> bool {
        callable::closure(ty)
            .is_some_and(|c| c.around == self.def && self.ownership.once.contains(&c.index))
    }

    fn once_only(&mut self, at: Span) {
        let diag = error(
            Code::E3090,
            at,
            "a closure that moves a capture out is called only once",
            "Only a `move fn` takes what can be called once.",
            "take `F: move fn(..)` as a type parameter, or copy the value in the closure",
        );
        self.report(diag, Code::E3090, at);
    }

    /// E3090 for such a closure given to a function that may call it twice.
    fn once_by_callee(&mut self, id: ExprId, def: DefId, args: TyList) {
        let once: Vec<u32> = (0..)
            .zip(args.as_slice())
            .filter(|&(_, &arg)| self.called_once(arg))
            .map(|(at, _)| at)
            .collect();
        if once.is_empty() || self.map.def(def).is_none() {
            return;
        }
        let bounds = predicates_of(self.cx, def);
        let repeats = |p: &Predicate| {
            matches!(self.map.lang_of(p.trait_), Some(Lang::Call | Lang::CallMut))
                && matches!(p.self_ty(), Ty::Param(at) if once.contains(&at))
        };
        if bounds.list.iter().any(repeats) {
            let given = once.iter().map(|&at| args.as_slice()[at as usize]);
            self.refused_closures.extend(given);
            self.once_only(self.body.expr(id).span);
        }
    }

    /// E2016 for a closure that holds a moved value, given where values are
    /// copied. Only classifying the closure shows that it is moved.
    fn moved_by_callee(&mut self, id: ExprId, def: DefId, args: TyList) {
        let owns = |&t: &Ty| callable::closure(t).is_some_and(|c| c.owning);
        if !args.as_slice().iter().any(owns) || self.map.def(def).is_none() {
            return;
        }
        let refused = refused_arguments(self.cx, self.map, self.params, def, args);
        let Some((name, moved)) = refused else {
            return;
        };
        if !self.refused_closures.insert(moved) {
            return;
        }
        let at = self.body.expr(id).span;
        let diag = error(
            Code::E2016,
            at,
            format!("a closure that is moved cannot be a `{name}`"),
            "A type parameter takes copied values unless it is `?Copyable`.",
            "bound the parameter by `?Copyable`, or capture copied values",
        );
        self.report(diag, Code::E2016, at);
    }

    /// An owning closure copies or moves what it captures.
    fn take_captures(&mut self, id: ExprId, captures: &[LocalId], written: &FxHashSet<LocalId>) {
        let at = self.body.expr(id).span;
        for &local in captures {
            let (name, ty) = {
                let local = self.body.local(local);
                (local.name, local.ty)
            };
            if self.borrows(ty) {
                let diag = error(
                    Code::E4006,
                    at,
                    format!("`{name}` is a borrow, which this closure cannot hold"),
                    "A closure that outlives its statement holds values of its own.",
                    "capture an owned copy, or keep the closure in this function",
                );
                self.report(diag, Code::E4006, at);
            }
            let moved = self.moved_type(ty);
            let changed = !moved && written.contains(&local);
            let own = self.bindings[local as usize] == Binding::Owned;
            if changed && !own {
                let diag = changes_capture(name, at);
                self.report(diag, Code::E4020, at);
                self.access(Place::local(local), &[], How::Read, id);
                continue;
            }
            if changed {
                self.taken.insert((id, local));
            }
            let how = if moved || changed {
                How::Move
            } else {
                How::Read
            };
            self.access(Place::local(local), &[], how, id);
        }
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

    /// How a block or a branch of type `ty` takes its value: what it gives is
    /// a value of its own, even where the whole is only read.
    fn yields(&self, ty: Ty, mode: Mode) -> Mode {
        if mode == Mode::Read && !is_exclusive_borrow(self.cx, self.map, ty) {
            Mode::Value
        } else {
            mode
        }
    }

    /// Records a value read out of something that keeps it.
    fn copied(&mut self, id: ExprId, mode: Mode) {
        // A shared place is copied for a read too: its value may be replaced.
        let taken = mode == Mode::Value || (mode == Mode::Read && self.is_shared(id));
        if taken && !self.moved_type(self.body.expr(id).ty) {
            self.ownership.copies.insert(id);
        }
    }

    /// Records that `holder` keeps the value of `id`, or the parts of the
    /// literal it is, where they are copies.
    fn keeps(&mut self, id: ExprId, holder: Option<LocalId>) {
        let body = self.body;
        match &body.expr(id).kind {
            ExprKind::Construct { fields, .. } => {
                for &(_, part) in fields {
                    self.keeps(part, holder);
                }
            }
            ExprKind::Array { elements } => {
                for &part in elements {
                    self.keeps(part, holder);
                }
            }
            _ if self.ownership.copies.contains(&id) => {
                self.candidates.kept.insert(id, holder);
            }
            _ => {}
        }
    }

    /// Whether `method` is a `clone`.
    fn clones(&self, method: DefId) -> bool {
        let clone = self.map.lang_item(Lang::Clone);
        self.map
            .def(method)
            .and_then(|data| data.owner)
            .is_some_and(|owner| {
                clone == Some(owner)
                    || conformance(self.cx, owner).is_some_and(|c| clone == Some(c.trait_))
            })
    }

    fn copy_lints(&mut self) {
        let buffers = [
            self.map.std_item("list", "List"),
            self.map.std_item("map", "Map"),
            self.map.std_item("set", "Set"),
            self.map.std_item("bytes", "Bytes"),
            self.map.std_item("mem", "Box"),
        ];
        let buffer = |ty: Ty| match ty {
            Ty::String => true,
            Ty::Adt(def, _) => buffers.contains(&Some(def)),
            _ => false,
        };
        let owned = |local: LocalId| {
            self.bindings[local as usize] == Binding::Owned
                && !self.pinned.contains(&local)
                && !self.ownership.borrowed.contains(&local)
        };
        let mut found = Vec::new();
        for graph in self.done.iter().chain([&self.graph]) {
            lints::copy_in_loop(self.body, graph, &self.candidates, buffer, &mut found);
            lints::redundant_clones(graph, &self.candidates, owned, &mut found);
        }
        for (diag, at) in found {
            let code = diag.code();
            self.report(diag, code, at);
        }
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
        let changes = mode == Mode::Var
            || mode == Mode::Value && (body.forced.contains(&id) || self.moved_type(expr.ty));
        if changes && self.through_payload(id) {
            self.payload_stays(expr.span);
            return Vec::new();
        }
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
            if mode == Mode::Value && how == How::Read {
                self.ownership.copies.insert(id);
            }
            let held = place.path.is_empty() || self.borrows(expr.ty);
            let root = place.root;
            // A copy of what writes through a borrow borrows it again.
            let copied = mode == Mode::Value
                && how != How::Move
                && is_exclusive_borrow(self.cx, self.map, expr.ty);
            let again = copied.then(|| place.clone());
            self.access(place, &within, how, id);
            let mut sources: Sources = held.then_some(Source::Holder(root)).into_iter().collect();
            if let Some(place) = again {
                sources.push(self.loan(place, true, expr.span, LoanKind::Again));
            }
            return sources;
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
            ExprKind::Field { base, .. }
            | ExprKind::Payload { base, .. }
            | ExprKind::Deref(base) => {
                self.copied(id, mode);
                if mode == Mode::Value && self.is_shared(id) && self.moved_type(expr.ty) {
                    self.leaves_shared(expr.span);
                }
                let sources = self.expr(*base, Mode::Read);
                if self.borrows(expr.ty) {
                    sources
                } else {
                    Vec::new()
                }
            }
            ExprKind::Index { base, index, .. } => {
                self.copied(id, mode);
                let sources = self.expr(*base, Mode::Read);
                self.expr(*index, Mode::Value);
                if mode == Mode::Value && self.moved_type(expr.ty) {
                    let diag = error(
                        Code::E4011,
                        expr.span,
                        if matches!(self.body.expr(*base).ty, Ty::Adt(def, _) if self.map.std_item("list", "List") == Some(def))
                        {
                            "cannot move an element out of a list"
                        } else {
                            "cannot move an element out of an array"
                        },
                        "Only the owner of a value gives it away.",
                        "use it in place",
                    );
                    self.report(diag, Code::E4011, expr.span);
                }
                if self.borrows(expr.ty) {
                    sources
                } else {
                    Vec::new()
                }
            }
            ExprKind::Slice {
                base, start, end, ..
            } => {
                for bound in [*start, *end].into_iter().flatten() {
                    self.expr(bound, Mode::Value);
                }
                let exclusive = is_exclusive_borrow(self.cx, self.map, expr.ty);
                self.sliced(*base, exclusive)
            }
            ExprKind::Array { elements } => self.values(elements.iter().copied()),
            ExprKind::Repeat { value } => self.values([*value]),
            ExprKind::Len(base) => {
                self.expr(*base, Mode::Read);
                Vec::new()
            }
            ExprKind::Cast(operand) | ExprKind::Dyn(operand) => self.expr(*operand, Mode::Value),
            ExprKind::FnValue(value) => {
                let sources = self.expr(*value, Mode::Value);
                if self.called_once(body.expr(*value).ty) {
                    self.once_only(expr.span);
                }
                sources
            }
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
            } => self.call(id, *callee, *receiver, args),
            ExprKind::CallValue {
                callee,
                args,
                spread,
            } => self.call_value(id, *callee, args, *spread),
            ExprKind::Closure { index } => self.closure(id, *index),
            ExprKind::Block { stmts, tail } => {
                self.open();
                let last = self.statements(stmts);
                let used = self.used.len();
                self.since = used;
                let yields = self.yields(expr.ty, mode);
                let sources = tail.map_or_else(Vec::new, |tail| self.expr(tail, yields));
                self.released_after(id, &last, used);
                if id == body.root && self.returns_borrow {
                    let at = tail.map_or(expr.span, |tail| body.expr(tail).span);
                    self.leaves(Escape::Returned, &sources, at);
                } else {
                    self.outlived(&sources, expr.span);
                }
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
                let yields = self.yields(expr.ty, mode);
                let mut sources = self.expr(*then, yields);
                self.close(expr.span);
                self.claims.truncate(claims);
                self.edge(self.at, join);
                self.at = failed;
                if let Some(otherwise) = *otherwise {
                    sources.extend(self.expr(otherwise, yields));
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
                let mut found = self.scrutinee(*scrutinee, *in_place);
                found.keep_places();
                let claims = self.claims.len();
                if *in_place && let Some((place, _)) = &found.place {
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
                    self.matched(arm.pat, *scrutinee, &found, *in_place);
                    let yields = self.yields(expr.ty, mode);
                    sources.extend(self.expr(arm.body, yields));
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
                let mut sources = self.expr(*init, Mode::Value);
                // A temporary that is walked lives as long as the loop.
                sources.retain(|s| !matches!(s, Source::Temporary(_)));
                self.declare(*iter, Binding::Owned);
                if !sources.is_empty() {
                    self.hold(*iter, &sources, false);
                }
                self.repeat(
                    *id,
                    expr.span,
                    |builder, exit| {
                        let sources = builder.expr(*next, Mode::Value);
                        builder.edge(builder.at, exit);
                        builder.step();
                        let found = Matched {
                            place: None,
                            sources,
                        };
                        builder.matched(*some, *next, &found, false);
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
                        builder.matched(*pat, *start, &Matched::default(), false);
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
                    let sources = self.expr(value, Mode::Value);
                    if self.returns_borrow {
                        self.leaves(Escape::Returned, &sources, body.expr(value).span);
                    }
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
        self.graph[head].head = true;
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
        if self.through_payload(place) {
            let at = self.body.expr(place).span;
            self.payload_stays(at);
            return;
        }
        let Some((target, within)) = self.place_of(place) else {
            self.expr(place, Mode::Var);
            return;
        };
        self.indices(place);
        if !compound && target.path.is_empty() {
            self.keeps(value, Some(target.root));
        }
        if compound {
            self.access(target, &within, How::Write, place);
            return;
        }
        let at = self.body.expr(place).span;
        self.against_claims(&target, How::Write, at);
        let (root, part) = (target.root, !target.path.is_empty());
        self.written.insert(root);
        self.changed.insert(root);
        let outliving = self.borrows(self.body.expr(value).ty);
        let target_of = target.clone();
        self.emit(Event::Init {
            place: target,
            at,
            expr: place,
        });
        if outliving {
            self.stored(&target_of, &within, &sources, at);
        }
        self.hold(root, &sources, part);
    }

    /// Walks the statements of a block and gives, for each local they declare,
    /// the last of them that uses it.
    fn statements(&mut self, stmts: &[Stmt]) -> FxHashMap<LocalId, usize> {
        let mut last = FxHashMap::default();
        for (at, stmt) in stmts.iter().enumerate() {
            let used = self.used.len();
            self.since = used;
            let declared = self.scopes.last().map_or(0, Vec::len);
            self.statement(stmt);
            let new = self.scopes.last().map(|scope| &scope[declared..]);
            last.extend(new.into_iter().flatten().map(|&local| (local, at)));
            for local in &self.used[used..] {
                if let Some(found) = last.get_mut(local) {
                    *found = at;
                }
            }
        }
        last
    }

    /// Records the locals of the block `id` that its tail, which used what
    /// follows `used`, does not use.
    fn released_after(&mut self, id: ExprId, last: &FxHashMap<LocalId, usize>, used: usize) {
        let tail: FxHashSet<LocalId> = self.used[used..].iter().copied().collect();
        let scope = self.scopes.last().into_iter().flatten();
        let released: Vec<(usize, LocalId)> = scope
            .filter(|local| !tail.contains(local))
            .filter_map(|&local| Some((*last.get(&local)?, local)))
            .collect();
        if !released.is_empty() {
            self.ownership.released.insert(id, released);
        }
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
                    let mut sources =
                        init.map_or_else(Vec::new, |init| self.expr(init, Mode::Value));
                    if !self.borrows(self.body.local(local).ty) {
                        sources.retain(|s| !matches!(s, Source::Temporary(_)));
                    }
                    if let Some(init) = *init {
                        self.keeps(init, Some(local));
                    }
                    self.candidates.bound.insert(local);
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
                let found = init.map(|init| self.scrutinee(init, false));
                if let Some(otherwise) = *otherwise {
                    let matched = self.block();
                    self.edge(self.at, matched);
                    self.step();
                    self.expr(otherwise, Mode::Read);
                    self.at = matched;
                }
                if let (Some(init), Some(found)) = (*init, found) {
                    self.matched(*pat, init, &found, false);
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
                && !self.refused_closures.contains(&moved)
                && self.reported.insert((Code::E3010, expr.span))
            {
                let moved = shown(self.map, self.cx, self.def, moved);
                self.diags.push(refusal(param, &moved, expr.span));
            }
        }
    }
}

/// What a pattern is matched against.
#[derive(Default)]
struct Matched {
    place: Option<(Place, Vec<Ty>)>,
    sources: Sources,
}

impl Matched {
    /// Drops the loans of temporaries, which live as long as the match.
    fn keep_places(&mut self) {
        self.sources.retain(|s| !matches!(s, Source::Temporary(_)));
    }
}

/// The loans and the holders among `sources`.
fn split(sources: &[Source]) -> (Vec<usize>, Vec<LocalId>) {
    let (mut loans, mut from) = (Vec::new(), Vec::new());
    for source in sources {
        match *source {
            Source::Loan(loan) => loans.push(loan),
            Source::Holder(local) => from.push(local),
            Source::Temporary(_) => {}
        }
    }
    (loans, from)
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
    assumed: Option<u32>,
    diags: &mut Vec<Diag>,
) -> Built {
    let mut builder = Builder {
        cx,
        map,
        body,
        def,
        params,
        assumed,
        bindings: vec![Binding::Owned; body.locals.len()],
        graph: vec![Block::default()],
        at: 0,
        done: Vec::new(),
        loans: Vec::new(),
        source_param: vec![None; body.locals.len()],
        returns_borrow: false,
        kept: Vec::new(),
        consumed: false,
        taken: FxHashSet::default(),
        scopes: Vec::new(),
        loops: Vec::new(),
        claims: Vec::new(),
        guarded: Vec::new(),
        in_place: Vec::new(),
        changed: FxHashSet::default(),
        written: FxHashSet::default(),
        used: Vec::new(),
        since: 0,
        pinned: FxHashSet::default(),
        ownership: Ownership::default(),
        candidates: Candidates::default(),
        reported: FxHashSet::default(),
        refused_closures: FxHashSet::default(),
        diags,
    };
    let mut conventions = Vec::new();
    // An expression written in a signature has no parameters of its own, and
    // asking for that signature from it would go in a circle.
    let function =
        !body.params.is_empty() && map.def(def).is_some_and(|d| d.kind == DefKind::Function);
    let mut sources = None;
    if function && let Some(signature) = item_signature(cx, def).as_fn() {
        conventions.extend(signature.receiver.map(|(convention, _)| convention));
        conventions.extend(signature.params.iter().map(|p| p.convention));
        builder.returns_borrow = builder.borrows(signature.ret);
        sources.clone_from(&signature.borrows_from);
    }
    builder.open();
    for (at, &param) in body.params.iter().enumerate() {
        let convention = conventions.get(at).copied().unwrap_or(Convention::Read);
        builder.declare(param, parameter(convention));
        let ty = body.local(param).ty;
        let borrows = builder.borrows(ty);
        // What a `move` parameter holds ends with the call.
        let lives_on = convention != Convention::Move;
        if lives_on && (borrows || has_indirections(cx, ty)) {
            builder.source_param[param as usize] = Some(at as u32);
        }
        if borrows {
            let span = body.local(param).span;
            let loan = builder.loan(Place::local(param), false, span, LoanKind::Entry);
            // What the caller lent goes back even through a `move` parameter.
            if let Source::Loan(entry) = loan {
                builder.loans[entry].param = Some(at as u32);
            }
            builder.hold(param, &[loan], false);
        }
    }
    for &(_, default) in &body.defaults {
        builder.expr(default, Mode::Value);
    }
    let result = builder.expr(body.root, Mode::Value);
    if builder.returns_borrow && !matches!(body.expr(body.root).kind, ExprKind::Block { .. }) {
        builder.leaves(Escape::Returned, &result, body.expr(body.root).span);
    }
    builder.types();
    builder.unused_var_borrows();
    builder.copy_lints();
    let pinned = &builder.pinned;
    #[allow(clippy::disallowed_methods)] // each list is filtered alone
    for released in builder.ownership.released.values_mut() {
        released.retain(|(_, local)| !pinned.contains(local));
    }
    let mut graphs = builder.done;
    graphs.push(builder.graph);
    Built {
        graphs,
        loans: builder.loans,
        sources,
        taken: builder.taken,
        ownership: builder.ownership,
    }
}

/// E4020 for a change that only the closure's own copy would see.
pub(super) fn changes_capture(name: Symbol, at: Span) -> Diag {
    error(
        Code::E4020,
        at,
        format!("an owning closure changes `{name}`, which is used outside it"),
        "An owning closure holds a copy of what it captures.",
        "keep the state in a class instance, or declare it inside the closure",
    )
}
