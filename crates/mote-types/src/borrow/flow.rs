//! The dataflow over a graph: backwards, which locals still need their loans;
//! forwards, what is moved and who holds which loan.

use std::collections::BTreeSet;

use mote_base::{Code, Diag, FxHashSet, Span};

use super::build::{Built, changes_capture};
use super::{Block, Escape, Event, How, Loan, LoanKind, Place};
use crate::body::{ExprId, LocalId, TypedBody};
use crate::report::error;

/// The locals that need their loans at or after a point.
type Live = BTreeSet<LocalId>;

#[derive(Clone, Default, PartialEq)]
struct State {
    /// The moves that may have happened, as indices into `Flow::moves`.
    moved: BTreeSet<usize>,
    held: BTreeSet<(LocalId, usize)>,
}

fn before(event: &Event, live: &mut Live) {
    match event {
        Event::Needed(local) => {
            live.insert(*local);
        }
        Event::Leaves { from, .. } => live.extend(from.iter().copied()),
        Event::Hold {
            holder, from, more, ..
        } => {
            let wanted = if *more {
                live.contains(holder)
            } else {
                live.remove(holder)
            };
            if wanted {
                live.extend(from.iter().copied());
            }
        }
        Event::Declare(local) => {
            live.remove(local);
        }
        _ => {}
    }
}

/// The locals needed where each block ends.
fn liveness(graph: &[Block]) -> Vec<Live> {
    let mut entry = vec![Live::new(); graph.len()];
    let mut exit = vec![Live::new(); graph.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for at in (0..graph.len()).rev() {
            let mut live = Live::new();
            for &next in &graph[at].next {
                live.extend(entry[next].iter().copied());
            }
            exit[at] = live.clone();
            for event in graph[at].events.iter().rev() {
                before(event, &mut live);
            }
            if live != entry[at] {
                entry[at] = live;
                changed = true;
            }
        }
    }
    exit
}

struct Flow<'a> {
    body: &'a TypedBody,
    loans: &'a [Loan],
    /// The parameters `@borrows_from` allows a result to borrow from.
    sources: Option<&'a [u32]>,
    /// Each move met: the place and the expression.
    moves: Vec<(Place, ExprId, mote_base::Span)>,
    /// The captures that an owning closure changes, by its expression.
    taken: &'a FxHashSet<(ExprId, LocalId)>,
    reported: FxHashSet<ExprId>,
}

impl Flow<'_> {
    fn name(&self, local: LocalId) -> mote_base::Symbol {
        self.body.local(local).name
    }

    /// E4002 and E4003: a use that a held loan forbids.
    fn against_loans(
        &mut self,
        state: &State,
        live: &Live,
        place: &Place,
        how: How,
        (at, expr): (mote_base::Span, ExprId),
        diags: &mut Vec<Diag>,
    ) {
        for &(holder, loan) in &state.held {
            let loan = &self.loans[loan];
            if !live.contains(&holder)
                || holder == place.root
                || loan.kind == LoanKind::Entry
                || !loan.place.overlaps(place)
                || !loan.exclusive && how == How::Read
            {
                continue;
            }
            if !self.reported.insert(expr) {
                return;
            }
            let name = self.name(place.root);
            let diag = if loan.exclusive {
                error(
                    Code::E4002,
                    at,
                    format!("`{name}` is used while something else may change it"),
                    "Nothing else reaches a place while it is borrowed to be changed.",
                    "use it after the last use of the borrow",
                )
            } else {
                error(
                    Code::E4003,
                    at,
                    format!("`{name}` is changed or moved while it is borrowed"),
                    "A borrowed place stays as it is until the borrow's last use.",
                    "change it after the last use of the borrow",
                )
            };
            diags.push(diag.secondary(loan.at, "borrowed here"));
            return;
        }
    }

    /// E4010 and E4017: a use of what was moved.
    fn against_moves(
        &mut self,
        state: &State,
        place: &Place,
        at: mote_base::Span,
        expr: ExprId,
        diags: &mut Vec<Diag>,
    ) {
        let found = state
            .moved
            .iter()
            .map(|&i| &self.moves[i])
            .find(|(moved, ..)| moved.overlaps(place));
        let Some(&(_, site, from)) = found else {
            return;
        };
        if !self.reported.insert(expr) {
            return;
        }
        let name = self.name(place.root);
        if self.taken.contains(&(site, place.root)) {
            diags.push(changes_capture(name, from).secondary(at, "used here"));
            return;
        }
        diags.push(if site == expr {
            error(
                Code::E4017,
                at,
                format!("`{name}` was moved in an earlier turn of the loop"),
                "A moved value has no owner to move it again.",
                "move it after the loop or give it a new value in each turn",
            )
        } else {
            error(
                Code::E4010,
                at,
                format!("`{name}` is used after it was moved"),
                "A move-only value has one owner, and moving it gives it away.",
                "use it before the move or give it a new value",
            )
            .secondary(from, "moved here")
        });
    }

    /// E4004, E4005 and E4051: what is wrong with a value that leaves with a
    /// loan.
    fn left(&self, to: Escape, loan: usize, at: Span) -> Option<Diag> {
        let loan = &self.loans[loan];
        if loan.kind == LoanKind::Again {
            return None;
        }
        let name = self.name(loan.place.root);
        let diag = match (to, loan.param) {
            (Escape::Stored, _) => error(
                Code::E4005,
                at,
                format!("a borrow of `{name}` is stored where it outlives the call"),
                "What the caller sees may live longer than what is borrowed.",
                "store an owned value, or keep the borrow in a local",
            ),
            (Escape::Returned, None) => error(
                Code::E4004,
                at,
                format!("`{name}` does not live as long as this borrow"),
                "A returned borrow comes from a parameter that the caller keeps.",
                "return an owned value, or take the source as a parameter",
            ),
            (Escape::Returned, Some(param)) => {
                if self.sources.is_none_or(|allowed| allowed.contains(&param)) {
                    return None;
                }
                error(
                    Code::E4051,
                    at,
                    format!("the result borrows from `{name}`, which `@borrows_from` leaves out"),
                    "`@borrows_from` names every parameter the result borrows from.",
                    "name it in `@borrows_from`",
                )
            }
        };
        Some(diag.secondary(loan.at, "borrowed here"))
    }

    fn apply(&mut self, state: &mut State, live: &Live, event: &Event, diags: &mut Vec<Diag>) {
        match event {
            Event::Use {
                place,
                how,
                at,
                expr,
            } => {
                self.against_moves(state, place, *at, *expr, diags);
                self.against_loans(state, live, place, *how, (*at, *expr), diags);
                if *how == How::Move {
                    let found = self
                        .moves
                        .iter()
                        .position(|m| m.1 == *expr && m.0 == *place);
                    let index = found.unwrap_or_else(|| {
                        self.moves.push((place.clone(), *expr, *at));
                        self.moves.len() - 1
                    });
                    state.moved.insert(index);
                }
            }
            Event::Init { place, at, expr } => {
                // A field of a moved value has nowhere to go.
                let inside = state
                    .moved
                    .iter()
                    .map(|&i| &self.moves[i].0)
                    .any(|m| place.within(m) && place.path.len() > m.path.len());
                // A new value does not reach the closure that took the old.
                let changed = state.moved.iter().any(|&i| {
                    let (moved, site, _) = &self.moves[i];
                    moved.overlaps(place) && self.taken.contains(&(*site, place.root))
                });
                if inside || changed {
                    self.against_moves(state, place, *at, *expr, diags);
                }
                self.against_loans(state, live, place, How::Write, (*at, *expr), diags);
                state.moved.retain(|&i| !self.moves[i].0.within(place));
            }
            Event::Declare(local) => {
                state.moved.retain(|&i| self.moves[i].0.root != *local);
                state.held.retain(|&(holder, _)| holder != *local);
            }
            Event::Hold {
                holder,
                loans,
                from,
                more,
            } => {
                let mut found: Vec<usize> = loans.clone();
                found.extend(
                    state
                        .held
                        .iter()
                        .filter(|(h, _)| from.contains(h))
                        .map(|&(_, loan)| loan),
                );
                if !more {
                    state.held.retain(|&(h, _)| h != *holder);
                }
                state.held.extend(found.into_iter().map(|l| (*holder, l)));
            }
            Event::Needed(_) => {}
            Event::Leaves {
                to,
                loans,
                from,
                at,
            } => {
                let held = state.held.iter().filter(|(h, _)| from.contains(h));
                let all: BTreeSet<usize> =
                    loans.iter().copied().chain(held.map(|&(_, l)| l)).collect();
                if let Some(diag) = all.iter().find_map(|&l| self.left(*to, l, *at)) {
                    diags.push(diag);
                }
            }
            Event::End { local, at } => {
                let dangling = state.held.iter().find(|&&(holder, loan)| {
                    holder != *local
                        && live.contains(&holder)
                        && self.loans[loan].kind == LoanKind::Place
                        && self.loans[loan].place.root == *local
                });
                if let Some(&(_, loan)) = dangling {
                    let name = self.name(*local);
                    diags.push(
                        error(
                            Code::E4004,
                            self.loans[loan].at,
                            format!("`{name}` does not live as long as this borrow"),
                            "A borrow ends before what it borrows does.",
                            "declare it further out",
                        )
                        .secondary(*at, "its scope ends here"),
                    );
                    state.held.retain(|&(_, l)| l != loan);
                }
            }
        }
    }
}

pub(super) fn check(body: &TypedBody, graph: &[Block], built: &Built, diags: &mut Vec<Diag>) {
    let exit = liveness(graph);
    let mut flow = Flow {
        body,
        loans: &built.loans,
        sources: built.sources.as_deref(),
        taken: &built.taken,
        moves: Vec::new(),
        reported: FxHashSet::default(),
    };
    let mut entry: Vec<Option<State>> = vec![None; graph.len()];
    if let Some(first) = entry.first_mut() {
        *first = Some(State::default());
    }
    // The first walks find the state at each block; the last one reports.
    let mut silent = Vec::new();
    loop {
        let mut changed = false;
        for at in 0..graph.len() {
            let Some(mut state) = entry[at].clone() else {
                continue;
            };
            for event in &graph[at].events {
                flow.apply(&mut state, &Live::new(), event, &mut silent);
            }
            for &next in &graph[at].next {
                let mut joined = entry[next].clone().unwrap_or_default();
                joined.moved.extend(state.moved.iter().copied());
                joined.held.extend(state.held.iter().copied());
                if entry[next].as_ref() != Some(&joined) {
                    entry[next] = Some(joined);
                    changed = true;
                }
            }
        }
        silent.clear();
        flow.reported.clear();
        if !changed {
            break;
        }
    }
    for (at, block) in graph.iter().enumerate() {
        let Some(mut state) = entry[at].clone() else {
            continue;
        };
        // What is needed after each event, found from the end of the block.
        let mut live = exit[at].clone();
        let mut after = Vec::with_capacity(block.events.len());
        for event in block.events.iter().rev() {
            after.push(live.clone());
            before(event, &mut live);
        }
        for (event, live) in block.events.iter().zip(after.iter().rev()) {
            flow.apply(&mut state, live, event, diags);
        }
    }
}
