//! Ownership of a body: moved values are not used again, and a loaned place is
//! not used against its loan.

mod build;
mod flow;

use mote_base::{Diag, FxHashSet, Span};
use mote_db::Cx;

use crate::body::{ExprId, LocalId, PatId, TypedBody};
use crate::defs::DefMap;
use crate::generics::GenericParam;
use crate::ty::DefId;

/// What a body moves and borrows.
#[derive(Default)]
pub struct Ownership {
    /// The place expressions that are moved out of.
    pub moves: FxHashSet<ExprId>,
    /// The patterns whose bindings take the matched value.
    pub taking: FxHashSet<PatId>,
    /// The locals that name a value owned elsewhere.
    pub borrowed: FxHashSet<LocalId>,
}

/// A part of a local.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Place {
    root: LocalId,
    path: Vec<Step>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Field(u32),
    /// An element, at a constant index where one is written.
    Index(Option<u128>),
}

impl Step {
    fn meets(self, other: Step) -> bool {
        match (self, other) {
            (Step::Index(a), Step::Index(b)) => a.is_none() || b.is_none() || a == b,
            _ => self == other,
        }
    }
}

impl Place {
    fn local(root: LocalId) -> Place {
        Place {
            root,
            path: Vec::new(),
        }
    }

    /// Whether the places share storage.
    fn overlaps(&self, other: &Place) -> bool {
        self.root == other.root && self.path.iter().zip(&other.path).all(|(a, b)| a.meets(*b))
    }

    /// Whether `other` is this place or holds it.
    fn within(&self, other: &Place) -> bool {
        other.path.len() <= self.path.len() && self.overlaps(other)
    }
}

/// How a place is used.
#[derive(Clone, Copy, PartialEq, Eq)]
enum How {
    Read,
    Write,
    Move,
}

#[derive(Clone)]
struct Loan {
    place: Place,
    exclusive: bool,
    at: Span,
}

enum Event {
    Use {
        place: Place,
        how: How,
        at: Span,
        expr: ExprId,
    },
    /// An assignment, which gives a moved place a value again.
    Init {
        place: Place,
        at: Span,
        expr: ExprId,
    },
    /// The local starts over.
    Declare(LocalId),
    /// `holder` holds these loans and those of the locals `from`, in place of
    /// what it held unless `more`.
    Hold {
        holder: LocalId,
        loans: Vec<usize>,
        from: Vec<LocalId>,
        more: bool,
    },
    /// The loans of a local are needed here.
    Needed(LocalId),
    /// The scope of a local ends.
    End { local: LocalId, at: Span },
}

#[derive(Default)]
struct Block {
    events: Vec<Event>,
    next: Vec<usize>,
}

/// Reports what is wrong with the ownership of a body and says what it moves.
pub fn check(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    params: &[GenericParam],
    body: &TypedBody,
    diags: &mut Vec<Diag>,
) -> Ownership {
    if body.exprs.is_empty() {
        return Ownership::default();
    }
    let built = build::build(cx, map, def, params, body, diags);
    for graph in &built.graphs {
        flow::check(body, graph, &built.loans, diags);
    }
    built.ownership
}
