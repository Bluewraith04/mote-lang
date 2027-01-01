//! Ownership of a body: moved values are not used again, and a loaned place is
//! not used against its loan.

mod build;
mod flow;
mod lints;

use mote_base::{Code, Diag, FxHashMap, FxHashSet, Span};
use mote_db::{Cx, Participant, query};

use crate::body::{ExprId, LocalId, PatId, TypedBody};
use crate::defs::{DefMap, def_map};
use crate::generics::{GenericParam, generics_of};
use crate::ty::DefId;
use crate::typecheck::typecheck_body;

/// What a body moves and borrows.
#[derive(Default)]
pub struct Ownership {
    /// The place expressions that are moved out of.
    pub moves: FxHashSet<ExprId>,
    /// The places whose value is copied into something that owns it.
    pub copies: FxHashSet<ExprId>,
    /// The patterns whose bindings take the matched value.
    pub taking: FxHashSet<PatId>,
    /// For each block, the locals it declares that nothing uses or borrows
    /// after a statement of it, with the number of that statement.
    pub released: FxHashMap<ExprId, Vec<(usize, LocalId)>>,
    /// The locals that name a value owned elsewhere.
    pub borrowed: FxHashSet<LocalId>,
    /// The closures that move out of what they hold, by their index.
    pub once: FxHashSet<u32>,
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
    /// A field of a variant. Variants share storage, so all of them meet.
    Payload(u32),
    /// An element, at a constant index where one is written.
    Index(Option<u128>),
    /// The value a `MutRef` names.
    Deref,
}

impl Step {
    fn meets(self, other: Step) -> bool {
        match (self, other) {
            (Step::Index(a), Step::Index(b)) => a.is_none() || b.is_none() || a == b,
            (Step::Payload(_), Step::Payload(_)) => true,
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
    kind: LoanKind,
    /// The parameter a result holding this loan borrows from, counting the
    /// receiver first.
    param: Option<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoanKind {
    /// Of a place the body names.
    Place,
    /// Of a local that holds a borrow, which is borrowed again. The borrow it
    /// holds says how long the result lives.
    Again,
    /// What a parameter of a borrow type holds when the body starts.
    Entry,
}

/// Where a value goes that may outlive the body's locals.
#[derive(Clone, Copy)]
enum Escape {
    /// The body returns it.
    Returned,
    /// It is stored where the caller sees it.
    Stored,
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
    /// A value with these loans and those of the locals `from` leaves.
    Leaves {
        to: Escape,
        loans: Vec<usize>,
        from: Vec<LocalId>,
        at: Span,
    },
    /// The scope of a local ends.
    End { local: LocalId, at: Span },
}

#[derive(Default)]
struct Block {
    events: Vec<Event>,
    next: Vec<usize>,
    /// Whether a loop begins here again.
    head: bool,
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
    run(cx, map, def, params, body, None, diags)
}

/// Checks a body, taking the type parameter `assumed` as a borrow type.
fn run(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    params: &[GenericParam],
    body: &TypedBody,
    assumed: Option<u32>,
    diags: &mut Vec<Diag>,
) -> Ownership {
    let built = build::build(cx, map, def, params, body, assumed, diags);
    for graph in &built.graphs {
        flow::check(body, graph, &built, diags);
    }
    built.ownership
}

/// A cycle of generic calls stores what one of its bodies stores.
fn stores_cycle(_: &Cx<'_>, _: (DefId, u32), _: &[Participant]) -> bool {
    false
}

query! {
    /// Whether a function keeps a borrow of the type given to one of its type
    /// parameters in a place that outlives the call.
    pub struct StoresBorrow as fn stores_borrow(cx, key: (DefId, u32)) -> bool,
    recover = stores_cycle
    {
        let (def, at) = key;
        let checked = typecheck_body(cx, def);
        if checked.typed.exprs.is_empty() {
            return false;
        }
        let map = def_map(cx, ());
        let generics = generics_of(cx, def);
        let mut diags = Vec::new();
        run(cx, &map, def, &generics.params, &checked.typed, Some(at), &mut diags);
        let kept = [Code::E4005, Code::E4006];
        diags.iter().any(|d| kept.contains(&d.code()))
    }
}
