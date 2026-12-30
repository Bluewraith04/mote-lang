//! Copies that cost more than they look, found in the control flow of a body.

use mote_base::{Code, Diag, FxHashMap, FxHashSet, Span};

use super::{Block, Event, How, Place};
use crate::body::{ExprId, LocalId, TypedBody};
use crate::report::warning;
use crate::ty::Ty;

/// What the walk of a body records for the lints.
#[derive(Default)]
pub(super) struct Candidates {
    /// The copies that are kept, with the local that keeps each one, or none
    /// where a container does.
    pub kept: FxHashMap<ExprId, Option<LocalId>>,
    /// The locals that a `let` or `var` statement binds.
    pub bound: FxHashSet<LocalId>,
    /// The receivers of the calls of `clone`.
    pub cloned: Vec<ExprId>,
}

/// An event of a graph, as its block and its place in the block.
type At = (usize, usize);

fn events(graph: &[Block]) -> impl Iterator<Item = (At, &Event)> {
    graph.iter().enumerate().flat_map(|(block, b)| {
        b.events
            .iter()
            .enumerate()
            .map(move |(at, e)| ((block, at), e))
    })
}

/// Visits the events that follow `from` on each path, as long as `visit` says
/// to go on. A block that `enter` refuses is not walked.
fn after(
    graph: &[Block],
    from: At,
    enter: impl Fn(usize) -> bool,
    mut visit: impl FnMut(At, &Event) -> bool,
) {
    let mut seen = FxHashSet::default();
    let mut work = vec![(from.0, from.1 + 1)];
    while let Some((block, start)) = work.pop() {
        let rest = graph[block].events.iter().enumerate().skip(start);
        let mut open = true;
        for (at, event) in rest {
            if !visit((block, at), event) {
                open = false;
                break;
            }
        }
        if !open {
            continue;
        }
        for &next in &graph[block].next {
            if enter(next) && seen.insert(next) {
                work.push((next, 0));
            }
        }
    }
}

/// The blocks from which `to` can be reached.
fn leading_to(graph: &[Block], to: usize) -> FxHashSet<usize> {
    let mut before: Vec<Vec<usize>> = vec![Vec::new(); graph.len()];
    for (from, block) in graph.iter().enumerate() {
        for &next in &block.next {
            before[next].push(from);
        }
    }
    let mut found = FxHashSet::default();
    let mut work = vec![to];
    while let Some(block) = work.pop() {
        for &from in &before[block] {
            if found.insert(from) {
                work.push(from);
            }
        }
    }
    found
}

/// Whether the value of `local` is looked at after `from`.
fn used_after(graph: &[Block], from: At, local: LocalId) -> bool {
    let mut used = false;
    after(
        graph,
        from,
        |_| true,
        |_, event| {
            match event {
                Event::Use { place, .. } => used |= place.root == local,
                // What the local lends is followed through its pin, not here.
                Event::Needed(_) => {}
                Event::Leaves { from, .. } | Event::Hold { from, .. } => {
                    used |= from.contains(&local)
                }
                // The local has another value from here.
                Event::Init { place, .. } if place.root == local && place.path.is_empty() => {
                    return false;
                }
                Event::Init { place, .. } => used |= place.root == local,
                Event::Declare(other) if *other == local => return false,
                Event::Declare(_) | Event::End { .. } => {}
            }
            !used
        },
    );
    used
}

/// The place an event writes to, leaving the rest of its value in use.
fn written(event: &Event) -> Option<(&Place, Span)> {
    match event {
        Event::Use {
            place,
            how: How::Write,
            at,
            ..
        } => Some((place, *at)),
        Event::Init { place, at, .. } if !place.path.is_empty() => Some((place, *at)),
        _ => None,
    }
}

/// W4001 for a write in a loop that copies a buffer, because a copy made in
/// the same iteration still shares it.
pub(super) fn copy_in_loop(
    body: &TypedBody,
    graph: &[Block],
    candidates: &Candidates,
    buffer: impl Fn(Ty) -> bool,
    report: &mut Vec<(Diag, Span)>,
) {
    for (from, event) in events(graph) {
        let Event::Use {
            place: source,
            expr,
            at: copied,
            ..
        } = event
        else {
            continue;
        };
        let Some(&holder) = candidates.kept.get(expr) else {
            continue;
        };
        if !buffer(body.expr(*expr).ty) {
            continue;
        }
        let inside = leading_to(graph, from.0);
        if !inside.contains(&from.0) {
            continue;
        }
        // The same iteration: inside the loop, not back through its head.
        let enter = |block: usize| inside.contains(&block) && !graph[block].head;
        after(graph, from, enter, |at, event| {
            let Some((target, span)) = written(event) else {
                return true;
            };
            let shared = if target.overlaps(source) {
                holder.is_none_or(|holder| used_after(graph, at, holder))
            } else {
                Some(target.root) == holder && used_after(graph, at, source.root)
            };
            if shared {
                let diag = warning(
                    Code::W4001,
                    span,
                    "this write copies the buffer in every iteration",
                    "A write to a buffer that another copy shares makes a copy first.",
                    "write before the copy is made, or stop using the copy first",
                )
                .secondary(*copied, "copied here");
                report.push((diag, span));
            }
            !shared
        });
    }
}

/// Whether `graph` is the body that declares `local`, not a closure in it.
fn declared_here(graph: &[Block], local: LocalId) -> bool {
    events(graph).any(|(_, event)| matches!(event, Event::Declare(other) if *other == local))
}

/// W4004 for a `clone` of a local whose value is not used again.
pub(super) fn redundant_clones(
    graph: &[Block],
    candidates: &Candidates,
    owned: impl Fn(LocalId) -> bool,
    report: &mut Vec<(Diag, Span)>,
) {
    for (from, event) in events(graph) {
        let Event::Use {
            place, expr, at, ..
        } = event
        else {
            continue;
        };
        if !candidates.cloned.contains(expr)
            || !place.path.is_empty()
            || !candidates.bound.contains(&place.root)
            || !declared_here(graph, place.root)
            || !owned(place.root)
            || used_after(graph, from, place.root)
        {
            continue;
        }
        let diag = warning(
            Code::W4004,
            *at,
            "this value is cloned and then not used again",
            "A value that is not used again can be moved.",
            "remove the `clone`",
        );
        report.push((diag, *at));
    }
}
