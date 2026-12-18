//! The record of what the engine did, for tests and explanations.

use crate::query::Revision;

/// Why a query was computed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cause {
    /// It had no result.
    New,
    /// This dependency changed; the first of them in read order.
    Changed { query: &'static str, key: String },
    /// Its value had been dropped to bound memory.
    Evicted,
    /// It takes part in a cycle.
    Cycle,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EventKind {
    /// The function ran; `changed` is false when it gave an equal value.
    Computed { cause: Cause, changed: bool },
    /// The result was found up to date without running the function.
    Verified,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub revision: Revision,
    pub query: &'static str,
    pub key: String,
    pub kind: EventKind,
}

/// The chain of causes of the last computation of `query(key)`.
pub(crate) fn explain(events: &[Event], query: &str, key: &str) -> Vec<String> {
    let find = |query: &str, key: &str, revision: Option<Revision>| {
        events.iter().rev().find(|e| {
            e.query == query
                && e.key == key
                && revision.is_none_or(|r| e.revision == r)
                && matches!(e.kind, EventKind::Computed { .. })
        })
    };
    let mut lines = Vec::new();
    let mut next = find(query, key, None);
    while let Some(event) = next {
        let EventKind::Computed { cause, .. } = &event.kind else {
            break;
        };
        let name = format!("{}({})", event.query, event.key);
        next = None;
        match cause {
            Cause::New => lines.push(format!("{name} had no result")),
            Cause::Evicted => lines.push(format!("{name} had dropped its value")),
            Cause::Cycle => lines.push(format!("{name} takes part in a cycle")),
            Cause::Changed { query, key } => {
                lines.push(format!("{name} ran because {query}({key}) changed"));
                next = find(query, key, Some(event.revision));
            }
        }
        // A cycle can name a query twice.
        if lines.len() > events.len() {
            break;
        }
    }
    lines
}
