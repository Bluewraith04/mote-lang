//! A random query graph and a model that evaluates it from scratch.

// Each test binary uses its own part.
#![allow(dead_code)]

use std::sync::Arc;

use mote_base::{Code, Diag, FileId, Span};
use mote_db::{Cx, Participant, input, query};

/// What one node adds and reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Def {
    pub base: u32,
    pub reads: Vec<u32>,
}

impl mote_base::StableHash for Def {
    fn stable_hash(&self, hasher: &mut mote_base::StableHasher) {
        self.base.stable_hash(hasher);
        self.reads.stable_hash(hasher);
    }
}

input! {
    pub struct Node as fn def(u32) -> Arc<Def>
}

query! {
    /// The base of a node plus what it reads, kept small so that values repeat.
    pub struct Value as fn value(cx, node: u32) -> u32, recover = recovered {
        let Some(def) = def(cx, node) else {
            return 0;
        };
        if def.base % 3 == 0 {
            warn(cx, node, def.base);
        }
        let reads = def.reads.iter().map(|&read| value(cx, read));
        (def.base + reads.sum::<u32>()) % 7
    }
}

/// The members of a cycle give the value; the first of them reports it.
fn recovered(cx: &Cx<'_>, node: u32, cycle: &[Participant]) -> u32 {
    let mut members: Vec<u32> = cycle.iter().filter_map(|p| p.key::<Value>()).collect();
    members.sort_unstable();
    if members.len() > 1 && members[0] == node {
        warn(cx, node, 1000);
    }
    100 + node
}

pub fn warn(cx: &Cx<'_>, node: u32, detail: u32) {
    let at = Span::new(FileId::from_u32(0), node, node + 1);
    cx.diags(|sink| {
        Diag::warning(Code::W1002, format!("node {node}: {detail}"))
            .primary(at, "here")
            .rule("a test rule")
            .help("a test help")
            .emit_warning(sink);
    });
}

/// Whether each of `from` reaches each node by one or more reads.
fn reaches(defs: &[Option<Def>]) -> Vec<Vec<bool>> {
    let count = defs.len();
    let mut table = vec![vec![false; count]; count];
    for (from, row) in table.iter_mut().enumerate() {
        let mut pending = vec![from];
        while let Some(at) = pending.pop() {
            for &to in defs[at].iter().flat_map(|def| &def.reads) {
                if !row[to as usize] {
                    row[to as usize] = true;
                    pending.push(to as usize);
                }
            }
        }
    }
    table
}

/// The value of every node, computed with no memory.
pub fn model(defs: &[Option<Def>]) -> Vec<u32> {
    let reaches = reaches(defs);
    let mut values = vec![None; defs.len()];
    (0..defs.len())
        .map(|node| evaluate(defs, &reaches, &mut values, node))
        .collect()
}

fn evaluate(
    defs: &[Option<Def>],
    reaches: &[Vec<bool>],
    values: &mut [Option<u32>],
    node: usize,
) -> u32 {
    if let Some(value) = values[node] {
        return value;
    }
    let value = if reaches[node][node] {
        100 + node as u32
    } else {
        match &defs[node] {
            None => 0,
            Some(def) => {
                let reads = def.reads.iter();
                let sum: u32 = reads
                    .map(|&r| evaluate(defs, reaches, values, r as usize))
                    .sum();
                (def.base + sum) % 7
            }
        }
    };
    values[node] = Some(value);
    value
}

/// A small fixed-seed generator.
pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, bound: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % u64::from(bound)) as u32
    }

    /// A definition reading below `node`, or anywhere if `cycles`.
    pub fn def(&mut self, node: u32, count: u32, cycles: bool) -> Def {
        let bound = if cycles { count } else { node };
        let reads = if bound == 0 { 0 } else { self.below(4) };
        Def {
            base: self.below(12),
            reads: (0..reads).map(|_| self.below(bound)).collect(),
        }
    }
}
