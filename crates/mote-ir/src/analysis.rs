//! Control flow analyses: order, dominators and reducibility.

use crate::ir::{BlockId, Function};

/// The blocks reachable from the entry in reverse postorder.
pub fn reverse_postorder(f: &Function) -> Vec<BlockId> {
    if f.blocks.is_empty() {
        return Vec::new();
    }
    let mut seen = vec![false; f.blocks.len()];
    let mut order = Vec::new();
    // Each frame is a block and how many of its successors were visited.
    let mut stack: Vec<(BlockId, Vec<BlockId>, usize)> = Vec::new();
    seen[0] = true;
    stack.push((BlockId(0), f.successors(BlockId(0)), 0));
    while let Some((block, succs, next)) = stack.last_mut() {
        if let Some(&target) = succs.get(*next) {
            *next += 1;
            if target.index() < seen.len() && !seen[target.index()] {
                seen[target.index()] = true;
                let successors = f.successors(target);
                stack.push((target, successors, 0));
            }
        } else {
            order.push(*block);
            stack.pop();
        }
    }
    order.reverse();
    order
}

/// Immediate dominators of the reachable blocks.
pub struct Dominators {
    idom: Vec<Option<BlockId>>,
    rpo_index: Vec<Option<u32>>,
    rpo: Vec<BlockId>,
}

impl Dominators {
    /// The Cooper, Harvey and Kennedy iteration over reverse postorder.
    pub fn compute(f: &Function) -> Dominators {
        let rpo = reverse_postorder(f);
        let mut rpo_index = vec![None; f.blocks.len()];
        for (at, block) in rpo.iter().enumerate() {
            rpo_index[block.index()] = Some(at as u32);
        }
        let preds = f.predecessors();
        let mut idom: Vec<Option<BlockId>> = vec![None; f.blocks.len()];
        if let Some(&entry) = rpo.first() {
            idom[entry.index()] = Some(entry);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &block in rpo.iter().skip(1) {
                let mut new: Option<BlockId> = None;
                for &pred in &preds[block.index()] {
                    if idom[pred.index()].is_none() {
                        continue;
                    }
                    new = Some(match new {
                        None => pred,
                        Some(current) => intersect(&idom, &rpo_index, pred, current),
                    });
                }
                if new != idom[block.index()] {
                    idom[block.index()] = new;
                    changed = true;
                }
            }
        }
        Dominators {
            idom,
            rpo_index,
            rpo,
        }
    }

    pub fn reachable(&self, block: BlockId) -> bool {
        self.rpo_index[block.index()].is_some()
    }

    /// The reachable blocks in reverse postorder.
    pub fn order(&self) -> &[BlockId] {
        &self.rpo
    }

    pub fn rpo_index(&self, block: BlockId) -> Option<u32> {
        self.rpo_index[block.index()]
    }

    pub fn idom(&self, block: BlockId) -> Option<BlockId> {
        self.idom[block.index()]
    }

    /// Whether every path from the entry to `b` passes through `a`.
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        if !self.reachable(a) || !self.reachable(b) {
            return false;
        }
        let mut at = b;
        loop {
            if at == a {
                return true;
            }
            match self.idom[at.index()] {
                Some(up) if up != at => at = up,
                _ => return false,
            }
        }
    }
}

fn intersect(
    idom: &[Option<BlockId>],
    rpo_index: &[Option<u32>],
    mut a: BlockId,
    mut b: BlockId,
) -> BlockId {
    let index = |block: BlockId| rpo_index[block.index()].unwrap_or(u32::MAX);
    while a != b {
        while index(a) > index(b) {
            a = idom[a.index()].unwrap_or(a);
        }
        while index(b) > index(a) {
            b = idom[b.index()].unwrap_or(b);
        }
    }
    a
}

/// An edge that enters a cycle other than through its header, if there is one.
///
/// A graph is reducible when the target of every retreating edge dominates
/// its source.
pub fn irreducible_edge(f: &Function, dom: &Dominators) -> Option<(BlockId, BlockId)> {
    for &block in dom.order() {
        for target in f.successors(block) {
            let (Some(from), Some(to)) = (dom.rpo_index(block), dom.rpo_index(target)) else {
                continue;
            };
            if to <= from && !dom.dominates(target, block) {
                return Some((block, target));
            }
        }
    }
    None
}
