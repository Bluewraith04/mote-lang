//! The last rewrite: block order and edges that carry values.

use mote_ir::analysis::reverse_postorder;
use mote_ir::cleanup::compact;
use mote_ir::pass::{Pass, PassInfo};
use mote_ir::{Block, BlockId, Edge, Function, Level, Op};

/// Orders blocks with the cold ones last and splits every critical edge that
/// carries arguments.
pub struct Finalize;

impl Pass for Finalize {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "finalize",
            input: Level::L2,
            output: Level::L2,
        }
    }

    fn run(&self, f: &mut Function) {
        if !f.abi_lowered {
            mote_base::ice!("`{}` is finalized before its ABI is lowered", f.name);
        }
        split_critical_edges(f);
        reorder(f);
        compact(f);
    }
}

fn split_critical_edges(f: &mut Function) {
    let mut entering = vec![0usize; f.blocks.len()];
    for at in 0..f.blocks.len() {
        for target in f.successors(BlockId(at as u32)) {
            entering[target.index()] += 1;
        }
    }
    for at in 0..f.blocks.len() {
        let block = BlockId(at as u32);
        let Some(term) = f.blocks[at].term else {
            continue;
        };
        if f.successors(block).len() < 2 {
            continue;
        }
        let loc = f.inst(term).loc;
        let mut op = f.insts[term.index()].op.clone();
        for edge in op.edges_mut() {
            if edge.args.is_empty() || entering[edge.block.index()] < 2 {
                continue;
            }
            let new = f.new_block();
            f.blocks[new.index()].cold = f.blocks[edge.block.index()].cold;
            let args = std::mem::take(&mut edge.args);
            f.push(new, Op::Br(Edge::new(edge.block, args)), &[], loc);
            edge.block = new;
        }
        f.insts[term.index()].op = op;
    }
}

/// Reverse postorder, the blocks that are not cold first.
fn reorder(f: &mut Function) {
    let order = reverse_postorder(f);
    let (warm, cold): (Vec<BlockId>, Vec<BlockId>) = order
        .into_iter()
        .partition(|b| b.index() == 0 || !f.blocks[b.index()].cold);
    let order: Vec<BlockId> = warm.into_iter().chain(cold).collect();
    let mut position = vec![None; f.blocks.len()];
    for (new, old) in order.iter().enumerate() {
        position[old.index()] = Some(BlockId(new as u32));
    }
    let mut old: Vec<Option<Block>> = std::mem::take(&mut f.blocks)
        .into_iter()
        .map(Some)
        .collect();
    f.blocks = order
        .iter()
        .map(|b| {
            old[b.index()]
                .take()
                .unwrap_or_else(|| mote_base::ice!("a block is placed twice"))
        })
        .collect();
    for inst in &mut f.insts {
        for edge in inst.op.edges_mut() {
            if let Some(new) = position[edge.block.index()] {
                edge.block = new;
            }
        }
    }
}
