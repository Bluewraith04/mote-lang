//! Renumbering: drops blocks nothing enters and gives ids in program order.

use mote_base::{FxHashMap, FxHashSet};

use crate::analysis::reverse_postorder;
use crate::ir::{Address, BlockId, Function, GlobalId, Inst, InstId, LocId, Op, SlotId, ValueId};

/// Removes the blocks that cannot be reached and renumbers blocks,
/// instructions and values in program order, so that equal functions have
/// equal ids.
pub fn compact(f: &mut Function) {
    let mut reachable = vec![false; f.blocks.len()];
    for block in reverse_postorder(f) {
        reachable[block.index()] = true;
    }
    for (at, block) in f.blocks.iter().enumerate() {
        if reachable[at] && block.term.is_none() {
            mote_base::ice!("block b{at} of `{}` has no terminator", f.name);
        }
    }
    let mut block_map: Vec<Option<BlockId>> = vec![None; f.blocks.len()];
    let mut next = 0;
    for (at, &keep) in reachable.iter().enumerate() {
        if keep {
            block_map[at] = Some(BlockId(next));
            next += 1;
        }
    }
    let old_blocks = std::mem::take(&mut f.blocks);
    let old_insts = std::mem::take(&mut f.insts);
    let old_values = std::mem::take(&mut f.values);
    let mut value_map: Vec<Option<ValueId>> = vec![None; old_values.len()];
    let mut new_values = Vec::new();
    let mut define = |old: ValueId, value_map: &mut Vec<Option<ValueId>>| {
        let new = ValueId(new_values.len() as u32);
        new_values.push(old_values[old.index()]);
        value_map[old.index()] = Some(new);
        new
    };
    let mut new_blocks = Vec::new();
    let mut new_insts: Vec<Inst> = Vec::new();
    for (at, mut block) in old_blocks.into_iter().enumerate() {
        if !reachable[at] {
            continue;
        }
        for param in &mut block.params {
            *param = define(*param, &mut value_map);
        }
        let ids: Vec<InstId> = block.insts.iter().copied().chain(block.term).collect();
        let mut renumbered = Vec::new();
        for id in ids {
            let mut inst = old_insts[id.index()].clone();
            for result in &mut inst.results {
                *result = define(*result, &mut value_map);
            }
            new_insts.push(inst);
            renumbered.push(InstId(new_insts.len() as u32 - 1));
        }
        block.term = renumbered.pop();
        block.insts = renumbered;
        new_blocks.push(block);
    }
    for inst in &mut new_insts {
        inst.op.for_each_use_mut(|v| {
            *v = value_map[v.index()].unwrap_or_else(|| {
                mote_base::ice!(
                    "an operand of `{}` is defined in no reachable block",
                    f.name
                )
            });
        });
        for edge in inst.op.edges_mut() {
            edge.block = block_map[edge.block.index()].unwrap_or_else(|| {
                mote_base::ice!("a branch of `{}` leaves the reachable blocks", f.name)
            });
        }
    }
    f.blocks = new_blocks;
    f.insts = new_insts;
    f.values = new_values;
    renumber_tables(f);
}

/// Keeps the slots, globals and locations that instructions use, numbered by
/// first use.
fn renumber_tables(f: &mut Function) {
    let mut slots: Vec<Option<u32>> = vec![None; f.slots.len()];
    let mut globals: Vec<Option<u32>> = vec![None; f.globals.len()];
    let mut locs: Vec<Option<u32>> = vec![None; f.locs.len()];
    let (mut new_slots, mut new_globals, mut new_locs) = (Vec::new(), Vec::new(), Vec::new());
    for inst in &mut f.insts {
        match &mut inst.op {
            Op::Slot(id) => {
                let at = &mut slots[id.index()];
                let new = *at.get_or_insert_with(|| {
                    new_slots.push(f.slots[id.index()]);
                    new_slots.len() as u32 - 1
                });
                *id = SlotId(new);
            }
            Op::GlobalAddr(id) => {
                let at = &mut globals[id.index()];
                let new = *at.get_or_insert_with(|| {
                    new_globals.push(f.globals[id.index()].clone());
                    new_globals.len() as u32 - 1
                });
                *id = GlobalId(new);
            }
            _ => {}
        }
        if let Some(loc) = &mut inst.loc {
            let at = &mut locs[loc.index()];
            let new = *at.get_or_insert_with(|| {
                new_locs.push(f.locs[loc.index()]);
                new_locs.len() as u32 - 1
            });
            *loc = LocId(new);
        }
    }
    // A global keeps those its words address.
    let by_symbol: FxHashMap<&str, usize> = f
        .globals
        .iter()
        .enumerate()
        .map(|(at, global)| (global.symbol.as_str(), at))
        .collect();
    let mut kept: FxHashSet<String> = new_globals.iter().map(|g| g.symbol.clone()).collect();
    let mut at = 0;
    while at < new_globals.len() {
        let targets = new_globals[at].relocs.iter();
        let named: Vec<String> = targets
            .filter_map(|reloc| match &reloc.target {
                Address::Global(symbol) => Some(symbol.clone()),
                Address::Function(_) => None,
            })
            .collect();
        for symbol in named {
            if let Some(&found) = by_symbol.get(symbol.as_str())
                && kept.insert(symbol)
            {
                new_globals.push(f.globals[found].clone());
            }
        }
        at += 1;
    }
    f.slots = new_slots;
    f.globals = new_globals;
    f.locs = new_locs;
}
