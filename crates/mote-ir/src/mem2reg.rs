//! Promotes stack slots that only hold one value at a time to values.

use std::collections::BTreeMap;

use crate::analysis::Dominators;
use crate::builder::simplify_params;
use crate::cleanup::compact;
use crate::ir::{BlockId, Function, InstId, Level, Op, Type, ValueId};
use crate::pass::{Pass, PassInfo};

/// A slot whose address is only loaded from and stored to, with a store
/// before every load, becomes values and block parameters.
pub struct Mem2Reg;

impl Pass for Mem2Reg {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "mem2reg",
            input: Level::L1,
            output: Level::L1,
        }
    }

    fn run(&self, f: &mut Function) {
        let slots: Vec<ValueId> = f
            .blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter_map(|&id| {
                let inst = f.inst(id);
                matches!(inst.op, Op::Slot(_)).then(|| inst.results[0])
            })
            .collect();
        let mut changed = false;
        for address in slots {
            changed |= promote(f, address);
        }
        if changed {
            simplify_params(f);
            compact(f);
        }
    }
}

/// Stands for an argument that is set when its block is sealed.
const PENDING: ValueId = ValueId(u32::MAX);

struct Promotion {
    ty: Type,
    loads: Vec<InstId>,
    stores: Vec<InstId>,
}

/// What the uses of `address` allow, `None` if the slot cannot be promoted.
fn analyze(f: &Function, address: ValueId) -> Option<Promotion> {
    let mut found = Promotion {
        ty: Type::I1,
        loads: Vec::new(),
        stores: Vec::new(),
    };
    let mut typed = false;
    let mut total = 0;
    let mut matched = 0;
    for block in &f.blocks {
        for id in block.insts.iter().copied().chain(block.term) {
            let inst = f.inst(id);
            inst.op.for_each_use(|v| total += usize::from(v == address));
            let (access, ty) = match &inst.op {
                Op::Load { ptr, .. } | Op::LoadAgg { ptr } if *ptr == address => {
                    found.loads.push(id);
                    (true, f.ty(inst.results[0]))
                }
                Op::Store { value, ptr, .. } | Op::StoreAgg { value, ptr }
                    if *ptr == address && *value != address =>
                {
                    found.stores.push(id);
                    (true, f.ty(*value))
                }
                _ => (false, Type::I1),
            };
            if access {
                matched += 1;
                if typed && found.ty != ty {
                    return None;
                }
                found.ty = ty;
                typed = true;
            }
        }
    }
    (typed && total == matched).then_some(found)
}

fn promote(f: &mut Function, address: ValueId) -> bool {
    let Some(found) = analyze(f, address) else {
        return false;
    };
    let is_store = |id: InstId| found.stores.contains(&id);
    let blocks = f.blocks.len();
    // A store must come before every load.
    let dom = Dominators::compute(f);
    let mut stores_in = vec![false; blocks];
    for (at, block) in f.blocks.iter().enumerate() {
        stores_in[at] = block.insts.iter().any(|&id| is_store(id));
    }
    let preds = f.predecessors();
    let mut assigned_out = vec![true; blocks];
    assigned_out[0] = stores_in[0];
    let mut changed = true;
    while changed {
        changed = false;
        for &block in dom.order().iter().skip(1) {
            let at = block.index();
            let reaches =
                !preds[at].is_empty() && preds[at].iter().all(|p| assigned_out[p.index()]);
            let out = reaches || stores_in[at];
            if out != assigned_out[at] {
                assigned_out[at] = out;
                changed = true;
            }
        }
    }
    for (at, block) in f.blocks.iter().enumerate() {
        let mut assigned =
            at != 0 && !preds[at].is_empty() && preds[at].iter().all(|p| assigned_out[p.index()]);
        for &id in &block.insts {
            if is_store(id) {
                assigned = true;
            } else if found.loads.contains(&id) && !assigned {
                return false;
            }
        }
    }
    let mut unique_preds: Vec<Vec<BlockId>> = preds;
    for list in &mut unique_preds {
        list.sort();
        list.dedup();
    }
    let mut state = State {
        ty: found.ty,
        preds: unique_preds,
        last_store: vec![None; blocks],
        start: vec![None; blocks],
    };
    for (at, block) in f.blocks.iter().enumerate() {
        for &id in &block.insts {
            if is_store(id)
                && let Op::Store { value, .. } | Op::StoreAgg { value, .. } = &f.inst(id).op
            {
                state.last_store[at] = Some(*value);
            }
        }
    }
    let mut replacements: BTreeMap<ValueId, ValueId> = BTreeMap::new();
    let mut removed: Vec<InstId> = Vec::new();
    for at in 0..blocks {
        let block = BlockId(at as u32);
        let mut current: Option<ValueId> = None;
        let ids = f.blocks[at].insts.clone();
        for id in ids {
            if is_store(id) {
                if let Op::Store { value, .. } | Op::StoreAgg { value, .. } = &f.inst(id).op {
                    current = Some(*value);
                }
                removed.push(id);
            } else if found.loads.contains(&id) {
                let value = match current {
                    Some(v) => v,
                    None => state.start_def(f, block),
                };
                replacements.insert(f.inst(id).results[0], value);
                removed.push(id);
            }
        }
    }
    // The slot instruction goes with the last use of its address.
    let slot_inst = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter().copied())
        .find(|&id| f.inst(id).results.first() == Some(&address));
    removed.extend(slot_inst);
    for block in &mut f.blocks {
        block.insts.retain(|id| !removed.contains(id));
    }
    let resolve = |mut v: ValueId| {
        while let Some(&next) = replacements.get(&v) {
            v = next;
        }
        v
    };
    f.replace_uses(resolve);
    true
}

struct State {
    ty: Type,
    /// Each block's predecessors, once.
    preds: Vec<Vec<BlockId>>,
    /// The value of the last store in each block.
    last_store: Vec<Option<ValueId>>,
    /// The memoized value at the start of each block.
    start: Vec<Option<ValueId>>,
}

impl State {
    fn end_def(&mut self, f: &mut Function, block: BlockId) -> ValueId {
        match self.last_store[block.index()] {
            Some(v) => v,
            None => self.start_def(f, block),
        }
    }

    fn start_def(&mut self, f: &mut Function, block: BlockId) -> ValueId {
        if let Some(v) = self.start[block.index()] {
            return v;
        }
        let preds = self.preds[block.index()].clone();
        if let [only] = preds.as_slice() {
            let v = self.end_def(f, *only);
            self.start[block.index()] = Some(v);
            return v;
        }
        let param = f.add_param(block, self.ty);
        let at = f.blocks[block.index()].params.len() - 1;
        self.start[block.index()] = Some(param);
        for &pred in &preds {
            set_args(f, pred, block, at, PENDING, true);
        }
        for &pred in &preds {
            let v = self.end_def(f, pred);
            set_args(f, pred, block, at, v, false);
        }
        param
    }
}

/// Appends (`push`) or sets the argument at `at` on every edge of `pred` to
/// `target`.
fn set_args(
    f: &mut Function,
    pred: BlockId,
    target: BlockId,
    at: usize,
    value: ValueId,
    push: bool,
) {
    let Some(term) = f.blocks[pred.index()].term else {
        return;
    };
    for edge in f.insts[term.index()].op.edges_mut() {
        if edge.block == target {
            if push {
                edge.args.push(value);
            } else {
                edge.args[at] = value;
            }
        }
    }
}
