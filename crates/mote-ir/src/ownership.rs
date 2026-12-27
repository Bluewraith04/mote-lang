//! The pass that makes ownership explicit.
//!
//! A cell stands for a local, or a part of one, that may be moved away. At
//! level L0 a `drop_value` names the cells it depends on; the pass removes it
//! where a cell holds nothing, keeps it where all hold their value, and tests
//! a flag where that differs from path to path.

use mote_base::FxHashMap;

use crate::analysis::reverse_postorder;
use crate::cleanup::compact;
use crate::ir::{BinOp, BlockId, Edge, Function, Inst, InstId, IntPred, Level, Op, Type, ValueId};
use crate::pass::{Pass, PassInfo};

/// A cell may hold its value.
const HELD: u8 = 1;
/// A cell may hold nothing.
const GONE: u8 = 2;

/// What each cell may hold at one point.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct State(Vec<u8>);

impl State {
    pub(crate) fn may_hold(&self, cell: u32) -> bool {
        self.0.get(cell as usize).is_some_and(|c| c & HELD != 0)
    }

    pub(crate) fn first_held(&self) -> Option<u32> {
        let at = self.0.iter().position(|c| c & HELD != 0);
        at.map(|at| at as u32)
    }

    pub(crate) fn step(&mut self, op: &Op) {
        if let Op::Own { cell, owned } = *op {
            self.0[cell as usize] = if owned { HELD } else { GONE };
        }
    }

    /// Adds what may hold on another path; whether that changed anything.
    fn join(&mut self, other: &State) -> bool {
        let mut changed = false;
        for (mine, &theirs) in self.0.iter_mut().zip(&other.0) {
            changed |= *mine | theirs != *mine;
            *mine |= theirs;
        }
        changed
    }
}

/// The state of the cells on entry to each block that can be reached.
pub(crate) struct Cells {
    pub(crate) entries: Vec<Option<State>>,
}

impl Cells {
    pub(crate) fn of(f: &Function) -> Cells {
        let count = f.insts.iter().filter_map(|inst| match inst.op {
            Op::Own { cell, .. } => Some(cell as usize + 1),
            _ => None,
        });
        let count = count.max().unwrap_or(0);
        let mut entries: Vec<Option<State>> = vec![None; f.blocks.len()];
        if count == 0 {
            return Cells { entries };
        }
        entries[0] = Some(State(vec![GONE; count]));
        let order = reverse_postorder(f);
        let mut changed = true;
        while changed {
            changed = false;
            for &block in &order {
                let Some(mut state) = entries[block.index()].clone() else {
                    continue;
                };
                for id in f.block_insts(block) {
                    state.step(&f.inst(id).op);
                }
                for next in f.successors(block) {
                    match &mut entries[next.index()] {
                        Some(entry) => changed |= entry.join(&state),
                        entry => {
                            *entry = Some(state.clone());
                            changed = true;
                        }
                    }
                }
            }
        }
        Cells { entries }
    }
}

/// Moves a function from L0 to L1.
pub struct InsertOwnership;

impl Pass for InsertOwnership {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "insert_ownership",
            input: Level::L0,
            output: Level::L1,
        }
    }

    fn run(&self, f: &mut Function) {
        let cells = Cells::of(f);
        if cells.entries.iter().all(Option::is_none) {
            return;
        }
        let flags = flags(f, &cells);
        for (at, entry) in cells.entries.into_iter().enumerate() {
            if let Some(state) = entry {
                rewrite(f, BlockId(at as u32), state, &flags);
            }
        }
        compact(f);
    }
}

/// A flag, the address of a byte, for each cell that some drop has to test.
fn flags(f: &mut Function, cells: &Cells) -> FxHashMap<u32, ValueId> {
    let mut tested = Vec::new();
    for (at, entry) in cells.entries.iter().enumerate() {
        let Some(mut state) = entry.clone() else {
            continue;
        };
        for id in f.block_insts(BlockId(at as u32)) {
            let op = &f.inst(id).op;
            if let Op::DropValue { cells, .. } = op
                && cells.iter().all(|&c| state.may_hold(c))
            {
                let varies = cells.iter().filter(|&&c| state.0[c as usize] & GONE != 0);
                tested.extend(varies.copied());
            }
            state.step(op);
        }
    }
    tested.sort_unstable();
    tested.dedup();
    // Each flag starts clear, so that every path to a test has set it.
    let mut first = Vec::new();
    let mut found = FxHashMap::default();
    for cell in tested {
        let slot = f.new_slot(1, 1);
        let address = emit(f, &mut first, Op::Slot(slot), Some(Type::Ptr));
        store(f, &mut first, address, false);
        found.insert(cell, address);
    }
    f.blocks[0].insts.splice(0..0, first);
    found
}

/// Makes an instruction at the end of `into`, and gives its result.
fn emit(f: &mut Function, into: &mut Vec<InstId>, op: Op, result: Option<Type>) -> ValueId {
    let results: Vec<ValueId> = result.into_iter().map(|t| f.new_value(t)).collect();
    let value = results.first().copied().unwrap_or(ValueId(0));
    f.insts.push(Inst {
        op,
        results,
        loc: None,
    });
    into.push(InstId(f.insts.len() as u32 - 1));
    value
}

fn store(f: &mut Function, into: &mut Vec<InstId>, flag: ValueId, set: bool) {
    let value = emit(f, into, Op::Iconst(u128::from(set)), Some(Type::I8));
    let op = Op::Store {
        value,
        ptr: flag,
        align: 1,
    };
    emit(f, into, op, None);
}

/// Replaces the markers of one block, splitting it around each tested drop.
fn rewrite(f: &mut Function, block: BlockId, mut state: State, flags: &FxHashMap<u32, ValueId>) {
    let old = std::mem::take(&mut f.blocks[block.index()].insts);
    let term = f.blocks[block.index()].term.take();
    let cold = f.blocks[block.index()].cold;
    let mut here = block;
    let mut kept = Vec::new();
    for id in old {
        let op = f.inst(id).op.clone();
        match op {
            Op::Own { cell, owned } => {
                if let Some(&flag) = flags.get(&cell) {
                    store(f, &mut kept, flag, owned);
                }
            }
            Op::DropValue { ptr, glue, cells } => {
                if !cells.iter().all(|&c| state.may_hold(c)) {
                    continue;
                }
                let mut test = None;
                for &cell in &cells {
                    if state.0[cell as usize] & GONE == 0 {
                        continue;
                    }
                    let load = Op::Load {
                        ptr: flags[&cell],
                        align: 1,
                    };
                    let held = emit(f, &mut kept, load, Some(Type::I8));
                    let zero = emit(f, &mut kept, Op::Iconst(0), Some(Type::I8));
                    let set = Op::ICmp(IntPred::Ne, held, zero);
                    let set = emit(f, &mut kept, set, Some(Type::I1));
                    test = Some(match test {
                        Some(before) => {
                            let both = Op::Binary(BinOp::And, before, set);
                            emit(f, &mut kept, both, Some(Type::I1))
                        }
                        None => set,
                    });
                }
                f.insts[id.index()].op = Op::DropValue {
                    ptr,
                    glue,
                    cells: Vec::new(),
                };
                let Some(cond) = test else {
                    kept.push(id);
                    continue;
                };
                let run = f.new_block();
                let done = f.new_block();
                let split = Op::CondBr {
                    cond,
                    then: Edge::new(run, Vec::new()),
                    other: Edge::new(done, Vec::new()),
                };
                f.blocks[run.index()].cold = cold;
                f.blocks[done.index()].cold = cold;
                f.blocks[here.index()].insts = std::mem::take(&mut kept);
                f.push(here, split, &[], None);
                f.blocks[run.index()].insts.push(id);
                f.push(run, Op::Br(Edge::new(done, Vec::new())), &[], None);
                here = done;
            }
            _ => kept.push(id),
        }
        state.step(&f.inst(id).op);
    }
    f.blocks[here.index()].insts = kept;
    f.blocks[here.index()].term = term;
}
