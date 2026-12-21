//! Appends instructions to a function without placing them in a block.

use mote_ir::{Function, Inst, InstId, LocId, Op, Type, ValueId};

/// Instructions of one block, in order, under construction.
pub(crate) struct Emit {
    pub ids: Vec<InstId>,
    pub loc: Option<LocId>,
}

impl Emit {
    pub fn new() -> Emit {
        Emit {
            ids: Vec::new(),
            loc: None,
        }
    }

    /// Adds an instruction with a result of each type.
    pub fn op(&mut self, f: &mut Function, op: Op, tys: &[Type]) -> Vec<ValueId> {
        let results: Vec<ValueId> = tys.iter().map(|&t| f.new_value(t)).collect();
        self.inst(f, op, results.clone());
        results
    }

    /// Adds an instruction that defines the given values.
    pub fn inst(&mut self, f: &mut Function, op: Op, results: Vec<ValueId>) -> InstId {
        f.insts.push(Inst {
            op,
            results,
            loc: self.loc,
        });
        let id = InstId(f.insts.len() as u32 - 1);
        self.ids.push(id);
        id
    }

    /// Adds an instruction with one result.
    pub fn one(&mut self, f: &mut Function, op: Op, ty: Type) -> ValueId {
        self.op(f, op, &[ty])[0]
    }

    /// An integer or pointer constant of a type.
    pub fn zero(&mut self, f: &mut Function, ty: Type) -> ValueId {
        let op = match ty {
            Type::Ptr => Op::Null,
            Type::F32 | Type::F64 => Op::Fconst(0),
            _ => Op::Iconst(0),
        };
        self.one(f, op, ty)
    }

    /// Makes the last instruction the terminator of `block` and stores the
    /// rest as its body.
    pub fn finish(self, f: &mut Function, block: mote_ir::BlockId) {
        let mut ids = self.ids;
        let term = ids.pop();
        let block = &mut f.blocks[block.index()];
        block.insts = ids;
        block.term = term;
    }
}
