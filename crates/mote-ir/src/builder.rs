//! Builds a function block by block, with variables resolved to block
//! parameters as the blocks are sealed.

use std::collections::BTreeMap;

use crate::cleanup::compact;
use crate::ir::{BlockId, Edge, Function, IntPred, Op, Type, ValueId};

/// A mutable name for a value; each assignment makes a new value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Variable(pub u32);

/// Stands for an argument that the sealing of a block fills in.
const PENDING: ValueId = ValueId(u32::MAX);

pub struct Builder {
    pub f: Function,
    current: Option<BlockId>,
    sealed: Vec<bool>,
    preds: Vec<Vec<BlockId>>,
    /// The parameters that stand for variables: their variable by value.
    param_vars: BTreeMap<ValueId, Variable>,
    defs: Vec<BTreeMap<Variable, ValueId>>,
    var_types: Vec<Type>,
    incomplete: Vec<Vec<(Variable, ValueId)>>,
    aliases: BTreeMap<ValueId, ValueId>,
}

impl Builder {
    pub fn new(f: Function) -> Builder {
        Builder {
            f,
            current: None,
            sealed: Vec::new(),
            preds: Vec::new(),
            param_vars: BTreeMap::new(),
            defs: Vec::new(),
            var_types: Vec::new(),
            incomplete: Vec::new(),
            aliases: BTreeMap::new(),
        }
    }

    pub fn create_block(&mut self) -> BlockId {
        self.sealed.push(false);
        self.preds.push(Vec::new());
        self.defs.push(BTreeMap::new());
        self.incomplete.push(Vec::new());
        self.f.new_block()
    }

    /// Where instructions go; `None` after a terminator.
    pub fn current(&self) -> Option<BlockId> {
        self.current
    }

    pub fn switch_to(&mut self, block: BlockId) {
        self.current = Some(block);
    }

    /// Whether any branch enters the block.
    pub fn has_preds(&self, block: BlockId) -> bool {
        !self.preds[block.index()].is_empty()
    }

    pub fn declare_var(&mut self, ty: Type) -> Variable {
        self.var_types.push(ty);
        Variable(self.var_types.len() as u32 - 1)
    }

    pub fn def_var(&mut self, var: Variable, value: ValueId) {
        let Some(block) = self.current else {
            mote_base::ice!("a variable was assigned where no code is emitted");
        };
        self.defs[block.index()].insert(var, value);
    }

    pub fn use_var(&mut self, var: Variable) -> ValueId {
        let Some(block) = self.current else {
            mote_base::ice!("a variable was read where no code is emitted");
        };
        self.read(var, block)
    }

    /// Declares that no more branches enter `block`.
    pub fn seal(&mut self, block: BlockId) {
        if self.sealed[block.index()] {
            return;
        }
        self.sealed[block.index()] = true;
        for (var, param) in std::mem::take(&mut self.incomplete[block.index()]) {
            self.fill(var, block, param);
        }
    }

    fn resolve(&self, mut value: ValueId) -> ValueId {
        while let Some(&next) = self.aliases.get(&value) {
            value = next;
        }
        value
    }

    fn read(&mut self, var: Variable, block: BlockId) -> ValueId {
        let mut chain = Vec::new();
        let mut at = block;
        let value = loop {
            if let Some(&value) = self.defs[at.index()].get(&var) {
                break self.resolve(value);
            }
            if self.sealed[at.index()] && self.preds[at.index()].len() == 1 {
                chain.push(at);
                at = self.preds[at.index()][0];
                continue;
            }
            break self.read_with_param(var, at);
        };
        for link in chain {
            self.defs[link.index()].insert(var, value);
        }
        value
    }

    fn read_with_param(&mut self, var: Variable, block: BlockId) -> ValueId {
        if self.sealed[block.index()] && self.preds[block.index()].is_empty() {
            mote_base::ice!(
                "a variable is read before it is assigned in `{}`",
                self.f.name
            );
        }
        let param = self.add_var_param(var, block);
        self.defs[block.index()].insert(var, param);
        if !self.sealed[block.index()] {
            self.incomplete[block.index()].push((var, param));
            return param;
        }
        self.fill(var, block, param);
        self.resolve(param)
    }

    /// A parameter for `var`, with a pending argument on every edge in.
    fn add_var_param(&mut self, var: Variable, block: BlockId) -> ValueId {
        let ty = self.var_types[var.0 as usize];
        let param = self.f.add_param(block, ty);
        self.param_vars.insert(param, var);
        for pred in self.preds[block.index()].clone() {
            let Some(term) = self.f.blocks[pred.index()].term else {
                continue;
            };
            for edge in self.f.insts[term.index()].op.edges_mut() {
                if edge.block == block {
                    edge.args.push(PENDING);
                }
            }
        }
        param
    }

    /// Reads `var` at the end of each predecessor into the argument of `param`.
    fn fill(&mut self, var: Variable, block: BlockId, param: ValueId) {
        let at = self.f.blocks[block.index()]
            .params
            .iter()
            .position(|&p| p == param)
            .unwrap_or(0);
        for pred in self.preds[block.index()].clone() {
            let value = self.read(var, pred);
            let Some(term) = self.f.blocks[pred.index()].term else {
                continue;
            };
            for edge in self.f.insts[term.index()].op.edges_mut() {
                if edge.block == block {
                    edge.args[at] = value;
                }
            }
        }
        self.try_trivial(block, param);
    }

    /// Replaces a parameter whose arguments are one other value.
    fn try_trivial(&mut self, block: BlockId, param: ValueId) {
        let at = self.f.blocks[block.index()]
            .params
            .iter()
            .position(|&p| p == param)
            .unwrap_or(0);
        let mut same: Option<ValueId> = None;
        for &pred in &self.preds[block.index()] {
            let Some(term) = self.f.blocks[pred.index()].term else {
                continue;
            };
            for edge in self.f.insts[term.index()].op.edges() {
                if edge.block != block {
                    continue;
                }
                let arg = self.resolve(edge.args[at]);
                if arg == param || Some(arg) == same {
                    continue;
                }
                if same.is_some() || arg == PENDING {
                    return;
                }
                same = Some(arg);
            }
        }
        if let Some(value) = same {
            self.aliases.insert(param, value);
        }
    }

    /// Adds an instruction to the current block.
    pub fn emit(
        &mut self,
        op: Op,
        results: &[Type],
        loc: Option<crate::ir::LocId>,
    ) -> Vec<ValueId> {
        let Some(block) = self.current else {
            mote_base::ice!("an instruction was emitted where no code is reachable");
        };
        let mut op = op;
        if op.is_terminator() {
            for edge in op.edges_mut() {
                let target = edge.block;
                let wanted = self.f.blocks[target.index()].params.len();
                while edge.args.len() < wanted {
                    edge.args.push(PENDING);
                }
                if !self.preds[target.index()].contains(&block) {
                    self.preds[target.index()].push(block);
                }
            }
            self.current = None;
        }
        self.f.push(block, op, results, loc)
    }

    pub fn emit1(&mut self, op: Op, result: Type, loc: Option<crate::ir::LocId>) -> ValueId {
        self.emit(op, &[result], loc)[0]
    }

    pub fn iconst(&mut self, ty: Type, value: u128) -> ValueId {
        let bits = ty.bits().unwrap_or(128);
        let value = if bits < 128 {
            value & ((1u128 << bits) - 1)
        } else {
            value
        };
        self.emit1(Op::Iconst(value), ty, None)
    }

    pub fn icmp(&mut self, pred: IntPred, a: ValueId, b: ValueId) -> ValueId {
        self.emit1(Op::ICmp(pred, a, b), Type::I1, None)
    }

    pub fn br(&mut self, block: BlockId, args: &[ValueId]) {
        self.emit(Op::Br(Edge::new(block, args.to_vec())), &[], None);
    }

    pub fn cond_br(&mut self, cond: ValueId, then: BlockId, other: BlockId) {
        let op = Op::CondBr {
            cond,
            then: Edge::new(then, Vec::new()),
            other: Edge::new(other, Vec::new()),
        };
        self.emit(op, &[], None);
    }

    pub fn ty(&self, value: ValueId) -> Type {
        self.f.ty(value)
    }

    /// Finishes the function: seals what is open, removes the parameters
    /// that stand for one value and the blocks nothing enters.
    pub fn finish(mut self) -> Function {
        for at in 0..self.sealed.len() {
            self.seal(BlockId(at as u32));
        }
        let aliases = self.aliases;
        let mut f = self.f;
        f.replace_uses(|v| {
            let mut v = v;
            while let Some(&next) = aliases.get(&v) {
                v = next;
            }
            v
        });
        remove_aliased_params(&mut f, &aliases);
        compact(&mut f);
        simplify_params(&mut f);
        f
    }
}

/// Drops the parameters in `aliases` and the arguments for them.
fn remove_aliased_params(f: &mut Function, aliases: &BTreeMap<ValueId, ValueId>) {
    let mut keep: Vec<Vec<bool>> = Vec::new();
    for block in &mut f.blocks {
        let flags: Vec<bool> = block
            .params
            .iter()
            .map(|p| !aliases.contains_key(p))
            .collect();
        let mut at = 0;
        block.params.retain(|_| {
            at += 1;
            flags[at - 1]
        });
        keep.push(flags);
    }
    for inst in &mut f.insts {
        for edge in inst.op.edges_mut() {
            let flags = &keep[edge.block.index()];
            let mut at = 0;
            edge.args.retain(|_| {
                at += 1;
                flags.get(at - 1).copied().unwrap_or(true)
            });
        }
    }
}

/// Removes block parameters that every edge feeds the same value, until none
/// is left.
pub fn simplify_params(f: &mut Function) {
    loop {
        let mut aliases: BTreeMap<ValueId, ValueId> = BTreeMap::new();
        let preds = f.predecessors();
        for (at, block) in f.blocks.iter().enumerate().skip(1) {
            for (index, &param) in block.params.iter().enumerate() {
                let mut same: Option<ValueId> = None;
                let mut trivial = true;
                for &pred in &preds[at] {
                    let Some(term) = f.blocks[pred.index()].term else {
                        continue;
                    };
                    for edge in f.insts[term.index()].op.edges() {
                        if edge.block.index() != at {
                            continue;
                        }
                        let arg = edge.args[index];
                        if arg == param || Some(arg) == same {
                            continue;
                        }
                        if same.is_some() {
                            trivial = false;
                        }
                        same = Some(arg);
                    }
                }
                if let (true, Some(value)) = (trivial, same) {
                    aliases.insert(param, value);
                    // One at a time: the value may itself be a parameter that
                    // goes away in this round.
                    break;
                }
            }
            if !aliases.is_empty() {
                break;
            }
        }
        if aliases.is_empty() {
            return;
        }
        f.replace_uses(|v| aliases.get(&v).copied().unwrap_or(v));
        remove_aliased_params(f, &aliases);
        compact(f);
    }
}
