//! One IR function becomes one Wasm function.
//!
//! Control flow is rebuilt from the dominator tree: a loop header opens a
//! `loop`, a block that two forward edges enter closes a `block`, and every
//! other block is written where its one edge comes from. Every value lives in
//! a local; an instruction reads its operands from locals and writes its
//! results to locals.

use std::collections::BTreeMap;

use mote_base::ice;
use mote_ir::analysis::{Dominators, reverse_postorder};
use mote_ir::{
    BinOp, BlockId, Callee, CastOp, Edge, FloatPred, Function, InstId, IntPred, Intrinsic, Op,
    OvfOp, Type, UnOp, ValueId,
};
use wasm_encoder::{BlockType, Ieee32, Ieee64, Instruction as I, MemArg, MemArgTarget, ValType};

use crate::error::WasmError;
use crate::{Runtime, STACK_POINTER};

/// The addresses and indices a function refers to.
pub(crate) struct Env<'a> {
    pub functions: &'a BTreeMap<String, u32>,
    /// The place in the table of each function whose address is taken.
    pub table: &'a BTreeMap<String, u32>,
    /// The type of each indirect call, by function and instruction.
    pub indirect: &'a BTreeMap<(String, u32), u32>,
    pub globals: &'a BTreeMap<String, u32>,
    /// The fault record of an instruction, by function and instruction.
    pub faults: &'a BTreeMap<(String, u32), u32>,
    pub runtime: Runtime,
    /// The index of the first function of `wide`.
    pub helpers: u32,
}

/// The Wasm types a value of `ty` is held in: two for a 128 bit integer, the
/// low half first.
pub(crate) fn val_types(ty: Type) -> &'static [ValType] {
    match ty {
        Type::I1 | Type::I8 | Type::I16 | Type::I32 | Type::Ptr => &[ValType::I32],
        Type::I64 => &[ValType::I64],
        Type::I128 => &[ValType::I64, ValType::I64],
        Type::F32 => &[ValType::F32],
        Type::F64 => &[ValType::F64],
        Type::Vec(..) | Type::Agg(_) => &[],
    }
}

/// What in a function has no Wasm form, if anything.
pub(crate) fn unsupported(f: &Function) -> Option<WasmError> {
    let fail = |what: &str| WasmError::Unsupported {
        function: f.name.clone(),
        what: what.to_string(),
    };
    let all = f.values.iter().chain(&f.sig.params).chain(&f.sig.rets);
    for &ty in all {
        match ty {
            Type::Vec(..) => return Some(fail("a vector")),
            Type::Agg(_) => return Some(fail("an aggregate value")),
            _ => {}
        }
    }
    let converts = f.insts.iter().any(|inst| {
        let Op::Cast(op, a) = inst.op else {
            return false;
        };
        let of_floats = matches!(
            op,
            CastOp::Sitofp | CastOp::Uitofp | CastOp::FptosiSat | CastOp::FptouiSat
        );
        let result = inst.results.first().map(|&r| f.ty(r));
        of_floats && (f.ty(a) == Type::I128 || result == Some(Type::I128))
    });
    converts.then(|| fail("a conversion between a 128 bit integer and a float"))
}

enum Frame {
    /// A `block` whose end is where this block begins.
    Block(BlockId),
    /// A `loop` that starts at this block.
    Loop(BlockId),
    /// An `if` or a `block` that nothing branches to.
    Other,
}

pub(crate) struct Emitter<'a> {
    f: &'a Function,
    pub(crate) env: &'a Env<'a>,
    pub(crate) out: Vec<I<'static>>,
    local_of: Vec<u32>,
    /// The types of the locals after the parameters, in order.
    locals: Vec<ValType>,
    param_count: u32,
    frame_local: Option<u32>,
    frame_size: u32,
    slot_offset: Vec<u32>,
    rpo: Vec<Option<u32>>,
    children: Vec<Vec<BlockId>>,
    forward_in: Vec<u32>,
    loop_header: Vec<bool>,
    ctx: Vec<Frame>,
}

/// The body of a function: its locals and its instructions.
pub(crate) struct Body {
    pub locals: Vec<(u32, ValType)>,
    pub instructions: Vec<I<'static>>,
}

pub(crate) fn emit(f: &Function, env: &Env<'_>) -> Result<Body, WasmError> {
    if let Some(error) = unsupported(f) {
        return Err(error);
    }
    let mut emitter = Emitter::new(f, env);
    emitter.prologue();
    emitter.do_tree(BlockId(0));
    // Falling off the end is never reached, and the validator wants a value
    // for the results after the last `end` of an `if`.
    emitter.out.push(I::Unreachable);
    emitter.out.push(I::End);
    let mut groups: Vec<(u32, ValType)> = Vec::new();
    for &ty in &emitter.locals {
        match groups.last_mut() {
            Some((count, last)) if *last == ty => *count += 1,
            _ => groups.push((1, ty)),
        }
    }
    Ok(Body {
        locals: groups,
        instructions: emitter.out,
    })
}

fn align_up(value: u32, align: u32) -> u32 {
    value.div_ceil(align) * align
}

fn mem(bytes: u64, align: u64, offset: u64) -> MemArg {
    let natural = bytes.trailing_zeros();
    let given = if align == 0 {
        natural
    } else {
        align.trailing_zeros()
    };
    MemArg {
        offset,
        align: natural.min(given),
        target: MemArgTarget::Memory(0),
        ordering: None,
    }
}

impl<'a> Emitter<'a> {
    fn new(f: &'a Function, env: &'a Env<'a>) -> Emitter<'a> {
        let entry_params: &[ValueId] = &f.blocks[0].params;
        let mut local_of = vec![u32::MAX; f.values.len()];
        let mut param_count = 0;
        for &param in entry_params {
            local_of[param.index()] = param_count;
            param_count += val_types(f.ty(param)).len() as u32;
        }
        let mut locals = Vec::new();
        // Values are grouped by the type of their first local.
        for want in [ValType::I32, ValType::I64, ValType::F32, ValType::F64] {
            for (at, &ty) in f.values.iter().enumerate() {
                if local_of[at] == u32::MAX && val_types(ty).first() == Some(&want) {
                    local_of[at] = param_count + locals.len() as u32;
                    locals.extend_from_slice(val_types(ty));
                }
            }
        }
        let mut offset = 0;
        let mut slot_offset = Vec::new();
        // The frame is 16-byte aligned. A slot that asks for more has extra room,
        // and its address is rounded up where it is taken.
        for slot in &f.slots {
            offset = align_up(offset, slot.align.max(1) as u32);
            slot_offset.push(offset);
            offset += slot.size as u32 + slot.align.saturating_sub(16) as u32;
        }
        let frame_size = align_up(offset, 16);
        let frame_local = (frame_size > 0).then(|| {
            locals.push(ValType::I32);
            param_count + locals.len() as u32 - 1
        });

        let dom = Dominators::compute(f);
        let mut rpo = vec![None; f.blocks.len()];
        for (at, &block) in reverse_postorder(f).iter().enumerate() {
            rpo[block.index()] = Some(at as u32);
        }
        let mut children = vec![Vec::new(); f.blocks.len()];
        let mut forward_in = vec![0; f.blocks.len()];
        let mut loop_header = vec![false; f.blocks.len()];
        for &block in dom.order() {
            if block.index() != 0
                && let Some(parent) = dom.idom(block)
            {
                children[parent.index()].push(block);
            }
            for target in f.successors(block) {
                if rpo[target.index()] > rpo[block.index()] {
                    forward_in[target.index()] += 1;
                } else {
                    loop_header[target.index()] = true;
                }
            }
        }
        Emitter {
            f,
            env,
            out: Vec::new(),
            local_of,
            locals,
            param_count,
            frame_local,
            frame_size,
            slot_offset,
            rpo,
            children,
            forward_in,
            loop_header,
            ctx: Vec::new(),
        }
    }

    fn prologue(&mut self) {
        if let Some(frame) = self.frame_local {
            self.out.push(I::GlobalGet(STACK_POINTER));
            self.out.push(I::I32Const(self.frame_size as i32));
            self.out.push(I::I32Sub);
            self.out.push(I::LocalTee(frame));
            self.out.push(I::GlobalSet(STACK_POINTER));
        }
    }

    // Locals and values ------------------------------------------------------

    pub(crate) fn temp(&mut self, ty: ValType) -> u32 {
        self.locals.push(ty);
        self.param_count + self.locals.len() as u32 - 1
    }

    pub(crate) fn ty(&self, v: ValueId) -> Type {
        self.f.ty(v)
    }

    /// Pushes a value, the low half of a 128 bit one first.
    pub(crate) fn get(&mut self, v: ValueId) {
        for half in 0..val_types(self.ty(v)).len() {
            self.get_half(v, half);
        }
    }

    /// Pushes one local of a value.
    pub(crate) fn get_half(&mut self, v: ValueId, half: usize) {
        let local = self.local_of[v.index()] + half as u32;
        self.out.push(I::LocalGet(local));
    }

    /// Takes a value off the stack.
    pub(crate) fn set(&mut self, v: ValueId) {
        for half in (0..val_types(self.ty(v)).len() as u32).rev() {
            self.out.push(I::LocalSet(self.local_of[v.index()] + half));
        }
    }

    /// Cuts the i32 on the stack to the width of `ty`.
    pub(crate) fn mask(&mut self, ty: Type) {
        let bits = match ty {
            Type::I1 => 1,
            Type::I8 => 0xFF,
            Type::I16 => 0xFFFF,
            _ => return,
        };
        self.out.push(I::I32Const(bits));
        self.out.push(I::I32And);
    }

    /// Sign extends the i32 on the stack from the width of `ty`.
    pub(crate) fn sext(&mut self, ty: Type) {
        match ty {
            Type::I8 => self.out.push(I::I32Extend8S),
            Type::I16 => self.out.push(I::I32Extend16S),
            _ => {}
        }
    }

    fn get_signed(&mut self, v: ValueId) {
        self.get(v);
        let ty = self.ty(v);
        self.sext(ty);
    }

    pub(crate) fn is_wide(ty: Type) -> bool {
        ty == Type::I64
    }

    // Control flow -----------------------------------------------------------

    fn is_merge(&self, block: BlockId) -> bool {
        self.forward_in[block.index()] >= 2
    }

    fn depth(&self, wanted: impl Fn(&Frame) -> bool) -> u32 {
        for (at, frame) in self.ctx.iter().enumerate().rev() {
            if wanted(frame) {
                return (self.ctx.len() - 1 - at) as u32;
            }
        }
        ice!("a branch in `{}` has no block to leave", self.f.name)
    }

    fn do_tree(&mut self, x: BlockId) {
        let mut merges: Vec<BlockId> = self.children[x.index()]
            .iter()
            .copied()
            .filter(|&c| self.is_merge(c))
            .collect();
        merges.sort_by_key(|c| self.rpo[c.index()]);
        if self.loop_header[x.index()] {
            self.out.push(I::Loop(BlockType::Empty));
            self.ctx.push(Frame::Loop(x));
            self.node_within(x, &merges);
            self.ctx.pop();
            self.out.push(I::End);
        } else {
            self.node_within(x, &merges);
        }
    }

    fn node_within(&mut self, x: BlockId, merges: &[BlockId]) {
        match merges.split_last() {
            None => self.block_code(x),
            Some((&last, rest)) => {
                self.out.push(I::Block(BlockType::Empty));
                self.ctx.push(Frame::Block(last));
                self.node_within(x, rest);
                self.ctx.pop();
                self.out.push(I::End);
                self.do_tree(last);
            }
        }
    }

    fn block_code(&mut self, block: BlockId) {
        let ids: Vec<InstId> = self.f.block_insts(block).collect();
        for id in ids {
            let inst = self.f.inst(id);
            if inst.op.is_terminator() {
                self.terminator(block, id);
            } else {
                self.instruction(id);
            }
        }
    }

    /// Writes what moves along `edge` and then the branch itself.
    fn branch(&mut self, from: BlockId, edge: &Edge) {
        let params = self.f.blocks[edge.block.index()].params.clone();
        for &arg in &edge.args {
            self.get(arg);
        }
        for &param in params.iter().rev() {
            self.set(param);
        }
        let target = edge.block;
        if self.rpo[target.index()] <= self.rpo[from.index()] {
            let depth = self.depth(|f| matches!(f, Frame::Loop(b) if *b == target));
            self.out.push(I::Br(depth));
        } else if self.is_merge(target) {
            let depth = self.depth(|f| matches!(f, Frame::Block(b) if *b == target));
            self.out.push(I::Br(depth));
        } else {
            self.do_tree(target);
        }
    }

    fn terminator(&mut self, block: BlockId, id: InstId) {
        let inst = self.f.inst(id);
        match &inst.op {
            Op::Br(edge) => self.branch(block, edge),
            Op::CondBr { cond, then, other } => {
                self.get(*cond);
                self.out.push(I::If(BlockType::Empty));
                self.ctx.push(Frame::Other);
                self.branch(block, then);
                self.out.push(I::Else);
                self.branch(block, other);
                self.ctx.pop();
                self.out.push(I::End);
            }
            Op::Switch {
                value,
                default,
                cases,
            } => {
                let ty = self.ty(*value);
                let mut sorted: Vec<(u128, &Edge)> = cases
                    .iter()
                    .map(|(case, edge)| (self.truncate(ty, *case), edge))
                    .collect();
                sorted.sort_by_key(|(case, _)| *case);
                self.switch(block, *value, &sorted, default);
            }
            Op::Ret(values) => {
                for &v in values {
                    self.get(v);
                }
                if let Some(frame) = self.frame_local {
                    self.out.push(I::LocalGet(frame));
                    self.out.push(I::I32Const(self.frame_size as i32));
                    self.out.push(I::I32Add);
                    self.out.push(I::GlobalSet(STACK_POINTER));
                }
                self.out.push(I::Return);
            }
            Op::Fault { operands, .. } => {
                let site = self.env.faults[&(self.f.name.clone(), id.0)];
                self.out.push(I::I32Const(site as i32));
                match operands.first() {
                    Some(&first) => {
                        self.get_half(first, 0);
                        if !matches!(self.ty(first), Type::I64 | Type::I128) {
                            self.out.push(I::I64ExtendI32U);
                        }
                    }
                    None => self.out.push(I::I64Const(0)),
                }
                self.out.push(I::Call(self.env.runtime.fault()));
                self.out.push(I::Unreachable);
            }
            Op::Unreachable => self.out.push(I::Unreachable),
            other => ice!("`{other:?}` is not a terminator"),
        }
    }

    /// The bits of a case value inside the width of `ty`.
    fn truncate(&self, ty: Type, value: u128) -> u128 {
        match ty.bits() {
            Some(bits) if bits < 128 => value & ((1u128 << bits) - 1),
            _ => value,
        }
    }

    /// A binary search of comparisons over cases sorted by value.
    fn switch(&mut self, block: BlockId, value: ValueId, cases: &[(u128, &Edge)], default: &Edge) {
        let ty = self.ty(value);
        match cases {
            [] => self.branch(block, default),
            [(case, edge)] => {
                self.compare_case(value, ty, *case, I::I32Eq, I::I64Eq);
                self.out.push(I::If(BlockType::Empty));
                self.ctx.push(Frame::Other);
                self.branch(block, edge);
                self.out.push(I::Else);
                self.branch(block, default);
                self.ctx.pop();
                self.out.push(I::End);
            }
            _ => {
                let (low, high) = cases.split_at(cases.len() / 2);
                self.compare_case(value, ty, high[0].0, I::I32LtU, I::I64LtU);
                self.out.push(I::If(BlockType::Empty));
                self.ctx.push(Frame::Other);
                self.switch(block, value, low, default);
                self.out.push(I::Else);
                self.switch(block, value, high, default);
                self.ctx.pop();
                self.out.push(I::End);
            }
        }
    }

    fn compare_case(
        &mut self,
        value: ValueId,
        ty: Type,
        case: u128,
        narrow: I<'static>,
        wide: I<'static>,
    ) {
        if ty == Type::I128 {
            return self.compare_case_wide(value, case, wide);
        }
        self.get(value);
        if Self::is_wide(ty) {
            self.out.push(I::I64Const(case as u64 as i64));
            self.out.push(wide);
        } else {
            self.out.push(I::I32Const(case as u32 as i32));
            self.out.push(narrow);
        }
    }

    // Instructions -----------------------------------------------------------

    fn instruction(&mut self, id: InstId) {
        let f = self.f;
        let inst = f.inst(id);
        let results = &inst.results;
        match &inst.op {
            Op::Iconst(bits) if self.ty(results[0]) == Type::I128 => {
                self.constant_wide(*bits);
                self.set(results[0]);
            }
            Op::Iconst(bits) => {
                let ty = self.ty(results[0]);
                if Self::is_wide(ty) {
                    self.out.push(I::I64Const(*bits as u64 as i64));
                } else {
                    let value = self.truncate(ty, *bits);
                    self.out.push(I::I32Const(value as u32 as i32));
                }
                self.set(results[0]);
            }
            Op::Fconst(bits) => {
                if self.ty(results[0]) == Type::F32 {
                    self.out.push(I::F32Const(Ieee32::new(*bits as u32)));
                } else {
                    self.out.push(I::F64Const(Ieee64::new(*bits)));
                }
                self.set(results[0]);
            }
            Op::FuncAddr(target) => {
                self.out
                    .push(I::I32Const(self.env.table[&target.name] as i32));
                self.set(results[0]);
            }
            Op::Null => {
                self.out.push(I::I32Const(0));
                self.set(results[0]);
            }
            Op::GlobalAddr(global) => {
                let symbol = &f.globals[global.index()].symbol;
                self.out.push(I::I32Const(self.env.globals[symbol] as i32));
                self.set(results[0]);
            }
            Op::Unary(op, a) => {
                self.unary(*op, *a, results[0]);
            }
            Op::Binary(op, a, b) => {
                self.binary(*op, *a, *b, results[0]);
            }
            Op::Overflow(op, a, b) => self.overflow(*op, *a, *b, results[0], results[1]),
            Op::ICmp(pred, a, b) => {
                self.int_compare(*pred, *a, *b);
                self.set(results[0]);
            }
            Op::FCmp(pred, a, b) => {
                self.float_compare(*pred, *a, *b);
                self.set(results[0]);
            }
            Op::Select(c, a, b) if self.ty(results[0]) == Type::I128 => {
                self.select_wide(*c, *a, *b, results[0]);
            }
            Op::Select(c, a, b) => {
                self.get(*a);
                self.get(*b);
                self.get(*c);
                self.out.push(I::Select);
                self.set(results[0]);
            }
            Op::Cast(op, a) => {
                let to = self.ty(results[0]);
                self.cast(*op, *a, to);
                self.set(results[0]);
            }
            Op::Load { ptr, align } if self.ty(results[0]) == Type::I128 => {
                self.load_wide(*ptr, *align);
                self.set(results[0]);
            }
            Op::Load { ptr, align } => {
                self.get(*ptr);
                let ty = self.ty(results[0]);
                let load = match ty {
                    Type::I1 | Type::I8 => I::I32Load8U(mem(1, *align, 0)),
                    Type::I16 => I::I32Load16U(mem(2, *align, 0)),
                    Type::I32 | Type::Ptr => I::I32Load(mem(4, *align, 0)),
                    Type::I64 => I::I64Load(mem(8, *align, 0)),
                    Type::F32 => I::F32Load(mem(4, *align, 0)),
                    Type::F64 => I::F64Load(mem(8, *align, 0)),
                    other => ice!("a load of {other:?}"),
                };
                self.out.push(load);
                self.set(results[0]);
            }
            Op::Store { value, ptr, align } if self.ty(*value) == Type::I128 => {
                self.store_wide(*value, *ptr, *align);
            }
            Op::Store { value, ptr, align } => {
                self.get(*ptr);
                self.get(*value);
                let store = match self.ty(*value) {
                    Type::I1 | Type::I8 => I::I32Store8(mem(1, *align, 0)),
                    Type::I16 => I::I32Store16(mem(2, *align, 0)),
                    Type::I32 | Type::Ptr => I::I32Store(mem(4, *align, 0)),
                    Type::I64 => I::I64Store(mem(8, *align, 0)),
                    Type::F32 => I::F32Store(mem(4, *align, 0)),
                    Type::F64 => I::F64Store(mem(8, *align, 0)),
                    other => ice!("a store of {other:?}"),
                };
                self.out.push(store);
            }
            Op::Slot(slot) => {
                let Some(frame) = self.frame_local else {
                    ice!("`{}` has a slot and no frame", f.name)
                };
                self.out.push(I::LocalGet(frame));
                self.out
                    .push(I::I32Const(self.slot_offset[slot.index()] as i32));
                self.out.push(I::I32Add);
                let align = self.f.slots[slot.index()].align as i32;
                if align > 16 {
                    self.out.push(I::I32Const(align - 1));
                    self.out.push(I::I32Add);
                    self.out.push(I::I32Const(-align));
                    self.out.push(I::I32And);
                }
                self.set(results[0]);
            }
            Op::PtrAdd { ptr, offset, .. } => {
                self.get(*ptr);
                self.get(*offset);
                self.out.push(I::I32Add);
                self.set(results[0]);
            }
            Op::Memcpy { dst, src, size } => {
                if *size > 0 {
                    self.get(*dst);
                    self.get(*src);
                    self.out.push(I::I32Const(*size as i32));
                    self.out.push(I::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::PageMap),
                args,
            } => {
                // Whole 64 KiB pages; too many for the memory gives 0.
                let pages = self.temp(ValType::I64);
                self.get(args[0]);
                self.out.push(I::I64Const(0xFFFF));
                self.out.push(I::I64Add);
                self.out.push(I::I64Const(16));
                self.out.push(I::I64ShrU);
                self.out.push(I::LocalSet(pages));
                let grown = self.temp(ValType::I32);
                self.out.push(I::I64Const(0x1_0000));
                self.out.push(I::LocalGet(pages));
                self.out.push(I::LocalGet(pages));
                self.out.push(I::I64Const(0xFFFF));
                self.out.push(I::I64GtU);
                self.out.push(I::Select);
                self.out.push(I::I32WrapI64);
                self.out.push(I::MemoryGrow(0));
                self.out.push(I::LocalSet(grown));
                self.out.push(I::I32Const(0));
                self.out.push(I::LocalGet(grown));
                self.out.push(I::I32Const(16));
                self.out.push(I::I32Shl);
                self.out.push(I::LocalGet(grown));
                self.out.push(I::I32Const(-1));
                self.out.push(I::I32Eq);
                self.out.push(I::Select);
                self.set(results[0]);
            }
            // Linear memory is not given back.
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::PageUnmap),
                ..
            } => {}
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::PageDecommit),
                args,
            } => {
                self.get(args[0]);
                self.out.push(I::I32Const(0));
                self.get(args[1]);
                self.out.push(I::I32WrapI64);
                self.out.push(I::MemoryFill(0));
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::PageCommit),
                ..
            } => {
                self.out.push(I::I64Const(1));
                self.set(results[0]);
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::MarkUninit),
                ..
            } => {}
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::HeapState),
                ..
            } => {
                self.out.push(I::I32Const(crate::HEAP_STATE as i32));
                self.set(results[0]);
            }
            // Linear memory is not given back, so no time passes for it.
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::Clock),
                ..
            } => {
                self.out.push(I::I64Const(1));
                self.set(results[0]);
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::Misalignment),
                args,
            } => {
                self.get(args[0]);
                self.out.push(I::I64ExtendI32U);
                self.get(args[1]);
                self.out.push(I::I64Const(-1));
                self.out.push(I::I64Add);
                self.out.push(I::I64And);
                self.set(results[0]);
            }
            // A module has one thread.
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::AtomicAdd32),
                args,
            } => {
                let at = MemArg {
                    ordering: None,
                    offset: 0,
                    align: 2,
                    target: MemArgTarget::Memory(0),
                };
                self.get(args[0]);
                self.out.push(I::I32Load(at));
                self.set(results[0]);
                self.get(args[0]);
                self.get(results[0]);
                self.get(args[1]);
                self.out.push(I::I32Add);
                self.out.push(I::I32Store(at));
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::PtrDistance),
                args,
            } => {
                self.get(args[1]);
                self.get(args[0]);
                self.out.push(I::I32Sub);
                self.out.push(I::I64ExtendI32S);
                self.set(results[0]);
            }
            Op::Call {
                callee: Callee::Intrinsic(access),
                args,
            } if access.volatile().is_some() => {
                let at = MemArg {
                    ordering: None,
                    offset: 0,
                    align: 0,
                    target: MemArgTarget::Memory(0),
                };
                self.get(args[0]);
                match access.volatile() {
                    Some((ty, false)) => {
                        self.out.push(match ty {
                            Type::I8 => I::I32Load8U(at),
                            Type::I16 => I::I32Load16U(at),
                            Type::I32 => I::I32Load(at),
                            _ => I::I64Load(at),
                        });
                        self.set(results[0]);
                    }
                    Some((ty, true)) => {
                        self.get(args[1]);
                        self.out.push(match ty {
                            Type::I8 => I::I32Store8(at),
                            Type::I16 => I::I32Store16(at),
                            Type::I32 => I::I32Store(at),
                            _ => I::I64Store(at),
                        });
                    }
                    None => ice!("an access that is not volatile"),
                }
            }
            Op::Call { callee, args } => {
                // The address of an indirect call is used after the arguments.
                let skipped = usize::from(matches!(callee, Callee::Indirect(_)));
                for &arg in &args[skipped..] {
                    self.get(arg);
                }
                let target = match callee {
                    Callee::Direct(callee) => match self.env.functions.get(&callee.name) {
                        Some(&index) => Some(index),
                        None => ice!(
                            "`{}` calls `{}`, which is not in the module",
                            f.name,
                            callee.name
                        ),
                    },
                    Callee::Intrinsic(Intrinsic::SysWrite) => Some(self.env.runtime.sys_write()),
                    Callee::Intrinsic(Intrinsic::SysExit) => Some(self.env.runtime.sys_exit()),
                    Callee::Intrinsic(Intrinsic::Entropy) => Some(self.env.runtime.entropy()),
                    Callee::Intrinsic(Intrinsic::SeedVariable) => {
                        Some(self.env.runtime.seed_variable())
                    }
                    Callee::Intrinsic(
                        Intrinsic::PtrDistance
                        | Intrinsic::PageMap
                        | Intrinsic::PageUnmap
                        | Intrinsic::PageDecommit
                        | Intrinsic::PageCommit
                        | Intrinsic::HeapState
                        | Intrinsic::Clock
                        | Intrinsic::VolatileLoad8
                        | Intrinsic::VolatileLoad16
                        | Intrinsic::VolatileLoad32
                        | Intrinsic::VolatileLoad64
                        | Intrinsic::VolatileStore8
                        | Intrinsic::VolatileStore16
                        | Intrinsic::VolatileStore32
                        | Intrinsic::VolatileStore64
                        | Intrinsic::MarkUninit
                        | Intrinsic::Misalignment
                        | Intrinsic::AtomicAdd32,
                    ) => ice!("an intrinsic of one instruction sequence is not a call"),
                    Callee::Indirect(_) => None,
                };
                match target {
                    Some(target) => self.out.push(I::Call(target)),
                    None => {
                        self.get(args[0]);
                        self.out.push(I::CallIndirect {
                            type_index: self.env.indirect[&(f.name.clone(), id.0)],
                            table_index: 0,
                        });
                    }
                }
                for &result in results.iter().rev() {
                    self.set(result);
                }
                if callee.signature().noreturn {
                    self.out.push(I::Unreachable);
                }
            }
            other => ice!(
                "`{other:?}` reaches the Wasm code generator in `{}`",
                self.f.name
            ),
        }
    }

    fn unary(&mut self, op: UnOp, a: ValueId, result: ValueId) {
        let ty = self.ty(a);
        if ty == Type::I128 {
            self.unary_wide(op, a);
            self.set(result);
            return;
        }
        match (op, ty) {
            (UnOp::Fneg, Type::F32) => {
                self.get(a);
                self.out.push(I::F32Neg);
            }
            (UnOp::Fneg, _) => {
                self.get(a);
                self.out.push(I::F64Neg);
            }
            (UnOp::Neg, Type::I64) => {
                self.out.push(I::I64Const(0));
                self.get(a);
                self.out.push(I::I64Sub);
            }
            (UnOp::Neg, _) => {
                self.out.push(I::I32Const(0));
                self.get(a);
                self.out.push(I::I32Sub);
                self.mask(ty);
            }
            (UnOp::Not, Type::I64) => {
                self.get(a);
                self.out.push(I::I64Const(-1));
                self.out.push(I::I64Xor);
            }
            (UnOp::Not, _) => {
                self.get(a);
                self.out.push(I::I32Const(-1));
                self.out.push(I::I32Xor);
                self.mask(ty);
            }
        }
        self.set(result);
    }

    /// Pushes the shift amount in the width of the value it shifts.
    pub(crate) fn get_amount(&mut self, amount: ValueId, wide: bool) {
        // The low half says how far.
        self.get_half(amount, 0);
        match (matches!(self.ty(amount), Type::I64 | Type::I128), wide) {
            (true, false) => self.out.push(I::I32WrapI64),
            (false, true) => self.out.push(I::I64ExtendI32U),
            _ => {}
        }
    }

    fn binary(&mut self, op: BinOp, a: ValueId, b: ValueId, result: ValueId) {
        let ty = self.ty(a);
        if ty == Type::F32 || ty == Type::F64 {
            self.get(a);
            self.get(b);
            let f32 = ty == Type::F32;
            self.out.push(match op {
                BinOp::Fadd if f32 => I::F32Add,
                BinOp::Fadd => I::F64Add,
                BinOp::Fsub if f32 => I::F32Sub,
                BinOp::Fsub => I::F64Sub,
                BinOp::Fmul if f32 => I::F32Mul,
                BinOp::Fmul => I::F64Mul,
                BinOp::Fdiv if f32 => I::F32Div,
                BinOp::Fdiv => I::F64Div,
                other => ice!("`{other:?}` on a float"),
            });
            self.set(result);
            return;
        }
        if ty == Type::I128 {
            self.binary_wide(op, a, b);
            self.set(result);
            return;
        }
        let wide = Self::is_wide(ty);
        let shift = matches!(op, BinOp::Shl | BinOp::Lshr | BinOp::Ashr);
        let signed = matches!(op, BinOp::Ashr | BinOp::Sdiv | BinOp::Srem);
        if signed && !wide {
            self.get_signed(a);
        } else {
            self.get(a);
        }
        if shift {
            self.get_amount(b, wide);
        } else if signed && !wide {
            self.get_signed(b);
        } else {
            self.get(b);
        }
        let instruction = if wide {
            match op {
                BinOp::Add => I::I64Add,
                BinOp::Sub => I::I64Sub,
                BinOp::Mul => I::I64Mul,
                BinOp::And => I::I64And,
                BinOp::Or => I::I64Or,
                BinOp::Xor => I::I64Xor,
                BinOp::Shl => I::I64Shl,
                BinOp::Lshr => I::I64ShrU,
                BinOp::Ashr => I::I64ShrS,
                BinOp::Sdiv => I::I64DivS,
                BinOp::Udiv => I::I64DivU,
                BinOp::Srem => I::I64RemS,
                BinOp::Urem => I::I64RemU,
                other => ice!("`{other:?}` on an integer"),
            }
        } else {
            match op {
                BinOp::Add => I::I32Add,
                BinOp::Sub => I::I32Sub,
                BinOp::Mul => I::I32Mul,
                BinOp::And => I::I32And,
                BinOp::Or => I::I32Or,
                BinOp::Xor => I::I32Xor,
                BinOp::Shl => I::I32Shl,
                BinOp::Lshr => I::I32ShrU,
                BinOp::Ashr => I::I32ShrS,
                BinOp::Sdiv => I::I32DivS,
                BinOp::Udiv => I::I32DivU,
                BinOp::Srem => I::I32RemS,
                BinOp::Urem => I::I32RemU,
                other => ice!("`{other:?}` on an integer"),
            }
        };
        self.out.push(instruction);
        if !wide {
            self.mask(ty);
        }
        self.set(result);
    }

    fn overflow(&mut self, op: OvfOp, a: ValueId, b: ValueId, value: ValueId, flag: ValueId) {
        let ty = self.ty(a);
        let signed = matches!(op, OvfOp::AddS | OvfOp::SubS | OvfOp::MulS);
        match ty {
            Type::I1 | Type::I8 | Type::I16 => {
                // The exact result fits in an i32; it overflowed when cutting
                // it to the width and extending it again gives another number.
                let exact = self.temp(ValType::I32);
                if signed {
                    self.get_signed(a);
                    self.get_signed(b);
                } else {
                    self.get(a);
                    self.get(b);
                }
                self.out.push(match op {
                    OvfOp::AddS | OvfOp::AddU => I::I32Add,
                    OvfOp::SubS | OvfOp::SubU => I::I32Sub,
                    OvfOp::MulS | OvfOp::MulU => I::I32Mul,
                });
                self.out.push(I::LocalSet(exact));
                self.out.push(I::LocalGet(exact));
                self.mask(ty);
                self.set(value);
                self.get(value);
                if signed {
                    self.sext(ty);
                }
                self.out.push(I::LocalGet(exact));
                self.out.push(I::I32Ne);
                self.set(flag);
            }
            Type::I32 | Type::Ptr => self.overflow32(op, a, b, value, flag),
            Type::I64 => self.overflow64(op, a, b, value, flag),
            Type::I128 => self.overflow_wide(op, a, b, value, flag),
            other => ice!("overflow arithmetic on {other:?}"),
        }
    }

    fn overflow32(&mut self, op: OvfOp, a: ValueId, b: ValueId, value: ValueId, flag: ValueId) {
        match op {
            OvfOp::MulS | OvfOp::MulU => {
                let extend = if op == OvfOp::MulS {
                    I::I64ExtendI32S
                } else {
                    I::I64ExtendI32U
                };
                let exact = self.temp(ValType::I64);
                self.get(a);
                self.out.push(extend.clone());
                self.get(b);
                self.out.push(extend.clone());
                self.out.push(I::I64Mul);
                self.out.push(I::LocalSet(exact));
                self.out.push(I::LocalGet(exact));
                self.out.push(I::I32WrapI64);
                self.set(value);
                if op == OvfOp::MulS {
                    self.get(value);
                    self.out.push(extend);
                    self.out.push(I::LocalGet(exact));
                    self.out.push(I::I64Ne);
                } else {
                    self.out.push(I::LocalGet(exact));
                    self.out.push(I::I64Const(32));
                    self.out.push(I::I64ShrU);
                    self.out.push(I::I64Const(0));
                    self.out.push(I::I64Ne);
                }
                self.set(flag);
            }
            _ => {
                self.get(a);
                self.get(b);
                self.out.push(if matches!(op, OvfOp::AddS | OvfOp::AddU) {
                    I::I32Add
                } else {
                    I::I32Sub
                });
                self.set(value);
                match op {
                    OvfOp::AddS => {
                        // (a ^ r) & (b ^ r) < 0
                        self.xor_with(a, value, false);
                        self.xor_with(b, value, false);
                        self.out.push(I::I32And);
                        self.out.push(I::I32Const(0));
                        self.out.push(I::I32LtS);
                    }
                    OvfOp::SubS => {
                        // (a ^ b) & (a ^ r) < 0
                        self.xor_with(a, b, false);
                        self.xor_with(a, value, false);
                        self.out.push(I::I32And);
                        self.out.push(I::I32Const(0));
                        self.out.push(I::I32LtS);
                    }
                    OvfOp::AddU => {
                        self.get(value);
                        self.get(a);
                        self.out.push(I::I32LtU);
                    }
                    _ => {
                        self.get(a);
                        self.get(b);
                        self.out.push(I::I32LtU);
                    }
                }
                self.set(flag);
            }
        }
    }

    /// Pushes `x ^ y`, as i64 values when `wide`.
    fn xor_with(&mut self, x: ValueId, y: ValueId, wide: bool) {
        self.get(x);
        self.get(y);
        self.out.push(if wide { I::I64Xor } else { I::I32Xor });
    }

    fn overflow64(&mut self, op: OvfOp, a: ValueId, b: ValueId, value: ValueId, flag: ValueId) {
        self.get(a);
        self.get(b);
        self.out.push(match op {
            OvfOp::AddS | OvfOp::AddU => I::I64Add,
            OvfOp::SubS | OvfOp::SubU => I::I64Sub,
            OvfOp::MulS | OvfOp::MulU => I::I64Mul,
        });
        self.set(value);
        match op {
            OvfOp::AddS => {
                self.xor_with(a, value, true);
                self.xor_with(b, value, true);
                self.out.push(I::I64And);
                self.out.push(I::I64Const(0));
                self.out.push(I::I64LtS);
            }
            OvfOp::SubS => {
                self.xor_with(a, b, true);
                self.xor_with(a, value, true);
                self.out.push(I::I64And);
                self.out.push(I::I64Const(0));
                self.out.push(I::I64LtS);
            }
            OvfOp::AddU => {
                self.get(value);
                self.get(a);
                self.out.push(I::I64LtU);
            }
            OvfOp::SubU => {
                self.get(a);
                self.get(b);
                self.out.push(I::I64LtU);
            }
            OvfOp::MulU => {
                // a != 0 && r / a != b
                self.get(a);
                self.out.push(I::I64Eqz);
                self.out.push(I::If(BlockType::Result(ValType::I32)));
                self.out.push(I::I32Const(0));
                self.out.push(I::Else);
                self.get(value);
                self.get(a);
                self.out.push(I::I64DivU);
                self.get(b);
                self.out.push(I::I64Ne);
                self.out.push(I::End);
            }
            OvfOp::MulS => {
                // a == 0: no overflow; a == -1: only MIN * -1 overflows,
                // and then r == MIN == b; else r / a != b.
                self.get(a);
                self.out.push(I::I64Eqz);
                self.out.push(I::If(BlockType::Result(ValType::I32)));
                self.out.push(I::I32Const(0));
                self.out.push(I::Else);
                self.get(a);
                self.out.push(I::I64Const(-1));
                self.out.push(I::I64Eq);
                self.out.push(I::If(BlockType::Result(ValType::I32)));
                self.get(b);
                self.out.push(I::I64Const(i64::MIN));
                self.out.push(I::I64Eq);
                self.out.push(I::Else);
                self.get(value);
                self.get(a);
                self.out.push(I::I64DivS);
                self.get(b);
                self.out.push(I::I64Ne);
                self.out.push(I::End);
                self.out.push(I::End);
            }
        }
        self.set(flag);
    }

    fn int_compare(&mut self, pred: IntPred, a: ValueId, b: ValueId) {
        let ty = self.ty(a);
        if ty == Type::I128 {
            return self.compare_wide(pred, a, b);
        }
        let signed = matches!(
            pred,
            IntPred::Slt | IntPred::Sle | IntPred::Sgt | IntPred::Sge
        );
        if signed && !Self::is_wide(ty) {
            self.get_signed(a);
            self.get_signed(b);
        } else {
            self.get(a);
            self.get(b);
        }
        let wide = Self::is_wide(ty);
        self.out.push(match (pred, wide) {
            (IntPred::Eq, false) => I::I32Eq,
            (IntPred::Ne, false) => I::I32Ne,
            (IntPred::Slt, false) => I::I32LtS,
            (IntPred::Sle, false) => I::I32LeS,
            (IntPred::Sgt, false) => I::I32GtS,
            (IntPred::Sge, false) => I::I32GeS,
            (IntPred::Ult, false) => I::I32LtU,
            (IntPred::Ule, false) => I::I32LeU,
            (IntPred::Ugt, false) => I::I32GtU,
            (IntPred::Uge, false) => I::I32GeU,
            (IntPred::Eq, true) => I::I64Eq,
            (IntPred::Ne, true) => I::I64Ne,
            (IntPred::Slt, true) => I::I64LtS,
            (IntPred::Sle, true) => I::I64LeS,
            (IntPred::Sgt, true) => I::I64GtS,
            (IntPred::Sge, true) => I::I64GeS,
            (IntPred::Ult, true) => I::I64LtU,
            (IntPred::Ule, true) => I::I64LeU,
            (IntPred::Ugt, true) => I::I64GtU,
            (IntPred::Uge, true) => I::I64GeU,
        });
    }

    fn float_compare(&mut self, pred: FloatPred, a: ValueId, b: ValueId) {
        let f32 = self.ty(a) == Type::F32;
        let (eq, ne, lt, le, gt, ge) = if f32 {
            (I::F32Eq, I::F32Ne, I::F32Lt, I::F32Le, I::F32Gt, I::F32Ge)
        } else {
            (I::F64Eq, I::F64Ne, I::F64Lt, I::F64Le, I::F64Gt, I::F64Ge)
        };
        let both = |this: &mut Self, first: I<'static>, second: I<'static>, join: I<'static>| {
            this.get(a);
            this.get(b);
            this.out.push(first);
            this.get(a);
            this.get(b);
            this.out.push(second);
            this.out.push(join);
        };
        let simple = |this: &mut Self, op: I<'static>| {
            this.get(a);
            this.get(b);
            this.out.push(op);
        };
        match pred {
            FloatPred::Oeq => simple(self, eq),
            FloatPred::Une => simple(self, ne),
            FloatPred::Olt => simple(self, lt),
            FloatPred::Ole => simple(self, le),
            FloatPred::Ogt => simple(self, gt),
            FloatPred::Oge => simple(self, ge),
            FloatPred::One => both(self, lt, gt, I::I32Or),
            FloatPred::Ueq => {
                both(self, lt, gt, I::I32Or);
                self.out.push(I::I32Eqz);
            }
            FloatPred::Ord | FloatPred::Uno => {
                // A float equals itself unless it is NaN.
                self.get(a);
                self.get(a);
                self.out.push(eq.clone());
                self.get(b);
                self.get(b);
                self.out.push(eq);
                self.out.push(I::I32And);
                if pred == FloatPred::Uno {
                    self.out.push(I::I32Eqz);
                }
            }
            FloatPred::Ult => {
                simple(self, ge);
                self.out.push(I::I32Eqz);
            }
            FloatPred::Ule => {
                simple(self, gt);
                self.out.push(I::I32Eqz);
            }
            FloatPred::Ugt => {
                simple(self, le);
                self.out.push(I::I32Eqz);
            }
            FloatPred::Uge => {
                simple(self, lt);
                self.out.push(I::I32Eqz);
            }
        }
    }

    fn cast(&mut self, op: CastOp, a: ValueId, to: Type) {
        let from = self.ty(a);
        let to_wide = Self::is_wide(to);
        if from == Type::I128 || to == Type::I128 {
            return self.cast_wide(op, a, to);
        }
        match op {
            CastOp::Zext => {
                self.get(a);
                if to_wide && !Self::is_wide(from) {
                    self.out.push(I::I64ExtendI32U);
                }
            }
            CastOp::Sext if from == Type::I1 => {
                self.out.push(I::I32Const(0));
                self.get(a);
                self.out.push(I::I32Sub);
                if to_wide {
                    self.out.push(I::I64ExtendI32S);
                } else {
                    self.mask(to);
                }
            }
            CastOp::Sext => {
                self.get(a);
                self.sext(from);
                if to_wide && !Self::is_wide(from) {
                    self.out.push(I::I64ExtendI32S);
                } else if !to_wide {
                    self.mask(to);
                }
            }
            CastOp::Trunc => {
                self.get(a);
                if Self::is_wide(from) {
                    self.out.push(I::I32WrapI64);
                }
                self.mask(to);
            }
            CastOp::Bitcast => {
                self.get(a);
                match (from, to) {
                    (Type::I32, Type::F32) => self.out.push(I::F32ReinterpretI32),
                    (Type::F32, Type::I32) => self.out.push(I::I32ReinterpretF32),
                    (Type::I64, Type::F64) => self.out.push(I::F64ReinterpretI64),
                    (Type::F64, Type::I64) => self.out.push(I::I64ReinterpretF64),
                    _ => {}
                }
            }
            CastOp::Sitofp | CastOp::Uitofp => {
                let signed = op == CastOp::Sitofp;
                self.get(a);
                if signed {
                    self.sext(from);
                }
                let f32 = to == Type::F32;
                let wide = Self::is_wide(from);
                self.out.push(match (f32, wide, signed) {
                    (true, false, true) => I::F32ConvertI32S,
                    (true, false, false) => I::F32ConvertI32U,
                    (true, true, true) => I::F32ConvertI64S,
                    (true, true, false) => I::F32ConvertI64U,
                    (false, false, true) => I::F64ConvertI32S,
                    (false, false, false) => I::F64ConvertI32U,
                    (false, true, true) => I::F64ConvertI64S,
                    (false, true, false) => I::F64ConvertI64U,
                });
            }
            CastOp::FptosiSat | CastOp::FptouiSat => {
                self.float_to_int(op == CastOp::FptosiSat, a, to);
            }
            CastOp::Fpext => {
                self.get(a);
                self.out.push(I::F64PromoteF32);
            }
            CastOp::Fptrunc => {
                self.get(a);
                self.out.push(I::F32DemoteF64);
            }
        }
    }

    /// A conversion that saturates; results narrower than 32 bits are
    /// converted wide and clamped.
    fn float_to_int(&mut self, signed: bool, a: ValueId, to: Type) {
        let f32 = self.ty(a) == Type::F32;
        self.get(a);
        let wide = Self::is_wide(to);
        self.out.push(match (wide, f32, signed) {
            (true, true, true) => I::I64TruncSatF32S,
            (true, true, false) => I::I64TruncSatF32U,
            (true, false, true) => I::I64TruncSatF64S,
            (true, false, false) => I::I64TruncSatF64U,
            (false, true, true) => I::I32TruncSatF32S,
            (false, true, false) => I::I32TruncSatF32U,
            (false, false, true) => I::I32TruncSatF64S,
            (false, false, false) => I::I32TruncSatF64U,
        });
        let bits = match to {
            Type::I1 => 1,
            Type::I8 => 8,
            Type::I16 => 16,
            _ => return,
        };
        let t = self.temp(ValType::I32);
        self.out.push(I::LocalSet(t));
        if signed {
            let low = -(1i32 << (bits - 1));
            let high = (1i32 << (bits - 1)) - 1;
            self.clamp(t, low, I::I32GtS);
            self.clamp(t, high, I::I32LtS);
        } else {
            self.clamp(t, (1i32 << bits) - 1, I::I32LtU);
        }
        self.out.push(I::LocalGet(t));
        self.mask(to);
    }

    /// Sets `t` to `bound` when `t` compares past it, which `past` decides.
    fn clamp(&mut self, t: u32, bound: i32, past: I<'static>) {
        // select(a, b, c) is a when c is not 0: keep t only when `past` holds
        // for it against the bound.
        self.out.push(I::LocalGet(t));
        self.out.push(I::I32Const(bound));
        self.out.push(I::LocalGet(t));
        self.out.push(I::I32Const(bound));
        self.out.push(past);
        self.out.push(I::Select);
        self.out.push(I::LocalSet(t));
    }
}
