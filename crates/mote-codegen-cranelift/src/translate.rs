//! One function of the IR becomes one Cranelift function.
//!
//! Blocks and block parameters map one to one. A comparison result (`i1`) is
//! held as an `i8` that is 0 or 1.

use std::collections::BTreeMap;

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    self, AbiParam, AtomicRmwOp, BlockArg, InstBuilder, MemFlagsData, Signature as ClifSignature,
    StackSlotData, StackSlotKind, TrapCode, Value, types,
};
use cranelift_codegen::isa::{CallConv, TargetFrontendConfig};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataId, FuncId, Linkage, Module};
use mote_base::ice;
use mote_ir::{
    BinOp, BlockId, Callee, CastOp, Edge, FaultKind, FloatPred, Function, IntPred, Intrinsic, Op,
    OvfOp, Signature, SlotId, Type, UnOp, ValueId,
};

use crate::runtime::FaultSite;

/// The runtime functions that compiled code calls.
pub(crate) struct Imports {
    pub sys_write: FuncId,
    pub sys_exit: FuncId,
    pub page_map: FuncId,
    pub page_unmap: FuncId,
    pub page_decommit: FuncId,
    pub page_commit: FuncId,
    pub heap_state: FuncId,
    pub clock: FuncId,
    pub entropy: FuncId,
    pub seed_variable: FuncId,
    pub fault: FuncId,
    pub int128_divrem: FuncId,
}

/// Where the records of the fault sites live.
pub(crate) enum Sites {
    /// In the memory of this process, at addresses that stay put.
    Memory(#[allow(clippy::vec_box)] Vec<Box<FaultSite>>),
    /// As data of an object file, defined by the caller after translation.
    Object(Vec<(DataId, FaultSite)>),
}

/// What the translation of one function reads from the module around it.
pub(crate) struct Env<'a, M: Module> {
    pub module: &'a mut M,
    pub functions: &'a BTreeMap<String, FuncId>,
    pub data: &'a BTreeMap<String, DataId>,
    pub imports: &'a Imports,
    pub sites: &'a mut Sites,
    pub locate: &'a dyn Fn(mote_ir::Loc) -> String,
    pub config: TargetFrontendConfig,
}

/// The Cranelift type of an IR scalar type.
pub(crate) fn clif_type(ty: Type, pointer: types::Type) -> types::Type {
    match ty {
        Type::I1 | Type::I8 => types::I8,
        Type::I16 => types::I16,
        Type::I32 => types::I32,
        Type::I64 => types::I64,
        Type::I128 => types::I128,
        Type::F32 => types::F32,
        Type::F64 => types::F64,
        Type::Ptr => pointer,
        Type::Vec(..) | Type::Agg(_) => ice!("a {ty:?} reaches the code generator"),
    }
}

/// The Cranelift signature of an IR signature.
pub(crate) fn clif_signature(
    sig: &Signature,
    pointer: types::Type,
    call_conv: CallConv,
) -> ClifSignature {
    if sig.memory_ret.is_some() {
        ice!("a result by address reaches the code generator");
    }
    let mut out = ClifSignature::new(call_conv);
    out.params.extend(
        sig.params
            .iter()
            .map(|&t| AbiParam::new(clif_type(t, pointer))),
    );
    out.returns.extend(
        sig.rets
            .iter()
            .map(|&t| AbiParam::new(clif_type(t, pointer))),
    );
    out
}

/// The signature of the runtime function an intrinsic calls.
pub(crate) fn intrinsic_symbol(intrinsic: Intrinsic) -> &'static str {
    match intrinsic {
        Intrinsic::SysWrite => "mote_sys_write",
        Intrinsic::SysExit => "mote_sys_exit",
        Intrinsic::PageMap => "mote_page_map",
        Intrinsic::PageUnmap => "mote_page_unmap",
        Intrinsic::PageDecommit => "mote_page_decommit",
        Intrinsic::PageCommit => "mote_page_commit",
        Intrinsic::HeapState => "mote_heap_state",
        Intrinsic::Clock => "mote_clock",
        Intrinsic::Entropy => "mote_entropy",
        Intrinsic::SeedVariable => "mote_seed_variable",
        Intrinsic::AtomicAdd32 => mote_base::ice!("`atomic_add32` has no runtime function"),
        Intrinsic::PtrDistance => mote_base::ice!("`ptr_distance` has no runtime function"),
        _ => mote_base::ice!("a volatile access has no runtime function"),
    }
}

/// Fills `func` with the translation of `f`.
pub(crate) fn translate<M: Module>(
    env: &mut Env<'_, M>,
    f: &Function,
    func: &mut ir::Function,
    context: &mut FunctionBuilderContext,
) {
    let pointer = env.config.pointer_type();
    let builder = FunctionBuilder::new(func, context);
    let t = Translator {
        env,
        f,
        b: builder,
        pointer,
        values: vec![None; f.values.len()],
        blocks: Vec::new(),
        slots: vec![None; f.slots.len()],
        refs: BTreeMap::new(),
    };
    t.run();
}

struct Translator<'a, 'b, M: Module> {
    env: &'a mut Env<'b, M>,
    f: &'a Function,
    b: FunctionBuilder<'a>,
    pointer: types::Type,
    values: Vec<Option<Value>>,
    blocks: Vec<ir::Block>,
    slots: Vec<Option<ir::StackSlot>>,
    refs: BTreeMap<FuncId, ir::FuncRef>,
}
/// The alignment of the stack, which a slot cannot ask for more than.
const STACK_ALIGN: u64 = 16;

impl<M: Module> Translator<'_, '_, M> {
    fn run(mut self) {
        let f = self.f;
        for block in &f.blocks {
            let clif = self.b.create_block();
            self.blocks.push(clif);
            if block.cold {
                self.b.set_cold_block(clif);
            }
        }
        for (at, block) in f.blocks.iter().enumerate() {
            let clif = self.blocks[at];
            if at == 0 {
                self.b.append_block_params_for_function_params(clif);
            } else {
                for &param in &block.params {
                    let ty = clif_type(f.ty(param), self.pointer);
                    self.b.append_block_param(clif, ty);
                }
            }
            let params = self.b.block_params(clif).to_vec();
            if params.len() != block.params.len() {
                ice!("the entry of `{}` has the wrong parameter count", f.name);
            }
            for (&param, value) in block.params.iter().zip(params) {
                self.values[param.index()] = Some(value);
            }
        }
        for (at, _) in f.blocks.iter().enumerate() {
            let block = BlockId(at as u32);
            self.b.switch_to_block(self.blocks[at]);
            for id in f.block_insts(block) {
                self.instruction(id);
            }
        }
        self.b.seal_all_blocks();
        let config = self.env.config;
        self.b.finalize(config);
    }

    fn value(&self, v: ValueId) -> Value {
        self.values[v.index()]
            .unwrap_or_else(|| ice!("the value %{} is used before it is defined", v.0))
    }

    fn set(&mut self, v: ValueId, value: Value) {
        self.values[v.index()] = Some(value);
    }

    fn ty(&self, v: ValueId) -> types::Type {
        clif_type(self.f.ty(v), self.pointer)
    }

    fn constant(&mut self, ty: types::Type, bits: u128) -> Value {
        if ty == types::I128 {
            let low = self.b.ins().iconst(types::I64, bits as u64 as i64);
            let high = self.b.ins().iconst(types::I64, (bits >> 64) as u64 as i64);
            return self.b.ins().iconcat(low, high);
        }
        let width = ty.bits();
        let raw = bits as u64;
        // The immediate is the value sign extended from the width of the type.
        let signed = if width < 64 {
            ((raw << (64 - width)) as i64) >> (64 - width)
        } else {
            raw as i64
        };
        self.b.ins().iconst(ty, signed)
    }

    fn flags(align: u64, size: u64) -> MemFlagsData {
        let flags = MemFlagsData::new().with_notrap();
        if size.is_power_of_two() && align >= size {
            flags.with_aligned(true)
        } else {
            flags
        }
    }

    fn func_ref(&mut self, id: FuncId) -> ir::FuncRef {
        if let Some(&r) = self.refs.get(&id) {
            return r;
        }
        let r = self.env.module.declare_func_in_func(id, self.b.func);
        self.refs.insert(id, r);
        r
    }

    fn slot(&mut self, slot: SlotId) -> ir::StackSlot {
        if let Some(s) = self.slots[slot.index()] {
            return s;
        }
        let info = self.f.slots[slot.index()];
        // A slot is as aligned as the stack; a larger alignment is found inside
        // a slot with room for it.
        let align = info.align.clamp(1, STACK_ALIGN);
        let align_shift = align.trailing_zeros() as u8;
        let size = info.size + info.align.saturating_sub(STACK_ALIGN);
        let size = u32::try_from(size).unwrap_or_else(|_| ice!("a slot is too large"));
        let s = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            size,
            align_shift,
        ));
        self.slots[slot.index()] = Some(s);
        s
    }

    fn block_call(&self, edge: &Edge) -> (ir::Block, Vec<BlockArg>) {
        let args = edge
            .args
            .iter()
            .map(|&a| BlockArg::Value(self.value(a)))
            .collect();
        (self.blocks[edge.block.index()], args)
    }

    fn jump(&mut self, edge: &Edge) {
        let (block, args) = self.block_call(edge);
        self.b.ins().jump(block, &args);
    }

    fn instruction(&mut self, id: mote_ir::InstId) {
        let inst = self.f.inst(id);
        let results = inst.results.clone();
        match &inst.op {
            Op::Iconst(bits) => {
                let ty = self.ty(results[0]);
                let v = self.constant(ty, *bits);
                self.set(results[0], v);
            }
            Op::Fconst(bits) => {
                let v = match self.f.ty(results[0]) {
                    Type::F32 => self
                        .b
                        .ins()
                        .f32const(ir::immediates::Ieee32::with_bits(*bits as u32)),
                    _ => self
                        .b
                        .ins()
                        .f64const(ir::immediates::Ieee64::with_bits(*bits)),
                };
                self.set(results[0], v);
            }
            Op::Null => {
                let v = self.b.ins().iconst(self.pointer, 0);
                self.set(results[0], v);
            }
            Op::FuncAddr(target) => {
                let target = self.func_ref(self.env.functions[&target.name]);
                let v = self.b.ins().func_addr(self.pointer, target);
                self.set(results[0], v);
            }
            Op::GlobalAddr(global) => {
                let symbol = &self.f.globals[global.index()].symbol;
                let data = self.env.data[symbol];
                let value = self.env.module.declare_data_in_func(data, self.b.func);
                let v = self.b.ins().symbol_value(self.pointer, value);
                self.set(results[0], v);
            }
            Op::Unary(op, a) => {
                let a_ty = self.f.ty(*a);
                let a = self.value(*a);
                let v = match op {
                    UnOp::Neg => self.b.ins().ineg(a),
                    UnOp::Not if a_ty == Type::I1 => self.b.ins().bxor_imm_u(a, 1),
                    UnOp::Not => self.b.ins().bnot(a),
                    UnOp::Fneg => self.b.ins().fneg(a),
                };
                self.set(results[0], v);
            }
            Op::Binary(op, a, b) => {
                let (a, b) = (self.value(*a), self.value(*b));
                let v = self.binary(*op, a, b);
                self.set(results[0], v);
            }
            Op::Overflow(op, a, b) => {
                let (a, b) = (self.value(*a), self.value(*b));
                let (value, flag) = match op {
                    OvfOp::AddS => self.b.ins().sadd_overflow(a, b),
                    OvfOp::AddU => self.b.ins().uadd_overflow(a, b),
                    OvfOp::SubS => self.b.ins().ssub_overflow(a, b),
                    OvfOp::SubU => self.b.ins().usub_overflow(a, b),
                    OvfOp::MulS if self.b.func.dfg.value_type(a) == types::I128 => {
                        self.smul128(a, b)
                    }
                    OvfOp::MulU if self.b.func.dfg.value_type(a) == types::I128 => {
                        self.umul128(a, b)
                    }
                    OvfOp::MulS => self.b.ins().smul_overflow(a, b),
                    OvfOp::MulU => self.b.ins().umul_overflow(a, b),
                };
                self.set(results[0], value);
                self.set(results[1], flag);
            }
            Op::ICmp(pred, a, b) => {
                let (a, b) = (self.value(*a), self.value(*b));
                let v = self.b.ins().icmp(int_cc(*pred), a, b);
                self.set(results[0], v);
            }
            Op::FCmp(pred, a, b) => {
                let (a, b) = (self.value(*a), self.value(*b));
                let v = self.b.ins().fcmp(float_cc(*pred), a, b);
                self.set(results[0], v);
            }
            Op::Select(c, a, b) => {
                let (c, a, b) = (self.value(*c), self.value(*a), self.value(*b));
                let v = self.b.ins().select(c, a, b);
                self.set(results[0], v);
            }
            Op::Cast(op, a) => {
                let from = self.f.ty(*a);
                let to = self.f.ty(results[0]);
                let a = self.value(*a);
                let v = self.cast(*op, from, to, a);
                self.set(results[0], v);
            }
            Op::Load { ptr, align } => {
                let ty = self.ty(results[0]);
                let flags = Self::flags(*align, u64::from(ty.bytes()));
                let ptr = self.value(*ptr);
                let v = self.b.ins().load(ty, flags, ptr, 0);
                self.set(results[0], v);
            }
            Op::Store { value, ptr, align } => {
                let ty = self.ty(*value);
                let flags = Self::flags(*align, u64::from(ty.bytes()));
                let (value, ptr) = (self.value(*value), self.value(*ptr));
                self.b.ins().store(flags, value, ptr, 0);
            }
            Op::Slot(slot) => {
                let align = self.f.slots[slot.index()].align;
                let slot = self.slot(*slot);
                let mut v = self.b.ins().stack_addr(self.pointer, slot, 0);
                if align > STACK_ALIGN {
                    let mask = -(align as i64);
                    let up = self.b.ins().iadd_imm_s(v, (align - 1) as i64);
                    v = self.b.ins().band_imm_s(up, mask);
                }
                self.set(results[0], v);
            }
            Op::PtrAdd { ptr, offset, .. } => {
                let (ptr, offset) = (self.value(*ptr), self.value(*offset));
                let v = self.b.ins().iadd(ptr, offset);
                self.set(results[0], v);
            }
            Op::FieldAddr {
                agg,
                ptr,
                variant,
                field,
            } => {
                let offset =
                    self.f.agg(*agg).variants[*variant as usize].fields[*field as usize].offset;
                let ptr = self.value(*ptr);
                let v = self.b.ins().iadd_imm_u(ptr, offset as i64);
                self.set(results[0], v);
            }
            Op::Memcpy { dst, src, size } => {
                let (dst, src) = (self.value(*dst), self.value(*src));
                self.b.emit_small_memory_copy(
                    self.env.config,
                    dst,
                    src,
                    *size,
                    1,
                    1,
                    true,
                    MemFlagsData::new().with_notrap(),
                );
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::MarkUninit),
                ..
            } => {}
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::Misalignment),
                args,
            } => {
                let (at, align) = (self.value(args[0]), self.value(args[1]));
                let mut at = at;
                if self.pointer != types::I64 {
                    at = self.b.ins().uextend(types::I64, at);
                }
                let mask = self.b.ins().iadd_imm_s(align, -1);
                let past = self.b.ins().band(at, mask);
                self.set(results[0], past);
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::AtomicAdd32),
                args,
            } => {
                let (at, value) = (self.value(args[0]), self.value(args[1]));
                let flags = MemFlagsData::new().with_notrap();
                let ins = self.b.ins();
                let old = ins.atomic_rmw(types::I32, flags, AtomicRmwOp::Add, at, value);
                self.set(results[0], old);
            }
            Op::Call {
                callee: Callee::Intrinsic(Intrinsic::PtrDistance),
                args,
            } => {
                let (from, to) = (self.value(args[0]), self.value(args[1]));
                let mut bytes = self.b.ins().isub(to, from);
                if self.pointer != types::I64 {
                    bytes = self.b.ins().sextend(types::I64, bytes);
                }
                self.set(results[0], bytes);
            }
            Op::Call {
                callee: Callee::Intrinsic(access),
                args,
            } if access.volatile().is_some() => {
                let at = self.value(args[0]);
                let flags = MemFlagsData::new().with_notrap();
                match access.volatile() {
                    Some((ty, false)) => {
                        let ty = clif_type(ty, self.pointer);
                        let value = self.b.ins().atomic_load(ty, flags, at);
                        self.set(results[0], value);
                    }
                    _ => {
                        let value = self.value(args[1]);
                        self.b.ins().atomic_store(flags, value, at);
                    }
                }
            }
            Op::Call { callee, args } => {
                let args: Vec<Value> = args.iter().map(|&a| self.value(a)).collect();
                let target = match callee {
                    Callee::Direct(callee) => Some(self.env.functions[&callee.name]),
                    Callee::Intrinsic(Intrinsic::SysWrite) => Some(self.env.imports.sys_write),
                    Callee::Intrinsic(Intrinsic::SysExit) => Some(self.env.imports.sys_exit),
                    Callee::Intrinsic(Intrinsic::PageMap) => Some(self.env.imports.page_map),
                    Callee::Intrinsic(Intrinsic::PageUnmap) => Some(self.env.imports.page_unmap),
                    Callee::Intrinsic(Intrinsic::PageDecommit) => {
                        Some(self.env.imports.page_decommit)
                    }
                    Callee::Intrinsic(Intrinsic::PageCommit) => Some(self.env.imports.page_commit),
                    Callee::Intrinsic(Intrinsic::HeapState) => Some(self.env.imports.heap_state),
                    Callee::Intrinsic(Intrinsic::Clock) => Some(self.env.imports.clock),
                    Callee::Intrinsic(Intrinsic::Entropy) => Some(self.env.imports.entropy),
                    Callee::Intrinsic(Intrinsic::SeedVariable) => {
                        Some(self.env.imports.seed_variable)
                    }
                    Callee::Intrinsic(_) => mote_base::ice!("an intrinsic written in place"),
                    Callee::Indirect(_) => None,
                };
                let call = match target {
                    Some(target) => {
                        let target = self.func_ref(target);
                        self.b.ins().call(target, &args)
                    }
                    None => {
                        let sig = callee.signature();
                        let sig =
                            clif_signature(&sig, self.pointer, self.b.func.signature.call_conv);
                        let sig = self.b.import_signature(sig);
                        self.b.ins().call_indirect(sig, args[0], &args[1..])
                    }
                };
                let produced = self.b.inst_results(call).to_vec();
                if produced.len() != results.len() {
                    ice!(
                        "a call gives {} values, not {}",
                        produced.len(),
                        results.len()
                    );
                }
                for (&result, value) in results.iter().zip(produced) {
                    self.set(result, value);
                }
            }
            Op::Br(edge) => self.jump(edge),
            Op::CondBr { cond, then, other } => {
                let cond = self.value(*cond);
                let (then_block, then_args) = self.block_call(then);
                let (other_block, other_args) = self.block_call(other);
                self.b
                    .ins()
                    .brif(cond, then_block, &then_args, other_block, &other_args);
            }
            Op::Switch {
                value,
                default,
                cases,
            } => {
                let ty = self.ty(*value);
                let value = self.value(*value);
                for (case, edge) in cases {
                    let next = self.b.create_block();
                    let wanted = self.constant(ty, *case);
                    let hit = self.b.ins().icmp(IntCC::Equal, value, wanted);
                    let (block, args) = self.block_call(edge);
                    self.b.ins().brif(hit, block, &args, next, &[]);
                    self.b.switch_to_block(next);
                }
                self.jump(default);
            }
            Op::Ret(values) => {
                let values: Vec<Value> = values.iter().map(|&v| self.value(v)).collect();
                self.b.ins().return_(&values);
            }
            Op::Fault { kind, operands } => self.fault(id, *kind, operands),
            Op::Unreachable => {
                self.b.ins().trap(TrapCode::unwrap_user(1));
            }
            Op::LoadAgg { .. }
            | Op::StoreAgg { .. }
            | Op::Make { .. }
            | Op::Extract { .. }
            | Op::Insert { .. }
            | Op::VariantMake { .. }
            | Op::TagOf(_)
            | Op::VariantField { .. }
            | Op::Own { .. }
            | Op::Retain { .. }
            | Op::DropValue { .. } => {
                ice!(
                    "an operation of an earlier level reaches the code generator in `{}`",
                    self.f.name
                )
            }
        }
    }

    fn binary(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        let wide = self.b.func.dfg.value_type(a) == types::I128;
        match op {
            BinOp::Add => self.b.ins().iadd(a, b),
            BinOp::Sub => self.b.ins().isub(a, b),
            BinOp::Mul => self.b.ins().imul(a, b),
            BinOp::And => self.b.ins().band(a, b),
            BinOp::Or => self.b.ins().bor(a, b),
            BinOp::Xor => self.b.ins().bxor(a, b),
            BinOp::Shl => self.b.ins().ishl(a, b),
            BinOp::Lshr => self.b.ins().ushr(a, b),
            BinOp::Ashr => self.b.ins().sshr(a, b),
            BinOp::Sdiv if wide => self.divrem128(0, a, b),
            BinOp::Udiv if wide => self.divrem128(1, a, b),
            BinOp::Srem if wide => self.divrem128(2, a, b),
            BinOp::Urem if wide => self.divrem128(3, a, b),
            BinOp::Sdiv => self.b.ins().sdiv(a, b),
            BinOp::Udiv => self.b.ins().udiv(a, b),
            BinOp::Srem => self.b.ins().srem(a, b),
            BinOp::Urem => self.b.ins().urem(a, b),
            BinOp::Fadd => self.b.ins().fadd(a, b),
            BinOp::Fsub => self.b.ins().fsub(a, b),
            BinOp::Fmul => self.b.ins().fmul(a, b),
            BinOp::Fdiv => self.b.ins().fdiv(a, b),
        }
    }

    /// The product of unsigned 128 bit integers and whether it overflowed, from
    /// the products of their halves. Cranelift has no such instruction.
    fn umul128(&mut self, a: Value, b: Value) -> (Value, Value) {
        let (a_low, a_high) = self.b.ins().isplit(a);
        let (b_low, b_high) = self.b.ins().isplit(b);
        let low = self.b.ins().imul(a_low, b_low);
        let mut high = self.b.ins().umulhi(a_low, b_low);
        let a_set = self.b.ins().icmp_imm_u(IntCC::NotEqual, a_high, 0);
        let b_set = self.b.ins().icmp_imm_u(IntCC::NotEqual, b_high, 0);
        let mut over = self.b.ins().band(a_set, b_set);
        // Each cross product is added to the high half and may not exceed it.
        for (x, y) in [(a_high, b_low), (b_high, a_low)] {
            let past = self.b.ins().umulhi(x, y);
            let past = self.b.ins().icmp_imm_u(IntCC::NotEqual, past, 0);
            let cross = self.b.ins().imul(x, y);
            let (sum, carry) = self.b.ins().uadd_overflow(high, cross);
            high = sum;
            over = self.b.ins().bor(over, past);
            over = self.b.ins().bor(over, carry);
        }
        (self.b.ins().iconcat(low, high), over)
    }

    /// `umul128` of the magnitudes, with the sign put back. A magnitude of
    /// 2^127 fits only when the product is negative.
    fn smul128(&mut self, a: Value, b: Value) -> (Value, Value) {
        let (_, a_high) = self.b.ins().isplit(a);
        let (_, b_high) = self.b.ins().isplit(b);
        let a_negative = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, a_high, 0);
        let b_negative = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, b_high, 0);
        let a_negated = self.b.ins().ineg(a);
        let b_negated = self.b.ins().ineg(b);
        let a = self.b.ins().select(a_negative, a_negated, a);
        let b = self.b.ins().select(b_negative, b_negated, b);
        let (magnitude, over) = self.umul128(a, b);
        let negative = self.b.ins().bxor(a_negative, b_negative);
        let (low, high) = self.b.ins().isplit(magnitude);
        let top = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, high, 0);
        let positive = self.b.ins().bxor_imm_u(negative, 1);
        let low_set = self.b.ins().icmp_imm_u(IntCC::NotEqual, low, 0);
        let past_min = self.b.ins().icmp_imm_s(IntCC::NotEqual, high, i64::MIN);
        let beyond = self.b.ins().bor(low_set, past_min);
        let beyond = self.b.ins().bor(positive, beyond);
        let beyond = self.b.ins().band(top, beyond);
        let over = self.b.ins().bor(over, beyond);
        let negated = self.b.ins().ineg(magnitude);
        let value = self.b.ins().select(negative, negated, magnitude);
        (value, over)
    }

    /// Calls the runtime for the division of 128 bit integers.
    fn divrem128(&mut self, op: i64, a: Value, b: Value) -> Value {
        let slot =
            self.b
                .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
        let out = self.b.ins().stack_addr(self.pointer, slot, 0);
        let (a_low, a_high) = self.b.ins().isplit(a);
        let (b_low, b_high) = self.b.ins().isplit(b);
        let op = self.b.ins().iconst(types::I64, op);
        let target = self.func_ref(self.env.imports.int128_divrem);
        self.b
            .ins()
            .call(target, &[op, a_low, a_high, b_low, b_high, out]);
        self.b
            .ins()
            .load(types::I128, MemFlagsData::trusted(), out, 0)
    }

    fn cast(&mut self, op: CastOp, from: Type, to: Type, a: Value) -> Value {
        let to_ty = clif_type(to, self.pointer);
        match op {
            CastOp::Zext | CastOp::Trunc
                if self.b.func.dfg.value_type(a) == to_ty && to != Type::I1 =>
            {
                a
            }
            CastOp::Sext if from == Type::I1 && to_ty == types::I8 => self.b.ins().ineg(a),
            CastOp::Zext => self.b.ins().uextend(to_ty, a),
            CastOp::Sext => self.b.ins().sextend(to_ty, a),
            CastOp::Trunc if to == Type::I1 => {
                let low = if self.b.func.dfg.value_type(a) == types::I8 {
                    a
                } else {
                    self.b.ins().ireduce(types::I8, a)
                };
                self.b.ins().band_imm_u(low, 1)
            }
            CastOp::Trunc => self.b.ins().ireduce(to_ty, a),
            CastOp::Bitcast => {
                let from_ty = clif_type(from, self.pointer);
                if from_ty == to_ty {
                    a
                } else {
                    self.b.ins().bitcast(to_ty, MemFlagsData::new(), a)
                }
            }
            CastOp::Sitofp if from == Type::I128 => self.int128_to_float(to_ty, a, true),
            CastOp::Uitofp if from == Type::I128 => self.int128_to_float(to_ty, a, false),
            CastOp::FptosiSat if to == Type::I128 => self.float_to_int128(a, true),
            CastOp::FptouiSat if to == Type::I128 => self.float_to_int128(a, false),
            CastOp::Sitofp => {
                let a = self.widen(from, a, true);
                self.b.ins().fcvt_from_sint(to_ty, a)
            }
            CastOp::Uitofp => {
                let a = self.widen(from, a, false);
                self.b.ins().fcvt_from_uint(to_ty, a)
            }
            CastOp::FptosiSat => self.float_to_int(to, to_ty, a, true),
            CastOp::FptouiSat => self.float_to_int(to, to_ty, a, false),
            CastOp::Fpext => self.b.ins().fpromote(to_ty, a),
            CastOp::Fptrunc => self.b.ins().fdemote(to_ty, a),
        }
    }

    /// Rounds a 128 bit integer to the nearest float, ties to even. Cranelift
    /// has no such instruction.
    fn int128_to_float(&mut self, to_ty: types::Type, a: Value, signed: bool) -> Value {
        let (_, high) = self.b.ins().isplit(a);
        let negative = if signed {
            self.b.ins().icmp_imm_s(IntCC::SignedLessThan, high, 0)
        } else {
            self.b.ins().iconst(types::I8, 0)
        };
        let negated = self.b.ins().ineg(a);
        let magnitude = self.b.ins().select(negative, negated, a);

        // The top 64 bits are converted, and their lowest bit records whether
        // any bit below them is set, so that the one rounding is correct.
        let (_, high) = self.b.ins().isplit(magnitude);
        let zeros = self.b.ins().clz(high);
        let width = self.b.ins().iconst(types::I64, 64);
        let shift = self.b.ins().isub(width, zeros);
        let kept = self.b.ins().ushr(magnitude, shift);
        let back = self.b.ins().ishl(kept, shift);
        let inexact = self.b.ins().icmp(IntCC::NotEqual, back, magnitude);
        let sticky = self.b.ins().uextend(types::I64, inexact);
        let (top, _) = self.b.ins().isplit(kept);
        let top = self.b.ins().bor(top, sticky);
        let top = self.b.ins().fcvt_from_uint(to_ty, top);

        // 2^shift, made from its bits.
        let scale = if to_ty == types::F32 {
            let exponent = self.b.ins().iadd_imm_s(shift, 127);
            let bits = self.b.ins().ishl_imm_u(exponent, 23);
            let bits = self.b.ins().ireduce(types::I32, bits);
            self.b.ins().bitcast(to_ty, MemFlagsData::new(), bits)
        } else {
            let exponent = self.b.ins().iadd_imm_s(shift, 1023);
            let bits = self.b.ins().ishl_imm_u(exponent, 52);
            self.b.ins().bitcast(to_ty, MemFlagsData::new(), bits)
        };
        let value = self.b.ins().fmul(top, scale);
        let opposite = self.b.ins().fneg(value);
        self.b.ins().select(negative, opposite, value)
    }

    /// A saturating conversion to a 128 bit integer, made from the two 64 bit
    /// halves of the magnitude. NaN gives 0.
    fn float_to_int128(&mut self, a: Value, signed: bool) -> Value {
        let a = if self.b.func.dfg.value_type(a) == types::F32 {
            self.b.ins().fpromote(types::F64, a)
        } else {
            a
        };
        let two_64 = self.f64_power_of_two(64);
        let inverse = self.f64_power_of_two(-64);
        let magnitude = self.b.ins().fabs(a);
        let scaled = self.b.ins().fmul(magnitude, inverse);
        // Zero when the magnitude is below 2^64.
        let high = self.b.ins().fcvt_to_uint_sat(types::I64, scaled);
        let whole = self.b.ins().fcvt_from_uint(types::F64, high);
        let taken = self.b.ins().fmul(whole, two_64);
        let rest = self.b.ins().fsub(magnitude, taken);
        let low = self.b.ins().fcvt_to_uint_sat(types::I64, rest);
        let value = self.b.ins().iconcat(low, high);

        let zero = self.f64_const(0.0);
        let negative = self.b.ins().fcmp(FloatCC::LessThan, a, zero);
        if signed {
            let limit = self.f64_power_of_two(127);
            let past = self
                .b
                .ins()
                .fcmp(FloatCC::GreaterThanOrEqual, magnitude, limit);
            let negated = self.b.ins().ineg(value);
            let value = self.b.ins().select(negative, negated, value);
            let min = self.constant(types::I128, 1 << 127);
            let max = self.constant(types::I128, u128::MAX >> 1);
            let end = self.b.ins().select(negative, min, max);
            self.b.ins().select(past, end, value)
        } else {
            let limit = self.f64_power_of_two(128);
            let past = self
                .b
                .ins()
                .fcmp(FloatCC::GreaterThanOrEqual, magnitude, limit);
            let max = self.constant(types::I128, u128::MAX);
            let value = self.b.ins().select(past, max, value);
            let none = self.constant(types::I128, 0);
            self.b.ins().select(negative, none, value)
        }
    }

    fn f64_const(&mut self, value: f64) -> Value {
        self.b
            .ins()
            .f64const(ir::immediates::Ieee64::with_bits(value.to_bits()))
    }

    fn f64_power_of_two(&mut self, exponent: i32) -> Value {
        self.f64_const(2f64.powi(exponent))
    }

    /// Widens an integer narrower than 32 bits, which the conversions do not take.
    fn widen(&mut self, ty: Type, a: Value, signed: bool) -> Value {
        match ty {
            Type::I1 | Type::I8 | Type::I16 if signed => self.b.ins().sextend(types::I32, a),
            Type::I1 | Type::I8 | Type::I16 => self.b.ins().uextend(types::I32, a),
            _ => a,
        }
    }

    /// A conversion that saturates; the results narrower than 32 bits are
    /// converted wide, clamped and cut.
    fn float_to_int(&mut self, to: Type, to_ty: types::Type, a: Value, signed: bool) -> Value {
        let narrow = matches!(to, Type::I1 | Type::I8 | Type::I16);
        if !narrow {
            return if signed {
                self.b.ins().fcvt_to_sint_sat(to_ty, a)
            } else {
                self.b.ins().fcvt_to_uint_sat(to_ty, a)
            };
        }
        let bits = to_ty.bits();
        let wide = if signed {
            self.b.ins().fcvt_to_sint_sat(types::I32, a)
        } else {
            self.b.ins().fcvt_to_uint_sat(types::I32, a)
        };
        let clamped = if signed {
            let low = self.b.ins().iconst(types::I32, -(1i64 << (bits - 1)));
            let high = self.b.ins().iconst(types::I32, (1i64 << (bits - 1)) - 1);
            let above = self.b.ins().smax(wide, low);
            self.b.ins().smin(above, high)
        } else {
            let high = self.b.ins().iconst(types::I32, (1i64 << bits) - 1);
            self.b.ins().umin(wide, high)
        };
        self.b.ins().ireduce(to_ty, clamped)
    }

    fn fault(&mut self, id: mote_ir::InstId, kind: FaultKind, operands: &[ValueId]) {
        let loc = self.f.inst(id).loc.map(|l| self.f.locs[l.index()]);
        let site = FaultSite {
            function: self.f.name.clone(),
            kind,
            location: loc.map(|l| (self.env.locate)(l)),
        };
        let site = match &mut *self.env.sites {
            Sites::Memory(sites) => {
                let site = Box::new(site);
                let address = &*site as *const FaultSite as usize;
                sites.push(site);
                self.b.ins().iconst(self.pointer, address as i64)
            }
            Sites::Object(sites) => {
                let name = format!(".fault{}", sites.len());
                let id = match self
                    .env
                    .module
                    .declare_data(&name, Linkage::Local, false, false)
                {
                    Ok(id) => id,
                    Err(error) => ice!("declaring `{name}` failed: {error}"),
                };
                sites.push((id, site));
                let value = self.env.module.declare_data_in_func(id, self.b.func);
                self.b.ins().symbol_value(self.pointer, value)
            }
        };
        let mut passed = Vec::with_capacity(2);
        for &operand in operands.iter().take(2) {
            passed.push(self.fault_operand(operand));
        }
        while passed.len() < 2 {
            passed.push(self.b.ins().iconst(types::I64, 0));
        }
        let target = self.func_ref(self.env.imports.fault);
        self.b.ins().call(target, &[site, passed[0], passed[1]]);
        self.b.ins().trap(TrapCode::unwrap_user(2));
    }

    /// An operand of a fault, zero extended or cut to 64 bits.
    fn fault_operand(&mut self, v: ValueId) -> Value {
        let ty = self.ty(v);
        let value = self.value(v);
        if ty == types::I64 || ty == self.pointer {
            value
        } else if ty == types::I128 {
            self.b.ins().ireduce(types::I64, value)
        } else if ty.is_int() {
            self.b.ins().uextend(types::I64, value)
        } else {
            ice!("a fault takes a {ty} operand")
        }
    }
}

fn int_cc(pred: IntPred) -> IntCC {
    match pred {
        IntPred::Eq => IntCC::Equal,
        IntPred::Ne => IntCC::NotEqual,
        IntPred::Slt => IntCC::SignedLessThan,
        IntPred::Sle => IntCC::SignedLessThanOrEqual,
        IntPred::Sgt => IntCC::SignedGreaterThan,
        IntPred::Sge => IntCC::SignedGreaterThanOrEqual,
        IntPred::Ult => IntCC::UnsignedLessThan,
        IntPred::Ule => IntCC::UnsignedLessThanOrEqual,
        IntPred::Ugt => IntCC::UnsignedGreaterThan,
        IntPred::Uge => IntCC::UnsignedGreaterThanOrEqual,
    }
}

fn float_cc(pred: FloatPred) -> FloatCC {
    match pred {
        FloatPred::Oeq => FloatCC::Equal,
        FloatPred::One => FloatCC::OrderedNotEqual,
        FloatPred::Olt => FloatCC::LessThan,
        FloatPred::Ole => FloatCC::LessThanOrEqual,
        FloatPred::Ogt => FloatCC::GreaterThan,
        FloatPred::Oge => FloatCC::GreaterThanOrEqual,
        FloatPred::Ord => FloatCC::Ordered,
        FloatPred::Uno => FloatCC::Unordered,
        FloatPred::Ueq => FloatCC::UnorderedOrEqual,
        FloatPred::Une => FloatCC::NotEqual,
        FloatPred::Ult => FloatCC::UnorderedOrLessThan,
        FloatPred::Ule => FloatCC::UnorderedOrLessThanOrEqual,
        FloatPred::Ugt => FloatCC::UnorderedOrGreaterThan,
        FloatPred::Uge => FloatCC::UnorderedOrGreaterThanOrEqual,
    }
}
