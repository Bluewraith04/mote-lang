//! Runs functions at level L1, within limits.
//!
//! Calls are kept on a stack of frames, so a deep recursion of the program
//! does not recurse here.

use std::rc::Rc;
use std::sync::Arc;

use mote_base::FxHashMap;
use mote_base::{Code, Diag, Limits, Span};
use mote_db::Cx;
use mote_types::Ty;
use mote_types::comptime::{CompileOp, ConstValue};

use super::memory::{Blob, Ptr};
use super::value::{Heap, STRING_BYTES, string_object};
use crate::fault::fault_message;
use crate::ir::Intrinsic;
use crate::ir::{
    AggId, BinOp, BlockId, CastOp, Edge, FieldKind, FloatPred, Function, IntPred, Op, OvfOp, Tag,
    Type, UnOp, ValueId,
};

/// The frames a report of an error lists.
const BACKTRACE: usize = 20;
/// The steps between two looks at whether the evaluation is still wanted.
const CANCEL_EVERY: u64 = 4096;

#[derive(Clone, Debug)]
pub enum V {
    /// Integers, booleans, characters, the bits of floats, and null.
    Int(u128),
    Ptr(Ptr),
    Agg(Rc<Blob>),
}

/// What a name a function calls stands for.
pub enum Target {
    Function(Arc<Function>),
    /// A value computed on its own, such as a constant.
    Value(ConstValue, Ty),
    /// An operation on lists or strings; `size` and `aggregate` describe an
    /// element.
    Operation {
        op: CompileOp,
        size: u64,
        aggregate: bool,
    },
}

/// Finds what a called name stands for. `None` when it has errors, which are
/// reported where it is written.
pub trait Loader {
    fn load(&mut self, name: &str) -> Option<Target>;
    /// Puts a value in the memory of the evaluation.
    fn make(&mut self, value: &ConstValue, ty: Ty, memory: &mut Memory) -> Option<V>;
}

/// Why an evaluation stopped.
enum Stop {
    Fault(String),
    Steps,
    Memory,
    Depth,
    /// An operation that reaches outside the program.
    Outside(&'static str),
    /// A read or write that no run time program may do either.
    Invalid(&'static str),
    Address,
    /// The reason was reported elsewhere.
    Reported,
}

struct Allocation {
    blob: Blob,
    live: bool,
    /// Part of the program, never written or freed.
    fixed: bool,
}

/// Every byte an evaluation has.
pub struct Memory {
    allocations: Vec<Allocation>,
    /// The bytes of the live allocations.
    used: u64,
    limit: u64,
    over: bool,
    strings: FxHashMap<Arc<str>, Ptr>,
    /// Elements that lists share: a list sees the first of one.
    buffers: Vec<Vec<Blob>>,
    /// The buffer and length of each list handle.
    lists: Vec<(usize, usize)>,
}

impl Memory {
    pub fn new(limit: u64) -> Memory {
        Memory {
            allocations: Vec::new(),
            used: 0,
            limit,
            over: false,
            strings: FxHashMap::default(),
            buffers: Vec::new(),
            lists: Vec::new(),
        }
    }

    fn charge(&mut self, size: u64) -> Option<()> {
        match self.used.checked_add(size) {
            Some(used) if used <= self.limit => {
                self.used = used;
                Some(())
            }
            _ => {
                self.over = true;
                None
            }
        }
    }

    fn add(&mut self, blob: Blob, fixed: bool) -> Ptr {
        self.allocations.push(Allocation {
            blob,
            live: true,
            fixed,
        });
        Ptr {
            alloc: self.allocations.len() as u64 - 1,
            offset: 0,
        }
    }

    fn allocate(&mut self, size: u64) -> Option<Ptr> {
        self.charge(size)?;
        Some(self.add(Blob::zeroed(size), false))
    }

    /// A page call: new zeroed memory, or a change to what a call gave.
    fn pages(&mut self, call: Intrinsic, args: &[V]) -> Result<Option<V>, Stop> {
        if let (Intrinsic::PageMap, [V::Int(size)]) = (call, args) {
            let size = u64::try_from(*size).map_err(|_| Stop::Memory)?;
            return Ok(Some(V::Ptr(self.allocate(size).ok_or(Stop::Memory)?)));
        }
        let [V::Ptr(at), V::Int(size)] = *args else {
            return Err(Stop::Invalid("a page call of a null or made up pointer"));
        };
        let size = u64::try_from(size).map_err(|_| Stop::Memory)?;
        match call {
            Intrinsic::PageUnmap => {
                if at.offset != 0 || self.at(at, size)?.blob.bytes.len() as u64 != size {
                    return Err(Stop::Invalid("a free with another layout"));
                }
                self.free(at);
                Ok(None)
            }
            Intrinsic::PageDecommit => {
                self.at_mut(at, size)?.write(at.offset, &Blob::zeroed(size));
                Ok(None)
            }
            _ => Ok(Some(V::Int(1))),
        }
    }

    fn free(&mut self, ptr: Ptr) {
        if let Some(a) = self.allocations.get_mut(ptr.alloc as usize) {
            a.live = false;
            self.used -= a.blob.bytes.len() as u64;
            a.blob = Blob::default();
        }
    }

    /// The bytes of the allocation of `ptr`; any length for a pointer to none.
    fn length(&self, ptr: Ptr) -> u64 {
        let found = self.allocations.get(ptr.alloc as usize);
        found.map_or(u64::MAX, |a| a.blob.bytes.len() as u64)
    }

    fn at(&self, ptr: Ptr, size: u64) -> Result<&Allocation, Stop> {
        let found = self
            .allocations
            .get(ptr.alloc as usize)
            .ok_or(Stop::Invalid("a pointer to nothing"))?;
        if !found.live {
            return Err(Stop::Invalid("a use of freed memory"));
        }
        if !found.blob.holds(ptr.offset, size) {
            return Err(Stop::Invalid("an access outside its allocation"));
        }
        Ok(found)
    }

    fn at_mut(&mut self, ptr: Ptr, size: u64) -> Result<&mut Blob, Stop> {
        if self.at(ptr, size)?.fixed {
            return Err(Stop::Invalid("a write to constant data"));
        }
        Ok(&mut self.allocations[ptr.alloc as usize].blob)
    }
}

impl Heap for Memory {
    fn string(&mut self, text: &Arc<str>) -> Option<Ptr> {
        if let Some(&known) = self.strings.get(text) {
            return Some(known);
        }
        let bytes = string_object(text);
        self.charge(bytes.len() as u64)?;
        let ptr = self.add(
            Blob {
                bytes,
                ptrs: Default::default(),
                width: 0,
                holes: Default::default(),
            },
            true,
        );
        self.strings.insert(Arc::clone(text), ptr);
        Some(ptr)
    }

    fn list(&mut self, items: Vec<Blob>) -> Option<u64> {
        self.charge(items.iter().map(|b| b.bytes.len() as u64).sum())?;
        let length = items.len();
        self.buffers.push(items);
        Some(self.handle(self.buffers.len() - 1, length))
    }

    fn array(&mut self, items: Vec<Blob>, stride: u64) -> Option<Ptr> {
        let size = stride.checked_mul(items.len() as u64)?;
        self.charge(size)?;
        let mut blob = Blob::zeroed(size);
        for (at, item) in items.iter().enumerate() {
            blob.write(stride * at as u64, item);
        }
        Some(self.add(blob, true))
    }

    fn read_array(&self, ptr: Ptr, stride: u64, count: u64) -> Option<Vec<Blob>> {
        let found = self.at(ptr, stride.checked_mul(count)?).ok()?;
        let items = (0..count).map(|at| found.blob.slice(ptr.offset + stride * at, stride));
        Some(items.collect())
    }

    fn read_string(&self, ptr: Ptr, length: Option<u64>) -> Option<Arc<str>> {
        let (from, length) = match length {
            Some(length) => (ptr, length),
            None => {
                let header = self.at(ptr, STRING_BYTES).ok()?;
                let length = header.blob.int(ptr.offset + 16, 8) as u64;
                let from = Ptr {
                    offset: ptr.offset + STRING_BYTES,
                    ..ptr
                };
                (from, length)
            }
        };
        let found = self.at(from, length).ok()?;
        let at = from.offset as usize;
        let bytes = &found.blob.bytes[at..at + length as usize];
        std::str::from_utf8(bytes).ok().map(Arc::from)
    }

    fn read_list(&self, handle: u64) -> Option<Vec<Blob>> {
        let &(buffer, length) = self.lists.get(handle as usize)?;
        Some(self.buffers[buffer][..length].to_vec())
    }
}

struct Frame {
    function: Arc<Function>,
    values: Vec<V>,
    block: BlockId,
    /// The instruction of the block to run next.
    next: usize,
    slots: Vec<Ptr>,
}

impl Frame {
    fn get(&self, value: ValueId) -> &V {
        &self.values[value.index()]
    }

    /// The bits of an integer or a float.
    fn int(&self, value: ValueId) -> Result<u128, Stop> {
        match self.get(value) {
            V::Int(v) => Ok(*v),
            V::Ptr(_) => Err(Stop::Address),
            V::Agg(_) => mote_base::ice!("an aggregate where a scalar is read"),
        }
    }

    fn ptr(&self, value: ValueId) -> Result<Ptr, Stop> {
        match self.get(value) {
            V::Ptr(p) => Ok(*p),
            _ => Err(Stop::Invalid("a use of a null or made up pointer")),
        }
    }

    fn agg(&self, value: ValueId) -> Rc<Blob> {
        match self.get(value) {
            V::Agg(blob) => Rc::clone(blob),
            _ => mote_base::ice!("a scalar where an aggregate is read"),
        }
    }
}

struct Machine<'a, 'cx> {
    cx: &'a Cx<'cx>,
    loader: &'a mut dyn Loader,
    memory: Memory,
    frames: Vec<Frame>,
    functions: FxHashMap<String, Arc<Function>>,
    /// What was written to standard error, which a fault takes as its text.
    said: String,
    /// The functions whose address was taken.
    code: Vec<String>,
    /// The allocation of each global, by its symbol.
    globals: FxHashMap<String, Ptr>,
    steps: u64,
    limits: Limits,
}

/// Runs a function without parameters. Gives its result and the memory it
/// refers to, or what went wrong; no diagnostics stand for errors reported
/// elsewhere. `at` is the expression that asked.
pub fn run(
    cx: &Cx<'_>,
    loader: &mut dyn Loader,
    entry: Arc<Function>,
    at: Span,
) -> Result<(Option<V>, Memory), Option<Box<Diag>>> {
    let limits = *cx.limits();
    let mut machine = Machine {
        cx,
        loader,
        memory: Memory::new(limits.comptime_memory),
        frames: Vec::new(),
        functions: FxHashMap::default(),
        code: Vec::new(),
        said: String::new(),
        globals: FxHashMap::default(),
        steps: 0,
        limits,
    };
    let result = machine
        .enter(entry, Vec::new())
        .and_then(|()| machine.run())
        .and_then(|value| match machine.said.is_empty() {
            true => Ok(value),
            false => Err(Stop::Outside("input and output")),
        });
    match result {
        Ok(value) => Ok((value, machine.memory)),
        Err(stop) => Err(machine.report(stop, at).map(Box::new)),
    }
}

impl Machine<'_, '_> {
    fn enter(&mut self, function: Arc<Function>, args: Vec<V>) -> Result<(), Stop> {
        if self.frames.len() as u32 >= self.limits.comptime_depth {
            return Err(Stop::Depth);
        }
        let mut values = vec![V::Int(0); function.values.len()];
        let Some(entry) = function.blocks.first() else {
            mote_base::ice!("a function without blocks");
        };
        for (&param, arg) in entry.params.iter().zip(args) {
            values[param.index()] = arg;
        }
        self.frames.push(Frame {
            function,
            values,
            block: BlockId(0),
            next: 0,
            slots: Vec::new(),
        });
        Ok(())
    }

    fn run(&mut self) -> Result<Option<V>, Stop> {
        loop {
            self.steps += 1;
            if self.steps > self.limits.comptime_steps {
                return Err(Stop::Steps);
            }
            if self.steps.is_multiple_of(CANCEL_EVERY) {
                self.cx.check_cancelled();
            }
            let Some(frame) = self.frames.last_mut() else {
                mote_base::ice!("an evaluation without a frame");
            };
            let function = Arc::clone(&frame.function);
            let block = &function.blocks[frame.block.index()];
            let id = match block.insts.get(frame.next) {
                Some(&id) => id,
                None => block
                    .term
                    .unwrap_or_else(|| mote_base::ice!("a block without a terminator")),
            };
            frame.next += 1;
            let inst = function.inst(id);
            match &inst.op {
                Op::Call { callee, args } => {
                    let mut args: Vec<V> = args.iter().map(|&a| frame.get(a).clone()).collect();
                    let name = match callee {
                        crate::ir::Callee::Direct(callee) => callee.name.clone(),
                        crate::ir::Callee::Indirect(_) => {
                            // A function address is one more than its place
                            // in `code`.
                            let at = match args.remove(0) {
                                V::Int(at) => (at as usize).checked_sub(1),
                                _ => None,
                            };
                            let Some(name) = at.and_then(|at| self.code.get(at)) else {
                                return Err(Stop::Invalid("a call of no function"));
                            };
                            name.clone()
                        }
                        crate::ir::Callee::Intrinsic(crate::ir::Intrinsic::PtrDistance) => {
                            let [V::Ptr(from), V::Ptr(to)] = args[..] else {
                                return Err(Stop::Invalid("a use of a null or made up pointer"));
                            };
                            if from.alloc != to.alloc {
                                return Err(Stop::Invalid("a distance between two allocations"));
                            }
                            let bytes = i128::from(to.offset) - i128::from(from.offset);
                            let bytes = bytes as u128 & mask(64);
                            self.give(&function, id.index(), Some(V::Int(bytes)));
                            continue;
                        }
                        crate::ir::Callee::Intrinsic(
                            intrinsic @ (crate::ir::Intrinsic::PageMap
                            | crate::ir::Intrinsic::PageUnmap
                            | crate::ir::Intrinsic::PageDecommit
                            | crate::ir::Intrinsic::PageCommit),
                        ) => {
                            let value = self.memory.pages(*intrinsic, &args)?;
                            self.give(&function, id.index(), value);
                            continue;
                        }
                        crate::ir::Callee::Intrinsic(
                            crate::ir::Intrinsic::HeapState
                            | crate::ir::Intrinsic::Clock
                            | crate::ir::Intrinsic::AtomicAdd32,
                        ) => return Err(Stop::Outside("the heap of the running program")),
                        crate::ir::Callee::Intrinsic(crate::ir::Intrinsic::MarkUninit) => {
                            let [V::Ptr(at), V::Int(size)] = args[..] else {
                                return Err(Stop::Invalid("a use of a null or made up pointer"));
                            };
                            let size = u64::try_from(size).map_err(|_| Stop::Memory)?;
                            self.memory.at_mut(at, size)?.empty(at.offset, size);
                            continue;
                        }
                        crate::ir::Callee::Intrinsic(crate::ir::Intrinsic::Misalignment) => {
                            let [V::Ptr(at), V::Int(align)] = args[..] else {
                                return Err(Stop::Invalid("a use of a null or made up pointer"));
                            };
                            // Every allocation is aligned for any type.
                            let past = u128::from(at.offset) & align.wrapping_sub(1);
                            self.give(&function, id.index(), Some(V::Int(past)));
                            continue;
                        }
                        crate::ir::Callee::Intrinsic(access) if access.volatile().is_some() => {
                            let [V::Ptr(at), ..] = args[..] else {
                                return Err(Stop::Invalid("a use of a null or made up pointer"));
                            };
                            let Some((ty, store)) = access.volatile() else {
                                return Err(Stop::Invalid("an access that is not volatile"));
                            };
                            let size = ty.size(function.pointer_bits).unwrap_or(0);
                            let value = if store {
                                let blob = self.memory.at_mut(at, size)?;
                                put(blob, at.offset, size, &args[1]);
                                None
                            } else {
                                let blob = &self.memory.at(at, size)?.blob;
                                Some(scalar(blob, at.offset, size)?)
                            };
                            self.give(&function, id.index(), value);
                            continue;
                        }
                        crate::ir::Callee::Intrinsic(intrinsic) => {
                            // Standard error is kept for the fault that
                            // follows; nothing else leaves the sandbox.
                            let (
                                crate::ir::Intrinsic::SysWrite,
                                [V::Int(2), V::Int(length), V::Ptr(data)],
                            ) = (intrinsic, &args[..])
                            else {
                                return Err(Stop::Outside("input and output"));
                            };
                            let (length, data) = (*length, *data);
                            let text = self
                                .memory
                                .read_string(data, Some(length as u64))
                                .ok_or(Stop::Invalid("a write of no text"))?;
                            self.said.push_str(&text);
                            self.give(&function, id.index(), Some(V::Int(length)));
                            continue;
                        }
                    };
                    self.call(&function, id.index(), name, args)?;
                }
                Op::Retain { ptr, glue } | Op::DropValue { ptr, glue, .. } => {
                    let args = vec![frame.get(*ptr).clone()];
                    self.call(&function, id.index(), glue.name.clone(), args)?;
                }
                Op::Ret(values) => {
                    let value = values.first().map(|&v| frame.get(v).clone());
                    let Some(done) = self.frames.pop() else {
                        mote_base::ice!("a return without a frame");
                    };
                    for slot in done.slots {
                        self.memory.free(slot);
                    }
                    let Some(caller) = self.frames.last_mut() else {
                        return Ok(value);
                    };
                    let calling = Arc::clone(&caller.function);
                    let block = &calling.blocks[caller.block.index()];
                    let call = block.insts[caller.next - 1];
                    self.give(&calling, call.index(), value);
                }
                Op::Br(edge) => jump(frame, &function, edge),
                Op::CondBr { cond, then, other } => {
                    let edge = if frame.int(*cond)? != 0 { then } else { other };
                    jump(frame, &function, edge);
                }
                Op::Switch {
                    value,
                    default,
                    cases,
                } => {
                    let found = frame.int(*value)?;
                    let edge = cases
                        .iter()
                        .find(|(case, _)| *case == found)
                        .map_or(default, |(_, edge)| edge);
                    jump(frame, &function, edge);
                }
                Op::Fault { kind, operands } => {
                    let operand = match operands.first() {
                        Some(&v) => frame.int(v)? as u64,
                        None => 0,
                    };
                    let message = if *kind == crate::ir::FaultKind::Reported {
                        let said = std::mem::take(&mut self.said);
                        said.trim_start_matches("fault: ").trim_end().to_string()
                    } else {
                        fault_message(*kind, operand)
                    };
                    return Err(Stop::Fault(message));
                }
                Op::Unreachable => return Err(Stop::Invalid("code that cannot run was reached")),
                _ => self.step(&function, id.index())?,
            }
        }
    }

    /// Runs what `name` stands for, for the instruction `inst` of `function`.
    fn call(
        &mut self,
        function: &Function,
        inst: usize,
        name: String,
        args: Vec<V>,
    ) -> Result<(), Stop> {
        let target = match self.functions.get(&name) {
            Some(known) => Target::Function(Arc::clone(known)),
            None => self.loader.load(&name).ok_or(Stop::Reported)?,
        };
        match target {
            Target::Function(next) => {
                self.functions
                    .entry(name)
                    .or_insert_with(|| Arc::clone(&next));
                self.enter(next, args)?;
            }
            Target::Operation {
                op,
                size,
                aggregate,
            } => {
                let pointer = u64::from(function.pointer_bits / 8);
                let element = Element {
                    size,
                    aggregate,
                    pointer,
                };
                let value = self.memory.operate(op, &args, element)?;
                self.give(function, inst, value);
            }
            Target::Value(value, ty) => {
                let value = self.loader.make(&value, ty, &mut self.memory);
                if self.memory.over {
                    return Err(Stop::Memory);
                }
                let value = value.ok_or(Stop::Reported)?;
                self.give(function, inst, Some(value));
            }
        }
        Ok(())
    }

    /// Sets the result of an instruction of the top frame.
    fn give(&mut self, function: &Function, inst: usize, value: Option<V>) {
        if let Some(frame) = self.frames.last_mut()
            && let (Some(&result), Some(value)) = (function.insts[inst].results.first(), value)
        {
            frame.values[result.index()] = value;
        }
    }

    /// An instruction that stays in its block.
    fn step(&mut self, function: &Function, inst: usize) -> Result<(), Stop> {
        let inst = &function.insts[inst];
        let Some(frame) = self.frames.last_mut() else {
            mote_base::ice!("an instruction without a frame");
        };
        let pointer = u64::from(function.pointer_bits / 8);
        let size_of = |ty: Type| match ty {
            Type::Agg(id) => function.agg(id).size,
            ty => ty.size(function.pointer_bits).unwrap_or(0),
        };
        let result = inst.results.first().copied();
        let result_ty = result.map(|r| function.ty(r));
        let width = |ty: Type| ty.bits().unwrap_or(function.pointer_bits.into());
        let value = match &inst.op {
            Op::Iconst(v) => Some(V::Int(*v & mask(width(result_ty.unwrap_or(Type::I64))))),
            Op::Fconst(bits) => Some(V::Int(u128::from(*bits))),
            Op::Null => Some(V::Int(0)),
            Op::FuncAddr(target) => {
                let at = match self.code.iter().position(|n| *n == target.name) {
                    Some(at) => at,
                    None => {
                        self.code.push(target.name.clone());
                        self.code.len() - 1
                    }
                };
                Some(V::Int(at as u128 + 1))
            }
            Op::GlobalAddr(id) => {
                let global = &function.globals[id.index()];
                let ptr = match self.globals.get(&global.symbol) {
                    Some(&known) => known,
                    None => {
                        self.memory
                            .charge(global.bytes.len() as u64)
                            .ok_or(Stop::Memory)?;
                        let blob = Blob {
                            bytes: global.bytes.clone(),
                            ptrs: Default::default(),
                            width: 0,
                            holes: Default::default(),
                        };
                        let ptr = self.memory.add(blob, true);
                        self.globals.insert(global.symbol.clone(), ptr);
                        ptr
                    }
                };
                Some(V::Ptr(ptr))
            }
            Op::Unary(op, a) => {
                let bits = frame.int(*a)?;
                let ty = function.ty(*a);
                Some(V::Int(match op {
                    UnOp::Neg => bits.wrapping_neg() & mask(width(ty)),
                    UnOp::Not => !bits & mask(width(ty)),
                    UnOp::Fneg => float_bits(-float(bits, ty), ty),
                }))
            }
            Op::Binary(op, a, b) => {
                let ty = function.ty(*a);
                Some(V::Int(binary(
                    *op,
                    frame.int(*a)?,
                    frame.int(*b)?,
                    ty,
                    width(ty),
                )?))
            }
            Op::Overflow(op, a, b) => {
                let bits = width(function.ty(*a));
                let (wrapped, over) = overflow(*op, frame.int(*a)?, frame.int(*b)?, bits);
                frame.values[inst.results[1].index()] = V::Int(u128::from(over));
                Some(V::Int(wrapped))
            }
            Op::ICmp(pred, a, b) => {
                let holds = match (frame.get(*a), frame.get(*b)) {
                    (V::Int(x), V::Int(y)) => compare(*pred, *x, *y, width(function.ty(*a))),
                    // Pointers and null are told apart, never ordered. Two
                    // pointers into one allocation are; of two allocations,
                    // neither is below the other.
                    (V::Ptr(x), V::Ptr(y)) if *pred == IntPred::Ult => {
                        x.alloc == y.alloc && x.offset < y.offset
                    }
                    (V::Ptr(x), V::Ptr(y)) if *pred == IntPred::Eq => x == y,
                    (V::Ptr(x), V::Ptr(y)) if *pred == IntPred::Ne => x != y,
                    (V::Ptr(_), V::Int(0)) | (V::Int(0), V::Ptr(_))
                        if matches!(pred, IntPred::Eq | IntPred::Ne) =>
                    {
                        *pred == IntPred::Ne
                    }
                    _ => return Err(Stop::Address),
                };
                Some(V::Int(u128::from(holds)))
            }
            Op::FCmp(pred, a, b) => {
                let ty = function.ty(*a);
                let x = float(frame.int(*a)?, ty);
                let y = float(frame.int(*b)?, ty);
                Some(V::Int(u128::from(float_compare(*pred, x, y))))
            }
            Op::Select(c, a, b) => {
                let chosen = if frame.int(*c)? != 0 { a } else { b };
                Some(frame.get(*chosen).clone())
            }
            Op::Cast(op, a) => {
                let from = function.ty(*a);
                let to = result_ty.unwrap_or(from);
                match (op, frame.get(*a)) {
                    (CastOp::Bitcast, V::Ptr(p)) if to == Type::Ptr => Some(V::Ptr(*p)),
                    _ => Some(V::Int(cast(*op, frame.int(*a)?, from, to, width))),
                }
            }
            Op::Load { ptr, align } => {
                let from = frame.ptr(*ptr)?;
                let size = size_of(result_ty.unwrap_or(Type::I8));
                let blob = &self.memory.at(from, size)?.blob;
                if from.offset % (*align).max(1) != 0 {
                    return Err(Stop::Invalid("a misaligned access"));
                }
                if !blob.is_filled(from.offset, size) {
                    return Err(Stop::Invalid("a read of uninitialized bytes"));
                }
                Some(scalar(blob, from.offset, size)?)
            }
            Op::Store { value, ptr, align } => {
                let to = frame.ptr(*ptr)?;
                let size = size_of(function.ty(*value));
                let value = frame.get(*value).clone();
                if to.offset % (*align).max(1) != 0 {
                    return Err(Stop::Invalid("a misaligned access"));
                }
                let blob = self.memory.at_mut(to, size)?;
                put(blob, to.offset, size, &value);
                None
            }
            Op::LoadAgg { ptr } => {
                let from = frame.ptr(*ptr)?;
                let size = size_of(result_ty.unwrap_or(Type::I8));
                let blob = &self.memory.at(from, size)?.blob;
                Some(V::Agg(Rc::new(blob.slice(from.offset, size))))
            }
            Op::StoreAgg { value, ptr } => {
                let to = frame.ptr(*ptr)?;
                let value = frame.agg(*value);
                let blob = self.memory.at_mut(to, value.bytes.len() as u64)?;
                blob.write(to.offset, &value);
                None
            }
            Op::Slot(slot) => {
                let size = function.slots[slot.index()].size;
                let ptr = self.memory.allocate(size).ok_or(Stop::Memory)?;
                frame.slots.push(ptr);
                Some(V::Ptr(ptr))
            }
            Op::PtrAdd {
                ptr,
                offset,
                inbounds,
            } => {
                let from = frame.ptr(*ptr)?;
                let by = signed(frame.int(*offset)?, width(function.ty(*offset)));
                let offset = i128::from(from.offset) + by;
                let offset = u64::try_from(offset)
                    .map_err(|_| Stop::Invalid("a pointer before its allocation"))?;
                if *inbounds && offset > self.memory.length(from) {
                    return Err(Stop::Invalid("a pointer past the end of its allocation"));
                }
                Some(V::Ptr(Ptr { offset, ..from }))
            }
            Op::FieldAddr {
                agg,
                ptr,
                variant,
                field,
            } => {
                let from = frame.ptr(*ptr)?;
                let field = function.agg(*agg).variants[*variant as usize].fields[*field as usize];
                Some(V::Ptr(Ptr {
                    offset: from.offset + field.offset,
                    ..from
                }))
            }
            Op::Memcpy { dst, src, size } => {
                let to = frame.ptr(*dst)?;
                let from = frame.ptr(*src)?;
                let bytes = self.memory.at(from, *size)?.blob.slice(from.offset, *size);
                self.memory.at_mut(to, *size)?.write(to.offset, &bytes);
                None
            }
            Op::Make { agg, fields } => Some(make(function, frame, *agg, 0, fields)),
            Op::VariantMake {
                agg,
                variant,
                fields,
            } => Some(make(function, frame, *agg, *variant, fields)),
            Op::Extract { agg, index } => {
                Some(field_value(function, frame, *agg, 0, *index, pointer)?)
            }
            Op::VariantField {
                agg,
                variant,
                index,
            } => Some(field_value(
                function, frame, *agg, *variant, *index, pointer,
            )?),
            Op::Insert { agg, index, value } => {
                let Type::Agg(id) = function.ty(*agg) else {
                    mote_base::ice!("an insert into a scalar");
                };
                let field = function.agg(id).variants[0].fields[*index as usize];
                let mut blob = (*frame.agg(*agg)).clone();
                let size = size_of(function.ty(*value));
                put(&mut blob, field.offset, size, frame.get(*value));
                Some(V::Agg(Rc::new(blob)))
            }
            Op::TagOf(value) => {
                let Type::Agg(id) = function.ty(*value) else {
                    mote_base::ice!("the tag of a scalar");
                };
                let blob = frame.agg(*value);
                let variant = match &function.agg(id).tag {
                    Tag::None => 0,
                    Tag::Tagged { ty, marks } => {
                        let found = blob.int(0, size_of(*ty));
                        marks.iter().position(|&m| m == found).unwrap_or(0) as u128
                    }
                    Tag::Niche {
                        offset,
                        ty,
                        untagged,
                        marks,
                    } => {
                        let found = blob.int(*offset, size_of(*ty));
                        marks
                            .iter()
                            .position(|&m| m == Some(found))
                            .map_or(u128::from(*untagged), |at| at as u128)
                    }
                };
                Some(V::Int(variant))
            }
            Op::Call { .. }
            | Op::Br(_)
            | Op::CondBr { .. }
            | Op::Switch { .. }
            | Op::Ret(_)
            | Op::Fault { .. }
            | Op::Unreachable => mote_base::ice!("a transfer of control run as a step"),
            Op::Retain { .. } | Op::DropValue { .. } => {
                mote_base::ice!("a call of glue run as a step")
            }
            Op::Own { .. } => mote_base::ice!("an ownership marker after level L0"),
        };
        if let (Some(result), Some(value)) = (result, value) {
            frame.values[result.index()] = value;
        }
        Ok(())
    }

    /// The diagnostic of a stop, at the failing place with the calls that led
    /// there.
    fn report(&self, stop: Stop, at: Span) -> Option<Diag> {
        let (code, message, rule, help) = match stop {
            Stop::Reported => return None,
            Stop::Fault(what) => (
                Code::E6001,
                format!("compile-time fault: {what}"),
                "A fault during compile time evaluation is a compile error.".to_string(),
                "change the values or check them first",
            ),
            Stop::Steps => (
                Code::E6002,
                format!(
                    "compile time evaluation took more than {} steps",
                    self.limits.comptime_steps
                ),
                "Compile time evaluation is bounded.".to_string(),
                "look for a loop that does not end, or raise `--comptime-steps`",
            ),
            Stop::Memory => (
                Code::E6003,
                format!(
                    "compile time evaluation used more than {} bytes",
                    self.limits.comptime_memory
                ),
                "Compile time evaluation is bounded.".to_string(),
                "build smaller values at compile time",
            ),
            Stop::Depth => (
                Code::E6004,
                format!(
                    "compile time calls are more than {} deep",
                    self.limits.comptime_depth
                ),
                "Compile time evaluation is bounded.".to_string(),
                "look for a recursion that does not end",
            ),
            Stop::Outside(what) => (
                Code::E6020,
                format!("{what} is not allowed at compile time"),
                "Compile time code is sandboxed: it only computes values.".to_string(),
                "do this at run time",
            ),
            Stop::Invalid(what) => (
                Code::E6021,
                format!("invalid memory operation at compile time: {what}"),
                "Compile time code checks every access.".to_string(),
                "read and write only live, initialized memory",
            ),
            Stop::Address => (
                Code::E6022,
                "the address of a compile time value was used".to_string(),
                "Addresses at compile time have no number.".to_string(),
                "compare values, not addresses",
            ),
        };
        // The innermost frame first; the others are at their calls.
        let places: Vec<(Span, &str)> = self
            .frames
            .iter()
            .rev()
            .filter_map(|frame| {
                let function = &frame.function;
                let block = &function.blocks[frame.block.index()];
                let at = frame.next.checked_sub(1)?;
                let id = block.insts.get(at).copied().or(block.term)?;
                let loc = function.locs.get(function.inst(id).loc?.index())?;
                let span = Span::new(
                    mote_base::FileId::from_u32(loc.file),
                    loc.offset,
                    loc.offset + 1,
                );
                Some((span, function.name.as_str()))
            })
            .collect();
        let primary = places.first().map_or(at, |&(span, _)| span);
        let mut diag = Diag::error(code, message)
            .primary(primary, "evaluation stopped here")
            .rule(rule)
            .help(help);
        for &(span, name) in places.iter().skip(1).take(BACKTRACE) {
            diag = match name.strip_prefix("comptime|") {
                Some(_) => diag.chain_step(span, "called from here"),
                None => diag.chain_step(span, format!("called from `{name}`")),
            };
        }
        if at.lo() > primary.lo() || at.hi() < primary.hi() || at.file != primary.file {
            diag = diag.secondary(at, "this is evaluated at compile time");
        }
        Some(diag)
    }
}

fn jump(frame: &mut Frame, function: &Function, edge: &Edge) {
    let args: Vec<V> = edge.args.iter().map(|&a| frame.get(a).clone()).collect();
    let params = &function.blocks[edge.block.index()].params;
    for (&param, value) in params.iter().zip(args) {
        frame.values[param.index()] = value;
    }
    frame.block = edge.block;
    frame.next = 0;
}

/// The value of `size` bytes: a pointer when one was stored there.
fn scalar(blob: &Blob, offset: u64, size: u64) -> Result<V, Stop> {
    if let Some(&ptr) = blob.ptrs.get(&offset) {
        return Ok(V::Ptr(ptr));
    }
    let overlaps = blob
        .ptrs
        .range(offset.saturating_sub(7)..offset + size)
        .any(|(&at, _)| at + 4 > offset);
    if overlaps {
        return Err(Stop::Address);
    }
    Ok(V::Int(blob.int(offset, size)))
}

/// Writes a scalar or an aggregate of `size` bytes.
fn put(blob: &mut Blob, offset: u64, size: u64, value: &V) {
    match value {
        V::Int(v) => blob.set_int(offset, size, *v),
        V::Ptr(p) => blob.set_ptr(offset, size, *p),
        V::Agg(from) => blob.write(offset, from),
    }
}

/// An aggregate from the fields of a variant that have a value.
fn make(function: &Function, frame: &Frame, agg: AggId, variant: u32, values: &[ValueId]) -> V {
    let layout = function.agg(agg);
    let mut blob = Blob::zeroed(layout.size);
    let fields = layout.variants[variant as usize]
        .fields
        .iter()
        .filter(|f| f.kind != FieldKind::Zst);
    for (field, &value) in fields.zip(values) {
        let size = match field.kind {
            FieldKind::Scalar(ty) => ty.size(function.pointer_bits).unwrap_or(0),
            FieldKind::Agg(id) => function.agg(id).size,
            FieldKind::Zst => 0,
        };
        put(&mut blob, field.offset, size, frame.get(value));
    }
    match &layout.tag {
        Tag::None => {}
        Tag::Tagged { ty, marks } => {
            let size = ty.size(function.pointer_bits).unwrap_or(0);
            blob.set_int(0, size, marks[variant as usize]);
        }
        Tag::Niche {
            offset, ty, marks, ..
        } => {
            if let Some(mark) = marks[variant as usize] {
                let size = ty.size(function.pointer_bits).unwrap_or(0);
                blob.set_int(*offset, size, mark);
            }
        }
    }
    V::Agg(Rc::new(blob))
}

fn field_value(
    function: &Function,
    frame: &Frame,
    agg: ValueId,
    variant: u32,
    index: u32,
    pointer: u64,
) -> Result<V, Stop> {
    let Type::Agg(id) = function.ty(agg) else {
        mote_base::ice!("a field of a scalar");
    };
    let field = function.agg(id).variants[variant as usize].fields[index as usize];
    let blob = frame.agg(agg);
    Ok(match field.kind {
        FieldKind::Zst => V::Int(0),
        FieldKind::Scalar(ty) => {
            let size = ty.size((pointer * 8) as u8).unwrap_or(0);
            scalar(&blob, field.offset, size)?
        }
        FieldKind::Agg(inner) => {
            V::Agg(Rc::new(blob.slice(field.offset, function.agg(inner).size)))
        }
    })
}

/// The low `bits` bits set.
fn mask(bits: u32) -> u128 {
    if bits >= 128 {
        u128::MAX
    } else {
        (1 << bits) - 1
    }
}

/// The value of a two's complement integer of `bits` bits.
fn signed(value: u128, bits: u32) -> i128 {
    let shift = 128 - bits.min(128);
    ((value << shift) as i128) >> shift
}

fn float(bits: u128, ty: Type) -> f64 {
    if ty == Type::F32 {
        f64::from(f32::from_bits(bits as u32))
    } else {
        f64::from_bits(bits as u64)
    }
}

fn float_bits(value: f64, ty: Type) -> u128 {
    if ty == Type::F32 {
        u128::from((value as f32).to_bits())
    } else {
        u128::from(value.to_bits())
    }
}

fn binary(op: BinOp, a: u128, b: u128, ty: Type, bits: u32) -> Result<u128, Stop> {
    if op.is_float() {
        let (x, y) = (float(a, ty), float(b, ty));
        // An `f32` operation is rounded once: the `f64` result of two `f32`
        // values is exact enough for that.
        let result = match op {
            BinOp::Fadd => x + y,
            BinOp::Fsub => x - y,
            BinOp::Fmul => x * y,
            _ => x / y,
        };
        return Ok(float_bits(result, ty));
    }
    let amount = (b % u128::from(bits)) as u32;
    let zero = || Stop::Fault("division by zero".to_string());
    let result = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => a << amount,
        BinOp::Lshr => a >> amount,
        BinOp::Ashr => (signed(a, bits) >> amount) as u128,
        BinOp::Sdiv => signed(a, bits)
            .checked_div(signed(b, bits))
            .ok_or_else(zero)? as u128,
        BinOp::Udiv => a.checked_div(b).ok_or_else(zero)?,
        BinOp::Srem => signed(a, bits)
            .checked_rem(signed(b, bits))
            .ok_or_else(zero)? as u128,
        BinOp::Urem => a.checked_rem(b).ok_or_else(zero)?,
        BinOp::Fadd | BinOp::Fsub | BinOp::Fmul | BinOp::Fdiv => {
            mote_base::ice!("a float operation on integers")
        }
    };
    Ok(result & mask(bits))
}

/// The wrapped result and whether the exact one does not fit.
fn overflow(op: OvfOp, a: u128, b: u128, bits: u32) -> (u128, bool) {
    let (x, y) = (signed(a, bits), signed(b, bits));
    let fits = |v: i128| signed(v as u128 & mask(bits), bits) == v;
    let (exact, lost) = match op {
        OvfOp::AddS => {
            let (v, over) = x.overflowing_add(y);
            (v as u128, over || !fits(v))
        }
        OvfOp::SubS => {
            let (v, over) = x.overflowing_sub(y);
            (v as u128, over || !fits(v))
        }
        OvfOp::MulS => {
            let (v, over) = x.overflowing_mul(y);
            (v as u128, over || !fits(v))
        }
        OvfOp::AddU => {
            let (v, over) = a.overflowing_add(b);
            (v, over || v > mask(bits))
        }
        OvfOp::SubU => {
            let (v, over) = a.overflowing_sub(b);
            (v, over)
        }
        OvfOp::MulU => {
            let (v, over) = a.overflowing_mul(b);
            (v, over || v > mask(bits))
        }
    };
    (exact & mask(bits), lost)
}

fn compare(pred: IntPred, a: u128, b: u128, bits: u32) -> bool {
    let (x, y) = (signed(a, bits), signed(b, bits));
    match pred {
        IntPred::Eq => a == b,
        IntPred::Ne => a != b,
        IntPred::Slt => x < y,
        IntPred::Sle => x <= y,
        IntPred::Sgt => x > y,
        IntPred::Sge => x >= y,
        IntPred::Ult => a < b,
        IntPred::Ule => a <= b,
        IntPred::Ugt => a > b,
        IntPred::Uge => a >= b,
    }
}

fn float_compare(pred: FloatPred, x: f64, y: f64) -> bool {
    let unordered = x.is_nan() || y.is_nan();
    match pred {
        FloatPred::Oeq => x == y,
        FloatPred::One => !unordered && x != y,
        FloatPred::Olt => x < y,
        FloatPred::Ole => x <= y,
        FloatPred::Ogt => x > y,
        FloatPred::Oge => x >= y,
        FloatPred::Ord => !unordered,
        FloatPred::Uno => unordered,
        FloatPred::Ueq => unordered || x == y,
        FloatPred::Une => x != y,
        FloatPred::Ult => unordered || x < y,
        FloatPred::Ule => unordered || x <= y,
        FloatPred::Ugt => unordered || x > y,
        FloatPred::Uge => unordered || x >= y,
    }
}

fn cast(op: CastOp, value: u128, from: Type, to: Type, width: impl Fn(Type) -> u32) -> u128 {
    match op {
        CastOp::Zext | CastOp::Bitcast => value,
        CastOp::Trunc => value & mask(width(to)),
        CastOp::Sext => signed(value, width(from)) as u128 & mask(width(to)),
        CastOp::Sitofp => {
            let v = signed(value, width(from));
            if to == Type::F32 {
                u128::from((v as f32).to_bits())
            } else {
                u128::from((v as f64).to_bits())
            }
        }
        CastOp::Uitofp => {
            if to == Type::F32 {
                u128::from((value as f32).to_bits())
            } else {
                u128::from((value as f64).to_bits())
            }
        }
        CastOp::FptosiSat => {
            let v = float(value, from) as i128;
            let bits = width(to);
            let max = (mask(bits) >> 1) as i128;
            v.clamp(-max - 1, max) as u128 & mask(bits)
        }
        CastOp::FptouiSat => (float(value, from) as u128).min(mask(width(to))),
        CastOp::Fpext | CastOp::Fptrunc => float_bits(float(value, from), to),
    }
}

/// What the elements of a list are.
#[derive(Clone, Copy)]
struct Element {
    size: u64,
    aggregate: bool,
    /// The size of a pointer, which a list handle and a string are.
    pointer: u64,
}

impl Memory {
    fn handle(&mut self, buffer: usize, length: usize) -> u64 {
        self.lists.push((buffer, length));
        self.lists.len() as u64 - 1
    }

    fn view(&self, list: &V, pointer: u64) -> Result<(usize, usize), Stop> {
        let handle = match list {
            V::Agg(blob) => blob.int(0, pointer),
            V::Int(handle) => *handle,
            V::Ptr(_) => return Err(Stop::Address),
        };
        self.lists
            .get(handle as usize)
            .copied()
            .ok_or(Stop::Invalid("a list that was never made"))
    }

    fn list_value(handle: u64, pointer: u64) -> V {
        let mut blob = Blob::zeroed(pointer);
        blob.set_int(0, pointer, u128::from(handle));
        V::Agg(Rc::new(blob))
    }

    /// Adds `item` to the list at `target`, which gets a new handle.
    fn push(&mut self, target: Ptr, item: Option<&V>, element: Element) -> Result<(), Stop> {
        let handle = self
            .at(target, element.pointer)?
            .blob
            .int(target.offset, element.pointer);
        let (mut buffer, length) = self.view(&V::Int(handle), element.pointer)?;
        let mut blob = Blob::zeroed(element.size);
        if let Some(item) = item {
            put(&mut blob, 0, element.size, item);
        }
        self.charge(element.size.max(1)).ok_or(Stop::Memory)?;
        // Another list has added to the buffer since this one was made.
        if self.buffers[buffer].len() != length {
            let copy = self.buffers[buffer][..length].to_vec();
            self.charge(element.size * length as u64)
                .ok_or(Stop::Memory)?;
            self.buffers.push(copy);
            buffer = self.buffers.len() - 1;
        }
        self.buffers[buffer].push(blob);
        let handle = self.handle(buffer, length + 1);
        self.at_mut(target, element.pointer)?.set_int(
            target.offset,
            element.pointer,
            u128::from(handle),
        );
        Ok(())
    }

    /// Adds text to the string at `target`, which gets a new string.
    fn append(&mut self, target: Ptr, text: &str, pointer: u64) -> Result<(), Stop> {
        let slot = &self.at(target, pointer)?.blob;
        let held = *slot
            .ptrs
            .get(&target.offset)
            .ok_or(Stop::Invalid("a string that was never made"))?;
        let old = self
            .read_string(held, None)
            .ok_or(Stop::Invalid("a string that is not text"))?;
        let mut new = String::from(&*old);
        new.push_str(text);
        let new = self.string(&Arc::from(new.as_str())).ok_or(Stop::Memory)?;
        self.at_mut(target, pointer)?
            .set_ptr(target.offset, pointer, new);
        Ok(())
    }

    /// The text a string slice shows.
    fn text_of(&mut self, value: &V) -> Result<Arc<str>, Stop> {
        let V::Agg(slice) = value else {
            mote_base::ice!("text that is not a string slice");
        };
        let length = slice.int(0, 8) as u64;
        let data = *slice
            .ptrs
            .get(&8)
            .ok_or(Stop::Invalid("text without bytes"))?;
        self.read_string(data, Some(length))
            .ok_or(Stop::Invalid("bytes that are not text"))
    }

    fn operate(&mut self, op: CompileOp, args: &[V], element: Element) -> Result<Option<V>, Stop> {
        let target = |at: usize| match args.get(at) {
            Some(V::Ptr(p)) => Ok(*p),
            _ => Err(Stop::Invalid("a change of a value without storage")),
        };
        let pointer = element.pointer;
        Ok(match op {
            CompileOp::ListNew => {
                self.buffers.push(Vec::new());
                let handle = self.handle(self.buffers.len() - 1, 0);
                Some(Self::list_value(handle, pointer))
            }
            CompileOp::ListPush => {
                let item = (element.size > 0).then(|| &args[1]);
                self.push(target(0)?, item, element)?;
                None
            }
            CompileOp::ListLen => {
                let (_, length) = self.view(&args[0], pointer)?;
                Some(V::Int(length as u128))
            }
            CompileOp::ListIndex => {
                let (buffer, length) = self.view(&args[0], pointer)?;
                let V::Int(index) = args[1] else {
                    return Err(Stop::Address);
                };
                let index = index as i64;
                let found = usize::try_from(index).ok().filter(|&at| at < length);
                let Some(at) = found else {
                    return Err(Stop::Fault(format!(
                        "index out of bounds: index {index} out of bounds for length {length}"
                    )));
                };
                let blob = &self.buffers[buffer][at];
                match element.size {
                    0 => None,
                    _ if element.aggregate => Some(V::Agg(Rc::new(blob.clone()))),
                    size => Some(scalar(blob, 0, size)?),
                }
            }
            CompileOp::StringNew => {
                let empty = self.string(&Arc::from("")).ok_or(Stop::Memory)?;
                Some(V::Ptr(empty))
            }
            CompileOp::StringPush => {
                let V::Int(code) = args[1] else {
                    return Err(Stop::Address);
                };
                let c = char::from_u32(code as u32).ok_or(Stop::Invalid("not a character"))?;
                self.append(target(0)?, c.encode_utf8(&mut [0; 4]), pointer)?;
                None
            }
            CompileOp::StringPushStr => {
                let text = self.text_of(&args[1])?;
                self.append(target(0)?, &text, pointer)?;
                None
            }
            CompileOp::SameText => {
                let same = self.text_of(&args[0])? == self.text_of(&args[1])?;
                Some(V::Int(u128::from(same)))
            }
            CompileOp::HasFeature => {
                let names = match &args[0] {
                    V::Ptr(p) => Some(*p),
                    V::Agg(blob) => blob.ptrs.get(&0).copied(),
                    V::Int(_) => None,
                };
                let names = names
                    .and_then(|p| self.read_string(p, None))
                    .ok_or(Stop::Invalid("features without names"))?;
                let wanted = self.text_of(&args[1])?;
                let found = names.split(' ').any(|name| name == &*wanted);
                Some(V::Int(u128::from(found)))
            }
        })
    }
}
