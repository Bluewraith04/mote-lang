//! The data model: types, instructions, blocks and functions.

use std::fmt;

macro_rules! ids {
    ($($(#[$doc:meta])* $name:ident),* $(,)?) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);

        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    )*};
}

ids! {
    /// The result of an instruction or a block parameter.
    ValueId,
    BlockId,
    InstId,
    /// An entry of the location table of a function.
    LocId,
    SlotId,
    /// An entry of the global table of a function.
    GlobalId,
    /// An entry of the aggregate layout table of a function.
    AggId,
}

/// The type of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    /// A comparison result or a branch condition; never stored or passed.
    I1,
    I8,
    I16,
    I32,
    I64,
    I128,
    F32,
    F64,
    Ptr,
    /// A vector of two or more lanes.
    Vec(Lane, u16),
    /// An aggregate of a layout; only at the levels L0 and L1.
    Agg(AggId),
}

/// The type of one lane of a vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lane {
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
}

impl Lane {
    pub const ALL: [Lane; 6] = [
        Lane::I8,
        Lane::I16,
        Lane::I32,
        Lane::I64,
        Lane::F32,
        Lane::F64,
    ];

    pub fn size(self) -> u64 {
        match self {
            Lane::I8 => 1,
            Lane::I16 => 2,
            Lane::I32 | Lane::F32 => 4,
            Lane::I64 | Lane::F64 => 8,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Lane::I8 => "i8",
            Lane::I16 => "i16",
            Lane::I32 => "i32",
            Lane::I64 => "i64",
            Lane::F32 => "f32",
            Lane::F64 => "f64",
        }
    }
}

impl Type {
    /// The integer type of `bits` width.
    pub fn int(bits: u32) -> Option<Type> {
        Some(match bits {
            1 => Type::I1,
            8 => Type::I8,
            16 => Type::I16,
            32 => Type::I32,
            64 => Type::I64,
            128 => Type::I128,
            _ => return None,
        })
    }

    /// The width of an integer type.
    pub fn bits(self) -> Option<u32> {
        Some(match self {
            Type::I1 => 1,
            Type::I8 => 8,
            Type::I16 => 16,
            Type::I32 => 32,
            Type::I64 => 64,
            Type::I128 => 128,
            _ => return None,
        })
    }

    pub fn is_int(self) -> bool {
        self.bits().is_some()
    }

    pub fn is_float(self) -> bool {
        matches!(self, Type::F32 | Type::F64)
    }

    pub fn is_agg(self) -> bool {
        matches!(self, Type::Agg(_))
    }

    /// The size in bytes of a scalar or vector; a pointer is `pointer_bits` wide.
    pub fn size(self, pointer_bits: u8) -> Option<u64> {
        match self {
            Type::I1 | Type::I8 => Some(1),
            Type::I16 => Some(2),
            Type::I32 | Type::F32 => Some(4),
            Type::I64 | Type::F64 => Some(8),
            Type::I128 => Some(16),
            Type::Ptr => Some(u64::from(pointer_bits / 8)),
            Type::Vec(lane, lanes) => Some(lane.size() * u64::from(lanes)),
            Type::Agg(_) => None,
        }
    }
}

/// How the values of an aggregate layout travel once aggregates are lowered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AggClass {
    /// No bytes.
    Zst,
    /// One or two scalars, each at its byte offset.
    Regs(Vec<(u64, Type)>),
    /// Bytes in memory.
    Memory,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    /// Takes no bytes and has no value.
    Zst,
    Scalar(Type),
    Agg(AggId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggField {
    pub offset: u64,
    pub kind: FieldKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggVariant {
    /// Every declared field, with its offset from the start of the aggregate.
    pub fields: Vec<AggField>,
}

/// How an enum tells its variants apart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tag {
    /// One variant.
    None,
    /// A scalar at offset 0 holds the pattern of the variant.
    Tagged { ty: Type, marks: Vec<u128> },
    /// The variant `untagged` is stored as itself; a spare pattern of the
    /// scalar at `offset` marks each of the others.
    Niche {
        offset: u64,
        ty: Type,
        untagged: u32,
        marks: Vec<Option<u128>>,
    },
}

/// The representation of one type, as the function sees it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggLayout {
    pub name: String,
    pub size: u64,
    pub align: u64,
    pub class: AggClass,
    pub variants: Vec<AggVariant>,
    pub tag: Tag,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalKind {
    /// A string literal object: header, length, capacity and the bytes.
    StringLiteral,
    /// A table of methods: words, some of which hold addresses.
    Vtable,
}

/// An address that static data holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reloc {
    /// The place of the pointer-wide word.
    pub offset: u64,
    pub target: Address,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Address {
    Function(CalleeRef),
    /// Another global of the same function, by its symbol.
    Global(String),
}

/// Static data, found by its symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Global {
    pub symbol: String,
    pub kind: GlobalKind,
    pub align: u64,
    pub bytes: Vec<u8>,
    /// The words of `bytes` that are addresses, zero there.
    pub relocs: Vec<Reloc>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub size: u64,
    pub align: u64,
}

/// A place in a source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loc {
    pub file: u32,
    pub offset: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    /// As lowered from the typed tree.
    L0,
    /// Ownership explicit.
    L1,
    /// Ready for a back end.
    L2,
}

impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Level::L0 => "L0",
            Level::L1 => "L1",
            Level::L2 => "L2",
        })
    }
}

/// The parameter and result types of a function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Signature {
    pub params: Vec<Type>,
    /// Zero or one result; two after aggregates are lowered.
    pub rets: Vec<Type>,
    /// A call never returns.
    pub noreturn: bool,
    /// The one result is the address of a value of this size and alignment
    /// that the callee owns; the caller reads it. Gone once the ABI is
    /// lowered.
    pub memory_ret: Option<(u64, u64)>,
}

/// A function called by name, with the signature the call site assumes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeRef {
    pub name: String,
    pub sig: Signature,
    /// The callee suspends; a call of it is a suspension point.
    pub suspends: bool,
}

/// Operations a back end provides itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    /// `(fd: i64, length: i64, data: ptr) -> i64`: writes bytes, gives the
    /// count or the negated error number.
    SysWrite,
    /// `(code: i64) -> noreturn`: ends the process.
    SysExit,
    /// `(from: ptr, to: ptr) -> i64`: the bytes from one address of an
    /// allocation to another.
    PtrDistance,
    /// `(size: i64) -> ptr`: new zeroed pages, or the address 0.
    PageMap,
    /// `(at: ptr, size: i64)`: gives back what `PageMap` gave.
    PageUnmap,
    /// `(at: ptr, size: i64)`: frees the memory of pages and keeps the
    /// addresses.
    PageDecommit,
    /// `(at: ptr, size: i64) -> i64`: makes decommitted pages usable; 0 when
    /// there is no memory.
    PageCommit,
    /// `(at: ptr) -> i8`: one read of a byte that is neither removed nor
    /// merged; `VolatileLoad16`, `32` and `64` read wider integers.
    VolatileLoad8,
    VolatileLoad16,
    VolatileLoad32,
    VolatileLoad64,
    /// `(at: ptr, value: i8)`: one write of a byte that is neither removed
    /// nor merged; the others write wider integers.
    VolatileStore8,
    VolatileStore16,
    VolatileStore32,
    VolatileStore64,
    /// `(at: ptr, size: i64)`: the bytes hold nothing; only compile time code
    /// tracks it.
    MarkUninit,
    /// `(at: ptr, align: i64) -> i64`: how far the address is past a multiple
    /// of the power of two.
    Misalignment,
    /// `() -> ptr`: the static, first all zeroes, that the heap lives in.
    HeapState,
    /// `() -> i64`: milliseconds of a clock that never goes back; never 0.
    Clock,
    /// `(ptr, i32) -> i32`: adds to the word at an address in one step that no
    /// thread interrupts, and gives what it held.
    AtomicAdd32,
    /// `() -> i64`: bytes of the operating system's randomness.
    Entropy,
    /// `(at: ptr, cap: i64) -> i64`: writes the text of `MOTE_HASH_SEED`, up
    /// to `cap` bytes, and gives its length, or 0 where it is unset.
    SeedVariable,
}

impl Intrinsic {
    pub const ALL: [Intrinsic; 22] = [
        Intrinsic::SysWrite,
        Intrinsic::SysExit,
        Intrinsic::PtrDistance,
        Intrinsic::PageMap,
        Intrinsic::PageUnmap,
        Intrinsic::PageDecommit,
        Intrinsic::PageCommit,
        Intrinsic::VolatileLoad8,
        Intrinsic::VolatileLoad16,
        Intrinsic::VolatileLoad32,
        Intrinsic::VolatileLoad64,
        Intrinsic::VolatileStore8,
        Intrinsic::VolatileStore16,
        Intrinsic::VolatileStore32,
        Intrinsic::VolatileStore64,
        Intrinsic::MarkUninit,
        Intrinsic::Misalignment,
        Intrinsic::HeapState,
        Intrinsic::Clock,
        Intrinsic::AtomicAdd32,
        Intrinsic::Entropy,
        Intrinsic::SeedVariable,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Intrinsic::SysWrite => "sys_write",
            Intrinsic::SysExit => "sys_exit",
            Intrinsic::PtrDistance => "ptr_distance",
            Intrinsic::PageMap => "page_map",
            Intrinsic::PageUnmap => "page_unmap",
            Intrinsic::PageDecommit => "page_decommit",
            Intrinsic::PageCommit => "page_commit",
            Intrinsic::VolatileLoad8 => "volatile_load8",
            Intrinsic::VolatileLoad16 => "volatile_load16",
            Intrinsic::VolatileLoad32 => "volatile_load32",
            Intrinsic::VolatileLoad64 => "volatile_load64",
            Intrinsic::VolatileStore8 => "volatile_store8",
            Intrinsic::VolatileStore16 => "volatile_store16",
            Intrinsic::VolatileStore32 => "volatile_store32",
            Intrinsic::VolatileStore64 => "volatile_store64",
            Intrinsic::MarkUninit => "mark_uninit",
            Intrinsic::Misalignment => "misalignment",
            Intrinsic::HeapState => "heap_state",
            Intrinsic::Clock => "clock",
            Intrinsic::AtomicAdd32 => "atomic_add32",
            Intrinsic::Entropy => "entropy",
            Intrinsic::SeedVariable => "seed_variable",
        }
    }

    /// The type a volatile access reads or writes, and whether it writes.
    pub fn volatile(self) -> Option<(Type, bool)> {
        match self {
            Intrinsic::VolatileLoad8 => Some((Type::I8, false)),
            Intrinsic::VolatileLoad16 => Some((Type::I16, false)),
            Intrinsic::VolatileLoad32 => Some((Type::I32, false)),
            Intrinsic::VolatileLoad64 => Some((Type::I64, false)),
            Intrinsic::VolatileStore8 => Some((Type::I8, true)),
            Intrinsic::VolatileStore16 => Some((Type::I16, true)),
            Intrinsic::VolatileStore32 => Some((Type::I32, true)),
            Intrinsic::VolatileStore64 => Some((Type::I64, true)),
            _ => None,
        }
    }

    pub fn signature(self) -> Signature {
        if let Some((ty, store)) = self.volatile() {
            let (params, rets) = if store {
                (vec![Type::Ptr, ty], Vec::new())
            } else {
                (vec![Type::Ptr], vec![ty])
            };
            return Signature {
                params,
                rets,
                noreturn: false,
                memory_ret: None,
            };
        }
        match self {
            Intrinsic::SysWrite => Signature {
                params: vec![Type::I64, Type::I64, Type::Ptr],
                rets: vec![Type::I64],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::PageMap => Signature {
                params: vec![Type::I64],
                rets: vec![Type::Ptr],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::PageUnmap | Intrinsic::PageDecommit | Intrinsic::MarkUninit => Signature {
                params: vec![Type::Ptr, Type::I64],
                rets: Vec::new(),
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::PageCommit => Signature {
                params: vec![Type::Ptr, Type::I64],
                rets: vec![Type::I64],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::VolatileLoad8
            | Intrinsic::VolatileLoad16
            | Intrinsic::VolatileLoad32
            | Intrinsic::VolatileLoad64
            | Intrinsic::VolatileStore8
            | Intrinsic::VolatileStore16
            | Intrinsic::VolatileStore32
            | Intrinsic::VolatileStore64 => {
                mote_base::ice!("a volatile access has its own signature")
            }
            Intrinsic::HeapState => Signature {
                params: Vec::new(),
                rets: vec![Type::Ptr],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::AtomicAdd32 => Signature {
                params: vec![Type::Ptr, Type::I32],
                rets: vec![Type::I32],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::SeedVariable => Signature {
                params: vec![Type::Ptr, Type::I64],
                rets: vec![Type::I64],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::Clock | Intrinsic::Entropy => Signature {
                params: Vec::new(),
                rets: vec![Type::I64],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::Misalignment => Signature {
                params: vec![Type::Ptr, Type::I64],
                rets: vec![Type::I64],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::PtrDistance => Signature {
                params: vec![Type::Ptr, Type::Ptr],
                rets: vec![Type::I64],
                noreturn: false,
                memory_ret: None,
            },
            Intrinsic::SysExit => Signature {
                params: vec![Type::I64],
                rets: Vec::new(),
                noreturn: true,
                memory_ret: None,
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Callee {
    Direct(CalleeRef),
    Intrinsic(Intrinsic),
    /// The function at the address the first argument holds; the signature is
    /// that of the others.
    Indirect(Signature),
}

impl Callee {
    pub fn signature(&self) -> Signature {
        match self {
            Callee::Direct(callee) => callee.sig.clone(),
            Callee::Intrinsic(intrinsic) => intrinsic.signature(),
            Callee::Indirect(sig) => sig.clone(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    Fneg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
    Sdiv,
    Udiv,
    Srem,
    Urem,
    Fadd,
    Fsub,
    Fmul,
    Fdiv,
}

impl BinOp {
    pub fn is_float(self) -> bool {
        matches!(self, BinOp::Fadd | BinOp::Fsub | BinOp::Fmul | BinOp::Fdiv)
    }
}

/// Arithmetic that also tells whether it overflowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OvfOp {
    AddS,
    AddU,
    SubS,
    SubU,
    MulS,
    MulU,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntPred {
    Eq,
    Ne,
    Slt,
    Sle,
    Sgt,
    Sge,
    Ult,
    Ule,
    Ugt,
    Uge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatPred {
    Oeq,
    One,
    Olt,
    Ole,
    Ogt,
    Oge,
    Ord,
    Uno,
    Ueq,
    Une,
    Ult,
    Ule,
    Ugt,
    Uge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastOp {
    Zext,
    Sext,
    Trunc,
    Bitcast,
    Sitofp,
    Uitofp,
    FptosiSat,
    FptouiSat,
    Fpext,
    Fptrunc,
}

/// The kinds of fault the language raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaultKind {
    OverflowAdd,
    OverflowSub,
    OverflowMul,
    OverflowNeg,
    OverflowDiv,
    OverflowRem,
    DivideByZero,
    RemainderByZero,
    ShiftOutOfRange,
    /// `!` on `null`.
    UnwrapNull,
    /// The address 0 was cast to a pointer.
    NullAddress,
    Misaligned,
    /// An index outside an array of this length; the operand is the index.
    IndexOutOfBounds(u32),
    /// `print` could not write to standard output.
    BrokenPipe,
    /// A function was called with arguments it does not accept.
    ContractViolated,
    /// The code before it has written what went wrong.
    Reported,
}

/// A branch to a block, with one operand per parameter of the block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub block: BlockId,
    pub args: Vec<ValueId>,
}

impl Edge {
    pub fn new(block: BlockId, args: Vec<ValueId>) -> Edge {
        Edge { block, args }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    /// The result type says the width.
    Iconst(u128),
    /// The bits of a float of the result type.
    Fconst(u64),
    Null,
    GlobalAddr(GlobalId),
    /// The address of a function, to be called indirectly.
    FuncAddr(CalleeRef),
    Unary(UnOp, ValueId),
    Binary(BinOp, ValueId, ValueId),
    /// Results: the wrapped value and an `i1` that tells whether it overflowed.
    Overflow(OvfOp, ValueId, ValueId),
    ICmp(IntPred, ValueId, ValueId),
    FCmp(FloatPred, ValueId, ValueId),
    Select(ValueId, ValueId, ValueId),
    /// Converts to the result type.
    Cast(CastOp, ValueId),
    Load {
        ptr: ValueId,
        align: u64,
    },
    Store {
        value: ValueId,
        ptr: ValueId,
        align: u64,
    },
    /// Reads an aggregate of the result type.
    LoadAgg {
        ptr: ValueId,
    },
    StoreAgg {
        value: ValueId,
        ptr: ValueId,
    },
    /// The address of a fresh stack slot.
    Slot(SlotId),
    /// Adds a byte offset of the pointer's width.
    PtrAdd {
        ptr: ValueId,
        offset: ValueId,
        inbounds: bool,
    },
    /// The address of a field of the aggregate at `ptr`.
    FieldAddr {
        agg: AggId,
        ptr: ValueId,
        variant: u32,
        field: u32,
    },
    /// Copies a fixed number of bytes between regions that do not overlap.
    Memcpy {
        dst: ValueId,
        src: ValueId,
        size: u64,
    },
    /// An aggregate of a struct, from its fields that have a value.
    Make {
        agg: AggId,
        fields: Vec<ValueId>,
    },
    /// The field of a struct, or of the only variant of an enum.
    Extract {
        agg: ValueId,
        index: u32,
    },
    Insert {
        agg: ValueId,
        index: u32,
        value: ValueId,
    },
    VariantMake {
        agg: AggId,
        variant: u32,
        fields: Vec<ValueId>,
    },
    /// The index of the variant, as an `i32`.
    TagOf(ValueId),
    /// A field of a variant; defined only when `TagOf` is that variant.
    VariantField {
        agg: ValueId,
        variant: u32,
        index: u32,
    },
    Call {
        callee: Callee,
        args: Vec<ValueId>,
    },
    /// The ownership cell, a local or a part of one, is given a value or has
    /// given it away. Level L0 only.
    Own {
        cell: u32,
        owned: bool,
    },
    /// Adds the references of a copy of the value at `ptr`, which `glue` does.
    Retain {
        ptr: ValueId,
        glue: CalleeRef,
    },
    /// Runs `glue` on the value at `ptr`. At level L0 it runs only if every
    /// one of `cells` holds its value; later levels have no cells.
    DropValue {
        ptr: ValueId,
        glue: CalleeRef,
        cells: Vec<u32>,
    },
    Br(Edge),
    CondBr {
        cond: ValueId,
        then: Edge,
        other: Edge,
    },
    Switch {
        value: ValueId,
        default: Edge,
        cases: Vec<(u128, Edge)>,
    },
    Ret(Vec<ValueId>),
    /// Ends the program with a fault; the operands describe it.
    Fault {
        kind: FaultKind,
        operands: Vec<ValueId>,
    },
    Unreachable,
}

/// Calls `$f` on every operand of `$op`, walking its lists with `$iter`.
macro_rules! operands {
    ($op:expr, $f:ident, $iter:ident) => {
        match $op {
            Op::Iconst(_) | Op::Fconst(_) | Op::Null | Op::Slot(_) => {}
            Op::GlobalAddr(_) | Op::FuncAddr(_) => {}
            Op::Unreachable | Op::Own { .. } => {}
            Op::Retain { ptr, .. } | Op::DropValue { ptr, .. } => $f(ptr),
            Op::Unary(_, a) | Op::Cast(_, a) | Op::TagOf(a) => $f(a),
            Op::Binary(_, a, b) | Op::Overflow(_, a, b) | Op::ICmp(_, a, b) | Op::FCmp(_, a, b) => {
                $f(a);
                $f(b);
            }
            Op::Select(a, b, c) => {
                $f(a);
                $f(b);
                $f(c);
            }
            Op::Load { ptr, .. } | Op::LoadAgg { ptr } | Op::FieldAddr { ptr, .. } => $f(ptr),
            Op::Store { value, ptr, .. } | Op::StoreAgg { value, ptr } => {
                $f(value);
                $f(ptr);
            }
            Op::PtrAdd { ptr, offset, .. } => {
                $f(ptr);
                $f(offset);
            }
            Op::Memcpy { dst, src, .. } => {
                $f(dst);
                $f(src);
            }
            Op::Make { fields, .. } | Op::VariantMake { fields, .. } => {
                fields.$iter().for_each($f);
            }
            Op::Extract { agg, .. } | Op::VariantField { agg, .. } => $f(agg),
            Op::Insert { agg, value, .. } => {
                $f(agg);
                $f(value);
            }
            Op::Call { args, .. } => args.$iter().for_each($f),
            Op::Br(edge) => edge.args.$iter().for_each($f),
            Op::CondBr { cond, then, other } => {
                $f(cond);
                then.args.$iter().for_each(&mut $f);
                other.args.$iter().for_each($f);
            }
            Op::Switch {
                value,
                default,
                cases,
            } => {
                $f(value);
                default.args.$iter().for_each(&mut $f);
                for (_, edge) in cases {
                    edge.args.$iter().for_each(&mut $f);
                }
            }
            Op::Ret(values) => values.$iter().for_each($f),
            Op::Fault { operands, .. } => operands.$iter().for_each($f),
        }
    };
}

impl Op {
    pub fn is_terminator(&self) -> bool {
        matches!(
            self,
            Op::Br(_)
                | Op::CondBr { .. }
                | Op::Switch { .. }
                | Op::Ret(_)
                | Op::Fault { .. }
                | Op::Unreachable
        )
    }

    /// Calls `f` on every operand.
    pub fn for_each_use(&self, mut f: impl FnMut(ValueId)) {
        let mut each = |v: &ValueId| f(*v);
        operands!(self, each, iter)
    }

    /// Calls `f` on every operand, which it may replace.
    pub fn for_each_use_mut(&mut self, mut f: impl FnMut(&mut ValueId)) {
        operands!(self, f, iter_mut)
    }

    /// The edges of a terminator, in order.
    pub fn edges(&self) -> Vec<&Edge> {
        match self {
            Op::Br(edge) => vec![edge],
            Op::CondBr { then, other, .. } => vec![then, other],
            Op::Switch { default, cases, .. } => {
                let mut edges = vec![default];
                edges.extend(cases.iter().map(|(_, edge)| edge));
                edges
            }
            _ => Vec::new(),
        }
    }

    pub fn edges_mut(&mut self) -> Vec<&mut Edge> {
        match self {
            Op::Br(edge) => vec![edge],
            Op::CondBr { then, other, .. } => vec![then, other],
            Op::Switch { default, cases, .. } => {
                let mut edges = vec![default];
                edges.extend(cases.iter_mut().map(|(_, edge)| edge));
                edges
            }
            _ => Vec::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inst {
    pub op: Op,
    pub results: Vec<ValueId>,
    pub loc: Option<LocId>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Block {
    pub params: Vec<ValueId>,
    /// The instructions before the terminator, in order.
    pub insts: Vec<InstId>,
    pub term: Option<InstId>,
    /// Entered only to fault or by a path that is rarely taken.
    pub cold: bool,
}

/// One function: its signature, blocks and the tables they refer to.
///
/// Block 0 is the entry; its parameters are the parameters of the function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub level: Level,
    /// 32 or 64.
    pub pointer_bits: u8,
    pub sig: Signature,
    pub aggs: Vec<AggLayout>,
    pub globals: Vec<Global>,
    pub slots: Vec<Slot>,
    pub locs: Vec<Loc>,
    pub blocks: Vec<Block>,
    pub insts: Vec<Inst>,
    /// The type of each value.
    pub values: Vec<Type>,
    /// The function has suspension points; a function that does is refused at level L2.
    pub suspends: bool,
    /// The calling convention is lowered: no signature has a `memory_ret`.
    pub abi_lowered: bool,
}

impl Function {
    pub fn new(name: &str, level: Level, pointer_bits: u8, sig: Signature) -> Function {
        Function {
            name: name.to_string(),
            level,
            pointer_bits,
            sig,
            aggs: Vec::new(),
            globals: Vec::new(),
            slots: Vec::new(),
            locs: Vec::new(),
            blocks: Vec::new(),
            insts: Vec::new(),
            values: Vec::new(),
            suspends: false,
            abi_lowered: false,
        }
    }

    /// The integer type as wide as a pointer.
    pub fn pointer_int(&self) -> Type {
        if self.pointer_bits == 32 {
            Type::I32
        } else {
            Type::I64
        }
    }

    pub fn ty(&self, value: ValueId) -> Type {
        self.values[value.index()]
    }

    pub fn agg(&self, id: AggId) -> &AggLayout {
        &self.aggs[id.index()]
    }

    pub fn inst(&self, id: InstId) -> &Inst {
        &self.insts[id.index()]
    }

    pub fn new_value(&mut self, ty: Type) -> ValueId {
        self.values.push(ty);
        ValueId(self.values.len() as u32 - 1)
    }

    pub fn new_block(&mut self) -> BlockId {
        self.blocks.push(Block::default());
        BlockId(self.blocks.len() as u32 - 1)
    }

    pub fn add_param(&mut self, block: BlockId, ty: Type) -> ValueId {
        let value = self.new_value(ty);
        self.blocks[block.index()].params.push(value);
        value
    }

    pub fn new_slot(&mut self, size: u64, align: u64) -> SlotId {
        self.slots.push(Slot { size, align });
        SlotId(self.slots.len() as u32 - 1)
    }

    pub fn new_loc(&mut self, file: u32, offset: u32) -> LocId {
        let loc = Loc { file, offset };
        if let Some(at) = self.locs.iter().position(|l| *l == loc) {
            return LocId(at as u32);
        }
        self.locs.push(loc);
        LocId(self.locs.len() as u32 - 1)
    }

    /// Adds an instruction with a result of each type at the end of `block`,
    /// or as its terminator.
    pub fn push(
        &mut self,
        block: BlockId,
        op: Op,
        result_types: &[Type],
        loc: Option<LocId>,
    ) -> Vec<ValueId> {
        let results: Vec<ValueId> = result_types.iter().map(|&t| self.new_value(t)).collect();
        let terminator = op.is_terminator();
        self.insts.push(Inst {
            op,
            results: results.clone(),
            loc,
        });
        let id = InstId(self.insts.len() as u32 - 1);
        let block = &mut self.blocks[block.index()];
        if terminator {
            block.term = Some(id);
        } else {
            block.insts.push(id);
        }
        results
    }

    /// The instructions of a block in order, ending with the terminator.
    pub fn block_insts(&self, block: BlockId) -> impl Iterator<Item = InstId> + '_ {
        let block = &self.blocks[block.index()];
        block.insts.iter().copied().chain(block.term)
    }

    /// The edges that leave a block.
    pub fn successors(&self, block: BlockId) -> Vec<BlockId> {
        match self.blocks[block.index()].term {
            Some(term) => self
                .inst(term)
                .op
                .edges()
                .into_iter()
                .map(|e| e.block)
                .collect(),
            None => Vec::new(),
        }
    }

    /// For each block, the blocks with an edge into it; one entry per edge.
    pub fn predecessors(&self) -> Vec<Vec<BlockId>> {
        let mut preds = vec![Vec::new(); self.blocks.len()];
        for at in 0..self.blocks.len() {
            let block = BlockId(at as u32);
            for target in self.successors(block) {
                if let Some(list) = preds.get_mut(target.index()) {
                    list.push(block);
                }
            }
        }
        preds
    }

    /// Replaces each operand through `map`.
    pub fn replace_uses(&mut self, mut map: impl FnMut(ValueId) -> ValueId) {
        for inst in &mut self.insts {
            inst.op.for_each_use_mut(|v| *v = map(*v));
        }
    }
}
