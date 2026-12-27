//! The spelling of the operations in the text form.

use crate::ir::{BinOp, CastOp, FaultKind, FloatPred, IntPred, Intrinsic, Lane, OvfOp, Type, UnOp};

macro_rules! table {
    ($name:ident, $ty:ty, $($variant:path => $text:literal),* $(,)?) => {
        pub const $name: &[($ty, &str)] = &[$(($variant, $text)),*];
    };
}

table!(UNARY, UnOp, UnOp::Neg => "neg", UnOp::Not => "not", UnOp::Fneg => "fneg");

table!(
    BINARY, BinOp,
    BinOp::Add => "add", BinOp::Sub => "sub", BinOp::Mul => "mul", BinOp::And => "and",
    BinOp::Or => "or", BinOp::Xor => "xor", BinOp::Shl => "shl", BinOp::Lshr => "lshr",
    BinOp::Ashr => "ashr", BinOp::Sdiv => "sdiv", BinOp::Udiv => "udiv", BinOp::Srem => "srem",
    BinOp::Urem => "urem", BinOp::Fadd => "fadd", BinOp::Fsub => "fsub", BinOp::Fmul => "fmul",
    BinOp::Fdiv => "fdiv",
);

table!(
    OVERFLOW, OvfOp,
    OvfOp::AddS => "add_ovf_s", OvfOp::AddU => "add_ovf_u", OvfOp::SubS => "sub_ovf_s",
    OvfOp::SubU => "sub_ovf_u", OvfOp::MulS => "mul_ovf_s", OvfOp::MulU => "mul_ovf_u",
);

table!(
    CASTS, CastOp,
    CastOp::Zext => "zext", CastOp::Sext => "sext", CastOp::Trunc => "trunc",
    CastOp::Bitcast => "bitcast", CastOp::Sitofp => "sitofp", CastOp::Uitofp => "uitofp",
    CastOp::FptosiSat => "fptosi_sat", CastOp::FptouiSat => "fptoui_sat",
    CastOp::Fpext => "fpext", CastOp::Fptrunc => "fptrunc",
);

table!(
    INT_PREDS, IntPred,
    IntPred::Eq => "eq", IntPred::Ne => "ne", IntPred::Slt => "slt", IntPred::Sle => "sle",
    IntPred::Sgt => "sgt", IntPred::Sge => "sge", IntPred::Ult => "ult", IntPred::Ule => "ule",
    IntPred::Ugt => "ugt", IntPred::Uge => "uge",
);

table!(
    FLOAT_PREDS, FloatPred,
    FloatPred::Oeq => "oeq", FloatPred::One => "one", FloatPred::Olt => "olt",
    FloatPred::Ole => "ole", FloatPred::Ogt => "ogt", FloatPred::Oge => "oge",
    FloatPred::Ord => "ord", FloatPred::Uno => "uno", FloatPred::Ueq => "ueq",
    FloatPred::Une => "une", FloatPred::Ult => "f_ult", FloatPred::Ule => "f_ule",
    FloatPred::Ugt => "f_ugt", FloatPred::Uge => "f_uge",
);

table!(
    FAULTS, FaultKind,
    FaultKind::OverflowAdd => "overflow_add", FaultKind::OverflowSub => "overflow_sub",
    FaultKind::OverflowMul => "overflow_mul", FaultKind::OverflowNeg => "overflow_neg",
    FaultKind::OverflowDiv => "overflow_div", FaultKind::OverflowRem => "overflow_rem",
    FaultKind::DivideByZero => "divide_by_zero", FaultKind::RemainderByZero => "remainder_by_zero",
    FaultKind::ShiftOutOfRange => "shift_out_of_range",
    FaultKind::UnwrapNull => "unwrap_null",
    FaultKind::NullAddress => "null_address",
    FaultKind::Misaligned => "misaligned",
    FaultKind::BrokenPipe => "broken_pipe",
    FaultKind::ContractViolated => "contract_violated",
    FaultKind::Reported => "reported",
);

/// The text of a value of the table.
pub fn name_of<T: Copy + PartialEq>(table: &[(T, &'static str)], value: T) -> &'static str {
    table
        .iter()
        .find(|(v, _)| *v == value)
        .map_or("?", |(_, name)| name)
}

/// The value the table gives for a text.
pub fn lookup<T: Copy>(table: &[(T, &'static str)], text: &str) -> Option<T> {
    table
        .iter()
        .find(|(_, name)| *name == text)
        .map(|(v, _)| *v)
}

/// The index fault carries the length in its name.
const INDEX_FAULT: &str = "index_out_of_bounds_";

pub fn fault_name(kind: FaultKind) -> String {
    match kind {
        FaultKind::IndexOutOfBounds(length) => format!("{INDEX_FAULT}{length}"),
        kind => name_of(FAULTS, kind).to_string(),
    }
}

pub fn fault_kind(text: &str) -> Option<FaultKind> {
    match text.strip_prefix(INDEX_FAULT) {
        Some(length) => length.parse().ok().map(FaultKind::IndexOutOfBounds),
        None => lookup(FAULTS, text),
    }
}

pub fn intrinsic(text: &str) -> Option<Intrinsic> {
    Intrinsic::ALL.iter().copied().find(|i| i.name() == text)
}

/// The text of a scalar type; aggregates are written by their layout.
pub fn scalar_name(ty: Type) -> Option<&'static str> {
    Some(match ty {
        Type::I1 => "i1",
        Type::I8 => "i8",
        Type::I16 => "i16",
        Type::I32 => "i32",
        Type::I64 => "i64",
        Type::I128 => "i128",
        Type::F32 => "f32",
        Type::F64 => "f64",
        Type::Ptr => "ptr",
        Type::Agg(_) | Type::Vec(..) => return None,
    })
}

pub fn scalar_from_name(text: &str) -> Option<Type> {
    Some(match text {
        "i1" => Type::I1,
        "i8" => Type::I8,
        "i16" => Type::I16,
        "i32" => Type::I32,
        "i64" => Type::I64,
        "i128" => Type::I128,
        "f32" => Type::F32,
        "f64" => Type::F64,
        "ptr" => Type::Ptr,
        _ => return None,
    })
}

/// A vector type written as its lane and the number of lanes, such as `i32x4`.
pub fn vector_from_name(text: &str) -> Option<Type> {
    let (lane, lanes) = text.split_once('x')?;
    let lane = Lane::ALL.iter().copied().find(|l| l.name() == lane)?;
    Some(Type::Vec(lane, lanes.parse().ok()?))
}
