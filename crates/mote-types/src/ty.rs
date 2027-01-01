//! The types of values.

use mote_base::{Id, StableHash, StableHasher, Symbol};

use crate::body::BinaryOp;
use crate::constcode::ConstCode;

pub use crate::list::TyList;

/// What names a definition: its parent, kind, name and place among equals.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DefKey {
    pub parent: Option<DefId>,
    pub kind: DefKind,
    pub name: Symbol,
    /// Counts the earlier siblings of the same kind and name.
    pub disambiguator: u32,
}

/// An interned [`DefKey`], unchanged by edits to bodies.
pub type DefId = Id<DefKey>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefKind {
    Module,
    Function,
    Struct,
    /// A struct behind a counted reference, with identity.
    Class,
    Enum,
    Alias,
    Trait,
    /// An `extend` block that names a trait.
    Extend,
    AssocType,
    Const,
    /// A closure expression, or the value of a function that is named.
    Closure,
    /// The function a vtable holds for a method of a value that is not a
    /// class.
    Entry,
}

impl DefKind {
    pub fn describe(self) -> &'static str {
        match self {
            DefKind::Module => "module",
            DefKind::Function => "function",
            DefKind::Struct => "struct",
            DefKind::Class => "class",
            DefKind::Enum => "enum",
            DefKind::Alias => "type alias",
            DefKind::Trait => "trait",
            DefKind::Extend => "conformance",
            DefKind::AssocType => "associated type",
            DefKind::Const => "constant",
            DefKind::Closure => "closure",
            DefKind::Entry => "vtable entry",
        }
    }

    /// Whether the definition has a body to check and compile.
    pub fn has_body(self) -> bool {
        matches!(self, DefKind::Function | DefKind::Const)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    I128,
    ISize,
    U8,
    U16,
    U32,
    U64,
    U128,
    USize,
}

impl IntTy {
    pub const ALL: [IntTy; 12] = [
        IntTy::I8,
        IntTy::I16,
        IntTy::I32,
        IntTy::I64,
        IntTy::I128,
        IntTy::ISize,
        IntTy::U8,
        IntTy::U16,
        IntTy::U32,
        IntTy::U64,
        IntTy::U128,
        IntTy::USize,
    ];

    pub fn name(self) -> &'static str {
        match self {
            IntTy::I8 => "Int8",
            IntTy::I16 => "Int16",
            IntTy::I32 => "Int32",
            IntTy::I64 => "Int64",
            IntTy::I128 => "Int128",
            IntTy::ISize => "ISize",
            IntTy::U8 => "UInt8",
            IntTy::U16 => "UInt16",
            IntTy::U32 => "UInt32",
            IntTy::U64 => "UInt64",
            IntTy::U128 => "UInt128",
            IntTy::USize => "USize",
        }
    }

    pub fn signed(self) -> bool {
        matches!(
            self,
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128 | IntTy::ISize
        )
    }

    /// Width in bits; pointer sized types count as 64.
    pub fn bits(self) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 | IntTy::ISize | IntTy::USize => 64,
            IntTy::I128 | IntTy::U128 => 128,
        }
    }

    /// Whether the value `magnitude`, negated if `negative`, is in range.
    pub fn holds(self, magnitude: u128, negative: bool) -> bool {
        let top = if self.signed() {
            (1u128 << (self.bits() - 1)) - u128::from(!negative)
        } else if negative {
            0
        } else {
            u128::MAX >> (128 - self.bits())
        };
        magnitude <= top
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatTy {
    F32,
    F64,
}

/// The operation of a constant expression and the integer type it works in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConstOp {
    pub op: BinaryOp,
    pub int: IntTy,
}

impl ConstOp {
    /// The result on two values, `None` when it is not one of the type.
    fn apply(self, a: u64, b: u64) -> Option<u64> {
        let width = self.int.bits().min(64);
        let read = |v: u64| {
            if self.int.signed() {
                let shift = 64 - width;
                i128::from(((v << shift) as i64) >> shift)
            } else {
                i128::from(v)
            }
        };
        let (a, b) = (read(a), read(b));
        let found = match self.op {
            BinaryOp::Add => a.checked_add(b),
            BinaryOp::Subtract => a.checked_sub(b),
            BinaryOp::Multiply => a.checked_mul(b),
            BinaryOp::Divide => a.checked_div(b),
            BinaryOp::Remainder => a.checked_rem(b),
            _ => None,
        }?;
        let (low, high) = if self.int.signed() {
            (-(1i128 << (width - 1)), (1i128 << (width - 1)) - 1)
        } else {
            (0, (1i128 << width) - 1)
        };
        let mask = u64::MAX >> (64 - width);
        (low..=high).contains(&found).then_some(found as u64 & mask)
    }
}

/// The type of the value of a constant argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstType {
    Int(IntTy),
    Bool,
    Char,
    /// An integer literal that no parameter has typed.
    Literal {
        negated: bool,
    },
}

impl ConstType {
    /// The type of an array length.
    pub const LENGTH: ConstType = ConstType::Int(IntTy::USize);

    pub fn of(ty: Ty) -> Option<ConstType> {
        match ty {
            Ty::Int(int) => Some(ConstType::Int(int)),
            Ty::Bool => Some(ConstType::Bool),
            Ty::Char => Some(ConstType::Char),
            _ => None,
        }
    }

    pub fn ty(self) -> Option<Ty> {
        match self {
            ConstType::Int(int) => Some(Ty::Int(int)),
            ConstType::Bool => Some(Ty::Bool),
            ConstType::Char => Some(Ty::Char),
            ConstType::Literal { .. } => None,
        }
    }
}

impl StableHash for ConstType {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        let (tag, extra) = match *self {
            ConstType::Int(int) => (0, int as u8),
            ConstType::Bool => (1, 0),
            ConstType::Char => (2, 0),
            ConstType::Literal { negated } => (3, u8::from(negated)),
        };
        hasher.write_u8(tag);
        hasher.write_u8(extra);
    }
}

/// A type. `Var` occurs only while a body is checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Null,
    Never,
    Bool,
    Char,
    Int(IntTy),
    Float(FloatTy),
    String,
    StrSlice,
    /// A struct or enum and its type arguments.
    Adt(DefId, TyList),
    /// A type parameter of the enclosing item, by position.
    Param(u32),
    /// An associated type of a trait, at a type and the trait's arguments,
    /// that no conformance fixes.
    Proj(DefId, TyList),
    /// `fn(A) -> R`: the conventions, then the parameters and the result.
    Fn(u64, TyList),
    /// The type of one closure; [`crate::callable`] reads it.
    Closure(DefId, TyList),
    /// A `dyn` type of one regular trait; [`crate::dyns`] reads it.
    Dyn(DefId, TyList),
    Var(u32),
    /// The value of a constant argument, the bits of an integer, `Bool` or
    /// `Char`.
    Len(u64, ConstType),
    /// An operation on constant arguments that names a parameter.
    Expr(ConstOp, TyList),
    /// Any other constant expression that names a parameter, at the arguments
    /// of the item it is written in.
    Code(ConstCode, TyList),
    /// Stands for a type that was reported; it matches every type.
    Error,
}

impl Ty {
    pub const INT: Ty = Ty::Int(IntTy::I64);
    pub const FLOAT: Ty = Ty::Float(FloatTy::F64);

    /// A struct or enum without type arguments.
    pub fn adt(def: DefId) -> Ty {
        Ty::Adt(def, TyList::EMPTY)
    }

    /// A constant expression, folded once every operand is a value. One that
    /// has no result stays an expression.
    pub fn constant(op: ConstOp, args: TyList) -> Ty {
        match *args.as_slice() {
            _ if args.as_slice().contains(&Ty::Error) => Ty::Error,
            [Ty::Len(a, _), Ty::Len(b, _)] => match op.apply(a, b) {
                Some(value) => Ty::Len(value, ConstType::Int(op.int)),
                None => Ty::Expr(op, args),
            },
            [a, b]
                if matches!(op.op, BinaryOp::Add | BinaryOp::Multiply) && order(b) < order(a) =>
            {
                Ty::Expr(op, TyList::new(&[b, a]))
            }
            _ => Ty::Expr(op, args),
        }
    }

    /// The type with each parameter replaced by its argument.
    pub fn substitute(self, args: &[Ty]) -> Ty {
        match self {
            Ty::Param(at) => args.get(at as usize).copied().unwrap_or(Ty::Error),
            Ty::Adt(def, list) => Ty::Adt(def, list.substitute(args)),
            Ty::Proj(def, list) => Ty::Proj(def, list.substitute(args)),
            Ty::Fn(shape, list) => Ty::Fn(shape, list.substitute(args)),
            Ty::Closure(def, list) => Ty::Closure(def, list.substitute(args)),
            Ty::Dyn(def, list) => Ty::Dyn(def, list.substitute(args)),
            Ty::Expr(op, list) => Ty::constant(op, list.substitute(args)),
            Ty::Code(code, list) => Ty::Code(code, list.substitute(args)),
            other => other,
        }
    }

    /// The name of a type that names no struct, enum or parameter.
    pub fn builtin_name(self) -> Option<&'static str> {
        Some(match self {
            Ty::Null => "Null",
            Ty::Never => "Never",
            Ty::Bool => "Bool",
            Ty::Char => "Char",
            Ty::Int(int) => int.name(),
            Ty::Float(FloatTy::F32) => "Float32",
            Ty::Float(FloatTy::F64) => "Float64",
            Ty::String => "String",
            Ty::StrSlice => "StrSlice",
            Ty::Adt(..)
            | Ty::Param(_)
            | Ty::Proj(..)
            | Ty::Fn(..)
            | Ty::Closure(..)
            | Ty::Dyn(..)
            | Ty::Var(_)
            | Ty::Len(..)
            | Ty::Expr(..)
            | Ty::Code(..)
            | Ty::Error => {
                return None;
            }
        })
    }

    /// The types a struct, enum, projection or callable is made of.
    pub fn arguments(self) -> Option<TyList> {
        match self {
            Ty::Adt(_, list)
            | Ty::Proj(_, list)
            | Ty::Fn(_, list)
            | Ty::Closure(_, list)
            | Ty::Dyn(_, list)
            | Ty::Expr(_, list)
            | Ty::Code(_, list) => Some(list),
            _ => None,
        }
    }

    /// The same kind of type with other arguments.
    pub fn with_arguments(self, list: TyList) -> Ty {
        match self {
            Ty::Adt(def, _) => Ty::Adt(def, list),
            Ty::Proj(def, _) => Ty::Proj(def, list),
            Ty::Fn(shape, _) => Ty::Fn(shape, list),
            Ty::Closure(def, _) => Ty::Closure(def, list),
            Ty::Dyn(def, _) => Ty::Dyn(def, list),
            Ty::Expr(op, _) => Ty::constant(op, list),
            Ty::Code(code, _) => Ty::Code(code, list),
            other => other,
        }
    }

    /// The type a built-in name stands for.
    pub fn primitive(name: &str) -> Option<Ty> {
        Some(match name {
            "Null" => Ty::Null,
            "Never" => Ty::Never,
            "Bool" => Ty::Bool,
            "Char" => Ty::Char,
            "Int" => Ty::INT,
            "Float" => Ty::FLOAT,
            "Float32" => Ty::Float(FloatTy::F32),
            "Float64" => Ty::Float(FloatTy::F64),
            "String" => Ty::String,
            "StrSlice" => Ty::StrSlice,
            _ => Ty::Int(*IntTy::ALL.iter().find(|i| i.name() == name)?),
        })
    }
}

impl StableHash for Ty {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        if let Ty::Adt(def, args) = *self {
            hasher.write_u8(8);
            hasher.write_u32(def.index());
            args.stable_hash(hasher);
            return;
        }
        if let Ty::Proj(def, args) = *self {
            hasher.write_u8(12);
            hasher.write_u32(def.index());
            args.stable_hash(hasher);
            return;
        }
        if let Ty::Fn(shape, args) = *self {
            hasher.write_u8(16);
            hasher.write_u64(shape);
            args.stable_hash(hasher);
            return;
        }
        if let Ty::Closure(def, args) = *self {
            hasher.write_u8(17);
            hasher.write_u32(def.index());
            args.stable_hash(hasher);
            return;
        }
        if let Ty::Dyn(def, args) = *self {
            hasher.write_u8(18);
            hasher.write_u32(def.index());
            args.stable_hash(hasher);
            return;
        }
        if let Ty::Expr(op, args) = *self {
            hasher.write_u8(14);
            hasher.write_u8(op.op as u8);
            hasher.write_u8(op.int as u8);
            args.stable_hash(hasher);
            return;
        }
        if let Ty::Code(code, args) = *self {
            hasher.write_u8(15);
            hasher.write_u128(code.fingerprint().0);
            args.stable_hash(hasher);
            return;
        }
        if let Ty::Len(length, of) = *self {
            hasher.write_u8(13);
            hasher.write_u64(length);
            of.stable_hash(hasher);
            return;
        }
        let (tag, extra) = match *self {
            Ty::Null => (0, 0),
            Ty::Never => (1, 0),
            Ty::Bool => (2, 0),
            Ty::Char => (3, 0),
            Ty::Int(int) => (4, int as u32),
            Ty::Float(float) => (5, float as u32),
            Ty::String => (6, 0),
            Ty::StrSlice => (7, 0),
            Ty::Adt(def, _) => (8, def.index()),
            Ty::Var(var) => (9, var),
            Ty::Error => (10, 0),
            Ty::Param(at) => (11, at),
            Ty::Proj(def, _) => (12, def.index()),
            Ty::Len(..) => (13, 0),
            Ty::Expr(..) => (14, 0),
            Ty::Code(..) => (15, 0),
            Ty::Fn(..) => (16, 0),
            Ty::Closure(..) => (17, 0),
            Ty::Dyn(..) => (18, 0),
        };
        hasher.write_u8(tag);
        hasher.write_u32(extra);
    }
}

/// The order of the operands of `+` and `*`, so that `N + 1` is `1 + N`.
fn order(ty: Ty) -> (u8, u64) {
    match ty {
        Ty::Len(value, _) => (0, value),
        Ty::Param(at) => (1, u64::from(at)),
        _ => (2, 0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integer_ranges() {
        assert!(IntTy::I8.holds(128, true));
        assert!(!IntTy::I8.holds(128, false));
        assert!(IntTy::U8.holds(255, false));
        assert!(!IntTy::U8.holds(1, true));
        assert!(IntTy::U8.holds(0, true));
        assert!(IntTy::U128.holds(u128::MAX, false));
        assert!(IntTy::I128.holds(1 << 127, true));
        assert!(!IntTy::I128.holds(1 << 127, false));
    }
}
