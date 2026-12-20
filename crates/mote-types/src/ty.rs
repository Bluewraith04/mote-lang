//! The types of values.

use mote_base::{Id, StableHash, StableHasher, Symbol};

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
    Enum,
    Alias,
}

impl DefKind {
    pub fn describe(self) -> &'static str {
        match self {
            DefKind::Module => "module",
            DefKind::Function => "function",
            DefKind::Struct => "struct",
            DefKind::Enum => "enum",
            DefKind::Alias => "type alias",
        }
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
    /// A struct or enum.
    Adt(DefId),
    Var(u32),
    /// Stands for a type that was reported; it matches every type.
    Error,
}

impl Ty {
    pub const INT: Ty = Ty::Int(IntTy::I64);
    pub const FLOAT: Ty = Ty::Float(FloatTy::F64);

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
        let (tag, extra) = match *self {
            Ty::Null => (0, 0),
            Ty::Never => (1, 0),
            Ty::Bool => (2, 0),
            Ty::Char => (3, 0),
            Ty::Int(int) => (4, int as u32),
            Ty::Float(float) => (5, float as u32),
            Ty::String => (6, 0),
            Ty::StrSlice => (7, 0),
            Ty::Adt(def) => (8, def.index()),
            Ty::Var(var) => (9, var),
            Ty::Error => (10, 0),
        };
        hasher.write_u8(tag);
        hasher.write_u32(extra);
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
