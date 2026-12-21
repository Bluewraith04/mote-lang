//! What a layout says about a type.

use std::ops::Range;

use mote_base::{StableHash, StableHasher};

/// The bits set in a scalar of `bits` width.
pub(crate) fn mask(bits: u32) -> u128 {
    u128::MAX >> (128 - bits)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarKind {
    Int { signed: bool },
    Float,
    Pointer,
}

/// One machine value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scalar {
    pub kind: ScalarKind,
    pub bits: u32,
    /// The legal bit patterns, inclusive; the range wraps if `start > end`.
    pub valid: (u128, u128),
}

impl Scalar {
    /// A scalar with every bit pattern legal.
    pub fn full(kind: ScalarKind, bits: u32) -> Scalar {
        Scalar {
            kind,
            bits,
            valid: (0, mask(bits)),
        }
    }

    pub fn size(self) -> u64 {
        u64::from(self.bits / 8)
    }

    /// How many bit patterns are not legal values.
    pub fn spare(self) -> u128 {
        let (start, end) = self.valid;
        start.wrapping_sub(end).wrapping_sub(1) & mask(self.bits)
    }

    /// The `at`th pattern after the legal ones.
    pub fn spare_value(self, at: u128) -> u128 {
        self.valid.1.wrapping_add(1).wrapping_add(at) & mask(self.bits)
    }

    /// Whether the bit pattern is a legal value.
    pub fn holds(self, value: u128) -> bool {
        let (start, end) = self.valid;
        if start <= end {
            (start..=end).contains(&value)
        } else {
            value >= start || value <= end
        }
    }

    /// This scalar with `count` more legal patterns after the others.
    pub(crate) fn taking(self, count: u128) -> Scalar {
        let end = self.valid.1.wrapping_add(count) & mask(self.bits);
        Scalar {
            valid: (self.valid.0, end),
            ..self
        }
    }
}

/// Spare bit patterns of a scalar inside a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Niche {
    pub offset: u64,
    pub scalar: Scalar,
}

impl Niche {
    pub fn available(self) -> u128 {
        self.scalar.spare()
    }
}

/// How a value is passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abi {
    /// Never passed.
    Uninhabited,
    Scalar(Scalar),
    /// Two scalars, the first at offset 0.
    ScalarPair(Scalar, Scalar),
    /// In memory; a zero-sized value is passed as nothing.
    Aggregate,
}

/// Where fields are, both lists in declaration order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fields {
    pub offsets: Vec<u64>,
    /// The position of each field in memory order.
    pub memory_index: Vec<u32>,
}

/// One variant of an enum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variant {
    /// Offsets are from the start of the enum.
    pub fields: Fields,
    /// The pattern that marks this variant, where one is stored.
    pub tag: Option<u128>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Variants {
    /// A primitive, a struct or an enum that stores no tag.
    Single,
    /// The tag is at offset 0.
    Tagged { tag: Scalar, variants: Vec<Variant> },
    /// Spare patterns of one variant mark the others.
    Niche {
        /// The variant stored as itself, without a mark.
        untagged: u32,
        /// Where the mark is, with the patterns `untagged` can hold there.
        niche: Niche,
        variants: Vec<Variant>,
    },
}

/// The representation of a type on one target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub abi: Abi,
    /// The fields of a struct.
    pub fields: Fields,
    pub variants: Variants,
    /// The largest set of spare patterns.
    pub niche: Option<Niche>,
    /// No value of the type exists.
    pub uninhabited: bool,
    /// Byte ranges that no field or tag of any variant covers.
    pub padding: Vec<Range<u64>>,
}

impl Layout {
    pub fn is_zero_sized(&self) -> bool {
        self.size == 0
    }
}

impl StableHash for Scalar {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u8(match self.kind {
            ScalarKind::Int { signed: false } => 0,
            ScalarKind::Int { signed: true } => 1,
            ScalarKind::Float => 2,
            ScalarKind::Pointer => 3,
        });
        hasher.write_u32(self.bits);
        hasher.write_u128(self.valid.0);
        hasher.write_u128(self.valid.1);
    }
}

impl StableHash for Niche {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.offset.stable_hash(hasher);
        self.scalar.stable_hash(hasher);
    }
}

impl StableHash for Fields {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.offsets.stable_hash(hasher);
        self.memory_index.stable_hash(hasher);
    }
}

impl StableHash for Variant {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.fields.stable_hash(hasher);
        self.tag.is_some().stable_hash(hasher);
        hasher.write_u128(self.tag.unwrap_or(0));
    }
}

impl StableHash for Layout {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.size.stable_hash(hasher);
        self.align.stable_hash(hasher);
        match self.abi {
            Abi::Uninhabited => hasher.write_u8(0),
            Abi::Scalar(a) => {
                hasher.write_u8(1);
                a.stable_hash(hasher);
            }
            Abi::ScalarPair(a, b) => {
                hasher.write_u8(2);
                a.stable_hash(hasher);
                b.stable_hash(hasher);
            }
            Abi::Aggregate => hasher.write_u8(3),
        }
        self.fields.stable_hash(hasher);
        match &self.variants {
            Variants::Single => hasher.write_u8(0),
            Variants::Tagged { tag, variants } => {
                hasher.write_u8(1);
                tag.stable_hash(hasher);
                variants.stable_hash(hasher);
            }
            Variants::Niche {
                untagged,
                niche,
                variants,
            } => {
                hasher.write_u8(2);
                untagged.stable_hash(hasher);
                niche.stable_hash(hasher);
                variants.stable_hash(hasher);
            }
        }
        self.niche.is_some().stable_hash(hasher);
        if let Some(niche) = self.niche {
            niche.stable_hash(hasher);
        }
        self.uninhabited.stable_hash(hasher);
        hasher.write_u64(self.padding.len() as u64);
        for range in &self.padding {
            range.start.stable_hash(hasher);
            range.end.stable_hash(hasher);
        }
    }
}
