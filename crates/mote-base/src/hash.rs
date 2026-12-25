//! Hashing that gives the same value on every host, and the hash maps of the
//! compiler.

use std::collections::{HashMap, HashSet};
use std::hash::BuildHasher;
use std::sync::OnceLock;

use rustc_hash::{FxHasher, FxSeededState};
use xxhash_rust::xxh3::Xxh3;

use crate::intern::Symbol;
use crate::span::Span;

/// The hasher of [`FxHashMap`] and [`FxHashSet`], seeded by `MOTE_HASH_SEED`, or by 0.
///
/// No output depends on the seed; the determinism tests vary it.
#[derive(Clone)]
pub struct Seeded(FxSeededState);

impl Default for Seeded {
    fn default() -> Seeded {
        static SEED: OnceLock<usize> = OnceLock::new();
        let seed = *SEED.get_or_init(|| {
            let given = std::env::var("MOTE_HASH_SEED").ok();
            given
                .and_then(|seed| seed.parse::<u64>().ok())
                .map_or(0, |seed| seed as usize)
        });
        Seeded(FxSeededState::with_seed(seed))
    }
}

impl BuildHasher for Seeded {
    type Hasher = FxHasher;

    fn build_hasher(&self) -> FxHasher {
        self.0.build_hasher()
    }
}

/// A hash map; its order of iteration is not fixed.
pub type FxHashMap<K, V> = HashMap<K, V, Seeded>;

/// A hash set; its order of iteration is not fixed.
pub type FxHashSet<K> = HashSet<K, Seeded>;

/// 128-bit identity of a value. It is not a security hash.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Fingerprint(pub u128);

impl Fingerprint {
    pub fn low64(self) -> u64 {
        self.0 as u64
    }

    pub fn of<T: StableHash + ?Sized>(value: &T) -> Fingerprint {
        let mut hasher = StableHasher::new();
        value.stable_hash(&mut hasher);
        hasher.finish()
    }
}

/// Seedless xxh3-128 over little-endian encodings.
#[derive(Default)]
pub struct StableHasher {
    state: Xxh3,
}

impl StableHasher {
    pub fn new() -> StableHasher {
        StableHasher::default()
    }

    pub fn write_u8(&mut self, value: u8) {
        self.state.update(&[value]);
    }

    pub fn write_u32(&mut self, value: u32) {
        self.state.update(&value.to_le_bytes());
    }

    pub fn write_u64(&mut self, value: u64) {
        self.state.update(&value.to_le_bytes());
    }

    pub fn write_u128(&mut self, value: u128) {
        self.state.update(&value.to_le_bytes());
    }

    /// Writes a length followed by the bytes.
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.write_u64(bytes.len() as u64);
        self.state.update(bytes);
    }

    pub fn finish(&self) -> Fingerprint {
        Fingerprint(self.state.digest128())
    }
}

/// Implemented by every value whose hash is stored or printed.
pub trait StableHash {
    fn stable_hash(&self, hasher: &mut StableHasher);
}

macro_rules! integers {
    ($($kind:ty => $write:ident as $wide:ty,)*) => {$(
        impl StableHash for $kind {
            fn stable_hash(&self, hasher: &mut StableHasher) {
                hasher.$write(*self as $wide);
            }
        }
    )*};
}

integers! {
    bool => write_u8 as u8,
    u8 => write_u8 as u8,
    u32 => write_u32 as u32,
    i32 => write_u32 as u32,
    u64 => write_u64 as u64,
    i64 => write_u64 as u64,
    usize => write_u64 as u64,
    u128 => write_u128 as u128,
}

impl StableHash for str {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_bytes(self.as_bytes());
    }
}

impl StableHash for String {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.as_str().stable_hash(hasher);
    }
}

impl<T: StableHash> StableHash for [T] {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.len() as u64);
        self.iter().for_each(|item| item.stable_hash(hasher));
    }
}

impl<T: StableHash> StableHash for Vec<T> {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.as_slice().stable_hash(hasher);
    }
}

impl<T: StableHash> StableHash for Option<T> {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        match self {
            None => hasher.write_u8(0),
            Some(value) => {
                hasher.write_u8(1);
                value.stable_hash(hasher);
            }
        }
    }
}

impl<T: StableHash + ?Sized> StableHash for std::sync::Arc<T> {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        (**self).stable_hash(hasher);
    }
}

impl StableHash for () {
    fn stable_hash(&self, _: &mut StableHasher) {}
}

impl<A: StableHash, B: StableHash> StableHash for (A, B) {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.0.stable_hash(hasher);
        self.1.stable_hash(hasher);
    }
}

impl StableHash for Symbol {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.as_str().stable_hash(hasher);
    }
}

impl StableHash for Span {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u32(self.file.index());
        hasher.write_u32(self.lo());
        hasher.write_u32(self.hi());
        hasher.write_u32(self.expn.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::intern;

    #[test]
    fn encodings_are_fixed() {
        let mut hasher = StableHasher::new();
        hasher.write_bytes(b"mote");
        let by_hand = xxhash_rust::xxh3::xxh3_128(b"\x04\0\0\0\0\0\0\0mote");
        assert_eq!(hasher.finish(), Fingerprint(by_hand));
        assert_eq!(Fingerprint::of(&intern("mote")), Fingerprint(by_hand));
    }

    #[test]
    fn lengths_separate_sequences() {
        let joined = vec!["ab".to_string(), "c".to_string()];
        let split = vec!["a".to_string(), "bc".to_string()];
        assert_ne!(Fingerprint::of(&joined), Fingerprint::of(&split));
    }
}
