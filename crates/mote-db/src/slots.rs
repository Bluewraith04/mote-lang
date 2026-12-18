//! A sharded, append-only map from keys to numbered slots.

use std::hash::{BuildHasher, BuildHasherDefault, Hash};
use std::sync::Arc;

use parking_lot::RwLock;
use rustc_hash::{FxHashMap, FxHasher};

const SHARD_BITS: u32 = 6;
const SHARDS: usize = 1 << SHARD_BITS;

pub(crate) struct Slot<K, S> {
    pub key: K,
    pub data: S,
}

struct Shard<K, S> {
    ids: FxHashMap<K, u32>,
    slots: Vec<Arc<Slot<K, S>>>,
}

/// A slot's number never changes and the slot is never removed.
pub(crate) struct Slots<K, S> {
    shards: Box<[RwLock<Shard<K, S>>]>,
}

impl<K, S> Default for Slots<K, S> {
    fn default() -> Self {
        let shard = || {
            RwLock::new(Shard {
                ids: FxHashMap::default(),
                slots: Vec::new(),
            })
        };
        Slots {
            shards: (0..SHARDS).map(|_| shard()).collect(),
        }
    }
}

impl<K: Clone + Eq + Hash, S: Default> Slots<K, S> {
    fn shard(&self, key: &K) -> usize {
        let hash = BuildHasherDefault::<FxHasher>::default().hash_one(key);
        (hash >> (u64::BITS - SHARD_BITS)) as usize
    }

    /// Runs `read` on the slot of `key`, if it has one, without cloning it.
    #[inline]
    pub fn with<R>(&self, key: &K, read: impl FnOnce(u32, &S) -> R) -> Option<R> {
        let shard = self.shards[self.shard(key)].read();
        let &id = shard.ids.get(key)?;
        Some(read(id, &shard.slots[(id >> SHARD_BITS) as usize].data))
    }

    /// The number of the slot of `key`, adding the slot on first sight.
    pub fn id(&self, key: &K) -> u32 {
        let index = self.shard(key);
        if let Some(&id) = self.shards[index].read().ids.get(key) {
            return id;
        }
        let mut shard = self.shards[index].write();
        if let Some(&id) = shard.ids.get(key) {
            return id;
        }
        let local = u32::try_from(shard.slots.len()).expect("a table holds under 2^32 keys");
        assert!(local < 1 << (32 - SHARD_BITS), "a table shard is full");
        let id = local << SHARD_BITS | index as u32;
        shard.slots.push(Arc::new(Slot {
            key: key.clone(),
            data: S::default(),
        }));
        shard.ids.insert(key.clone(), id);
        id
    }

    pub fn get(&self, id: u32) -> Arc<Slot<K, S>> {
        let shard = self.shards[id as usize % SHARDS].read();
        shard.slots[(id >> SHARD_BITS) as usize].clone()
    }

    /// Every slot with its number.
    pub fn all(&self) -> Vec<(u32, Arc<Slot<K, S>>)> {
        let mut all = Vec::new();
        for (index, shard) in self.shards.iter().enumerate() {
            let shard = shard.read();
            all.extend(shard.slots.iter().enumerate().map(|(local, slot)| {
                let id = (local as u32) << SHARD_BITS | index as u32;
                (id, slot.clone())
            }));
        }
        all
    }
}
