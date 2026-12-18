//! Typed 32-bit ids, append-only arenas and dense id maps.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

use fixedbitset::FixedBitSet;

/// Most elements one arena holds.
pub const MAX_ITEMS: u32 = u32::MAX - 1;

/// Index of a `T`. Ids of different types do not mix.
///
/// ```compile_fail
/// let mut numbers = mote_base::Arena::<u8>::new();
/// let id = numbers.push(1).unwrap();
/// let words = mote_base::Arena::<String>::new();
/// words.get(id);
/// ```
pub struct Id<T> {
    index: u32,
    kind: PhantomData<fn() -> T>,
}

impl<T> Id<T> {
    pub const fn from_u32(index: u32) -> Self {
        Id {
            index,
            kind: PhantomData,
        }
    }

    pub const fn index(self) -> u32 {
        self.index
    }

    pub const fn as_usize(self) -> usize {
        self.index as usize
    }
}

// Written by hand because a derive would require the same trait of `T`.
impl<T> Clone for Id<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Id<T> {}

impl<T> PartialEq for Id<T> {
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index
    }
}

impl<T> Eq for Id<T> {}

impl<T> PartialOrd for Id<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for Id<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.index.cmp(&other.index)
    }
}

impl<T> Hash for Id<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.index.hash(state);
    }
}

impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = std::any::type_name::<T>();
        let short = name.rsplit("::").next().unwrap_or(name);
        write!(f, "{short}#{}", self.index)
    }
}

/// An arena reached its element limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaFull {
    pub limit: u32,
}

/// Append-only storage; an id stays valid for the life of the arena.
#[derive(Debug)]
pub struct Arena<T> {
    items: Vec<T>,
    limit: u32,
}

impl<T> Default for Arena<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Arena<T> {
    pub fn new() -> Self {
        Self::with_limit(MAX_ITEMS)
    }

    pub fn with_limit(limit: u32) -> Self {
        Arena {
            items: Vec::new(),
            limit: limit.min(MAX_ITEMS),
        }
    }

    pub fn push(&mut self, item: T) -> Result<Id<T>, ArenaFull> {
        let full = ArenaFull { limit: self.limit };
        let index = u32::try_from(self.items.len()).map_err(|_| full)?;
        if index >= self.limit {
            return Err(full);
        }
        self.items.push(item);
        Ok(Id::from_u32(index))
    }

    pub fn get(&self, id: Id<T>) -> Option<&T> {
        self.items.get(id.as_usize())
    }

    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        self.items.get_mut(id.as_usize())
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &T)> {
        (0..).map(Id::from_u32).zip(&self.items)
    }
}

impl<T> std::ops::Index<Id<T>> for Arena<T> {
    type Output = T;

    fn index(&self, id: Id<T>) -> &T {
        &self.items[id.as_usize()]
    }
}

/// Dense map from `Id<T>` to `V`, iterated in id order.
#[derive(Debug)]
pub struct IdMap<T, V> {
    slots: Vec<Option<V>>,
    kind: PhantomData<fn() -> T>,
}

impl<T, V> Default for IdMap<T, V> {
    fn default() -> Self {
        IdMap {
            slots: Vec::new(),
            kind: PhantomData,
        }
    }
}

impl<T, V> IdMap<T, V> {
    pub fn insert(&mut self, id: Id<T>, value: V) -> Option<V> {
        if id.as_usize() >= self.slots.len() {
            self.slots.resize_with(id.as_usize() + 1, || None);
        }
        self.slots[id.as_usize()].replace(value)
    }

    pub fn get(&self, id: Id<T>) -> Option<&V> {
        self.slots.get(id.as_usize())?.as_ref()
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &V)> {
        (0..)
            .map(Id::from_u32)
            .zip(&self.slots)
            .filter_map(|(id, slot)| Some((id, slot.as_ref()?)))
    }
}

/// Set of `Id<T>`, iterated in id order.
#[derive(Debug)]
pub struct IdSet<T> {
    bits: FixedBitSet,
    kind: PhantomData<fn() -> T>,
}

impl<T> Default for IdSet<T> {
    fn default() -> Self {
        IdSet {
            bits: FixedBitSet::new(),
            kind: PhantomData,
        }
    }
}

impl<T> IdSet<T> {
    /// Adds `id` and reports whether it was absent.
    pub fn insert(&mut self, id: Id<T>) -> bool {
        self.bits.grow(self.bits.len().max(id.as_usize() + 1));
        !self.bits.put(id.as_usize())
    }

    pub fn contains(&self, id: Id<T>) -> bool {
        self.bits.contains(id.as_usize())
    }

    pub fn iter(&self) -> impl Iterator<Item = Id<T>> + '_ {
        self.bits.ones().map(|index| Id::from_u32(index as u32))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ids_stay_valid_and_limit_is_enforced() {
        let mut arena = Arena::with_limit(2);
        let first = arena.push("a").unwrap();
        let second = arena.push("b").unwrap();
        assert_eq!(arena.push("c"), Err(ArenaFull { limit: 2 }));
        assert_eq!((arena[first], arena[second]), ("a", "b"));
        assert_eq!(format!("{:?}", Id::<String>::from_u32(3)), "String#3");
    }

    #[test]
    fn maps_and_sets_iterate_in_id_order() {
        let mut map = IdMap::<u8, char>::default();
        let mut set = IdSet::<u8>::default();
        for index in [5, 1, 3] {
            map.insert(Id::from_u32(index), 'x');
            assert!(set.insert(Id::from_u32(index)));
        }
        assert!(!set.insert(Id::from_u32(3)));
        let keys: Vec<u32> = map.iter().map(|(id, _)| id.index()).collect();
        assert_eq!(keys, [1, 3, 5]);
        assert_eq!(set.iter().map(Id::index).collect::<Vec<_>>(), [1, 3, 5]);
    }
}
