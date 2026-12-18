//! Values stored once and named by an id for the life of the database.

use std::hash::Hash;
use std::mem::size_of;

use mote_base::{Arena, Id};
use parking_lot::RwLock;
use rustc_hash::FxHashMap;

use crate::db::MemoryUse;
use crate::runtime::Table;

struct Inner<T> {
    ids: FxHashMap<T, Id<T>>,
    values: Arena<T>,
}

pub(crate) struct InternTable<T>(RwLock<Inner<T>>);

impl<T> Default for InternTable<T> {
    fn default() -> Self {
        InternTable(RwLock::new(Inner {
            ids: FxHashMap::default(),
            values: Arena::new(),
        }))
    }
}

impl<T: Clone + Eq + Hash> InternTable<T> {
    pub fn intern(&self, value: T) -> Id<T> {
        if let Some(&id) = self.0.read().ids.get(&value) {
            return id;
        }
        let mut inner = self.0.write();
        if let Some(&id) = inner.ids.get(&value) {
            return id;
        }
        let Ok(id) = inner.values.push(value.clone()) else {
            mote_base::ice!("an intern table is full");
        };
        inner.ids.insert(value, id);
        id
    }

    pub fn lookup(&self, id: Id<T>) -> T {
        match self.0.read().values.get(id) {
            Some(value) => value.clone(),
            None => mote_base::ice!("{id:?} was not interned here"),
        }
    }
}

impl<T: Clone + Eq + Hash + Send + Sync + 'static> Table for InternTable<T> {
    fn name(&self) -> &'static str {
        std::any::type_name::<T>()
    }

    fn describe(&self, slot: u32) -> String {
        slot.to_string()
    }

    fn interned_bytes(&self) -> usize {
        self.memory().bytes
    }

    fn memory(&self) -> MemoryUse {
        let entries = self.0.read().values.len();
        MemoryUse {
            name: self.name(),
            entries,
            // Each value is held by the arena and by the map.
            bytes: entries * (2 * size_of::<T>() + size_of::<Id<T>>()),
        }
    }
}
