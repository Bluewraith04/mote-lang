//! Values set from outside and the revision that last changed each.

use std::mem::size_of;

use parking_lot::RwLock;

use crate::cx::Cx;
use crate::db::MemoryUse;
use crate::query::{Durability, Input, Revision};
use crate::runtime::{Dep, Shared, Stamp, Table};
use crate::slots::Slots;

struct State<V> {
    value: Option<V>,
    changed_at: Revision,
    durability: Durability,
}

pub(crate) struct Cell<V>(RwLock<State<V>>);

impl<V> Default for Cell<V> {
    fn default() -> Self {
        Cell(RwLock::new(State {
            value: None,
            changed_at: Revision::default(),
            durability: Durability::Low,
        }))
    }
}

pub(crate) struct InputTable<I: Input> {
    slots: Slots<I::Key, Cell<I::Value>>,
}

impl<I: Input> Default for InputTable<I> {
    fn default() -> Self {
        InputTable {
            slots: Slots::default(),
        }
    }
}

impl<I: Input> InputTable<I> {
    /// The slot of `key`, its value and its durability.
    pub fn read(&self, key: I::Key) -> (u32, Option<I::Value>, Durability) {
        let slot = self.slots.id(&key);
        let entry = self.slots.get(slot);
        let state = entry.data.0.read();
        (slot, state.value.clone(), state.durability)
    }

    /// Stores a value and reports whether dependents have to be checked.
    pub fn set(
        &self,
        db: &Shared,
        next: Revision,
        key: I::Key,
        value: Option<I::Value>,
        durability: Durability,
    ) -> bool {
        let entry = self.slots.get(self.slots.id(&key));
        let mut state = entry.data.0.write();
        let same = state.value == value;
        if same && (value.is_none() || state.durability == durability) {
            return false;
        }
        // Memos recorded under the old class have to be checked as well.
        db.mark_changed(state.durability.max(durability), next);
        if !same {
            state.changed_at = next;
            state.value = value;
        }
        state.durability = durability;
        true
    }

    /// Every key that has a value.
    pub fn set_keys(&self) -> Vec<I::Key> {
        let all = self.slots.all().into_iter();
        all.filter(|(_, slot)| slot.data.0.read().value.is_some())
            .map(|(_, slot)| slot.key)
            .collect()
    }
}

impl<I: Input> Table for InputTable<I> {
    fn name(&self) -> &'static str {
        I::NAME
    }

    fn describe(&self, slot: u32) -> String {
        format!("{:?}", self.slots.get(slot).key)
    }

    fn refresh(&self, _cx: &Cx<'_>, dep: Dep) -> Stamp {
        let entry = self.slots.get(dep.slot);
        let state = entry.data.0.read();
        Stamp {
            changed_at: state.changed_at,
            durability: state.durability,
        }
    }

    fn memory(&self) -> MemoryUse {
        let entries = self.slots.all().len();
        MemoryUse {
            name: I::NAME,
            entries,
            bytes: entries * size_of::<State<I::Value>>(),
        }
    }
}
