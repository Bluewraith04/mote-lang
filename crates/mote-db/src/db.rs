//! The database, its write transactions and read snapshots.

use std::hash::Hash;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;

use mote_base::{CancelToken, Cancelled, Id, Limits};
use rustc_hash::FxHashSet;

use crate::cx::Cx;
use crate::events::{Event, explain};
use crate::input::InputTable;
use crate::interned::InternTable;
use crate::query::{Durability, Input, Revision};
use crate::runtime::{Dep, Shared};

/// Revisions a memo outlives its last check before `sweep` may drop it.
const SWEEP_AGE: u32 = 3;

/// In what order `par_map` takes its keys.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Schedule {
    #[default]
    Parallel,
    /// One thread, in key order.
    Sequential,
    /// Threads take keys in an order chosen by the seed.
    Random(u64),
}

#[derive(Clone, Debug)]
pub struct DbOptions {
    pub limits: Limits,
    pub threads: usize,
    pub schedule: Schedule,
    /// Computes one green memo in this many again and compares; 0 for none.
    pub verify_one_in: u32,
    /// Prints every computation and check.
    pub log: bool,
    /// Keeps the events for [`Db::events`].
    pub record_events: bool,
}

impl Default for DbOptions {
    fn default() -> Self {
        DbOptions {
            limits: Limits::default(),
            threads: std::thread::available_parallelism().map_or(1, |n| n.get()),
            schedule: Schedule::default(),
            verify_one_in: 0,
            log: false,
            record_events: false,
        }
    }
}

impl DbOptions {
    /// The defaults with `MOTE_DB_VERIFY=1` and `MOTE_DB_LOG=query` applied.
    pub fn from_env() -> DbOptions {
        let is = |name: &str, value: &str| std::env::var_os(name).is_some_and(|v| v == value);
        DbOptions {
            verify_one_in: if is("MOTE_DB_VERIFY", "1") { 16 } else { 0 },
            log: is("MOTE_DB_LOG", "query"),
            ..DbOptions::default()
        }
    }
}

/// Memos, inputs or interned values of one kind. Bytes count what the engine
/// holds, not the heap behind each value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryUse {
    pub name: &'static str,
    pub entries: usize,
    pub bytes: usize,
}

/// Computations of one query and how many gave an equal value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QueryStats {
    pub query: &'static str,
    pub computed: u64,
    pub cut: u64,
}

/// Owns every input, memo and interned value.
pub struct Db {
    shared: Arc<Shared>,
}

// A query that unwinds leaves no partial memo and no claim behind.
impl std::panic::RefUnwindSafe for Shared {}

/// An owned read handle to one revision.
#[derive(Clone)]
pub struct Snapshot {
    shared: Arc<Shared>,
    revision: Revision,
}

/// Changes inputs within one [`Db::write`].
pub struct Writer<'db> {
    shared: &'db Shared,
    next: Revision,
    changed: bool,
}

impl Writer<'_> {
    pub fn set<I: Input>(&mut self, key: I::Key, value: I::Value, durability: Durability) {
        self.store::<I>(key, Some(value), durability);
    }

    pub fn remove<I: Input>(&mut self, key: I::Key) {
        self.store::<I>(key, None, Durability::Low);
    }

    fn store<I: Input>(&mut self, key: I::Key, value: Option<I::Value>, durability: Durability) {
        let (_, table) = self.shared.table::<InputTable<I>>();
        self.changed |= table.set(self.shared, self.next, key, value, durability);
    }

    pub fn intern<T>(&mut self, value: T) -> Id<T>
    where
        T: Clone + Eq + Hash + Send + Sync + 'static,
    {
        self.shared.table::<InternTable<T>>().1.intern(value)
    }
}

impl Db {
    pub fn new(options: DbOptions) -> Db {
        Db {
            shared: Arc::new(Shared::new(options)),
        }
    }

    pub fn revision(&self) -> Revision {
        self.shared.revision()
    }

    /// Runs `body` with no reader running, and starts a new revision if it
    /// changed an input. Running readers are cancelled first.
    pub fn write<R>(&mut self, body: impl FnOnce(&mut Writer<'_>) -> R) -> R {
        self.exclusively(|shared| {
            let mut writer = Writer {
                shared,
                next: Revision(shared.revision().0 + 1),
                changed: false,
            };
            let result = body(&mut writer);
            if writer.changed {
                shared.set_revision(writer.next);
            }
            evict(shared);
            result
        })
    }

    /// Drops the memos that no recently checked memo reaches, and the values
    /// past each capacity.
    pub fn sweep(&mut self) {
        self.exclusively(|shared| {
            let now = shared.revision().0;
            let mut reached = FxHashSet::default();
            let mut memos = Vec::new();
            for (table, content) in shared.all_tables() {
                for (slot, verified_at) in content.memos() {
                    let dep = Dep { table, slot };
                    memos.push(dep);
                    if verified_at.0 + SWEEP_AGE > now {
                        reached.insert(dep);
                    }
                }
            }
            let mut pending: Vec<Dep> = memos
                .iter()
                .copied()
                .filter(|d| reached.contains(d))
                .collect();
            while let Some(dep) = pending.pop() {
                for read in shared.table_at(dep.table).dependencies(dep.slot) {
                    if reached.insert(read) {
                        pending.push(read);
                    }
                }
            }
            for dep in memos.iter().filter(|d| !reached.contains(d)) {
                shared.table_at(dep.table).forget(dep.slot);
            }
            evict(shared);
        });
    }

    fn exclusively<R>(&mut self, body: impl FnOnce(&Shared) -> R) -> R {
        let shared = &*self.shared;
        shared.cancel.lock().cancel();
        let _gate = shared.gate.write();
        // Replaced even if `body` panics, so that readers can run again.
        struct Fresh<'a>(&'a Shared);
        impl Drop for Fresh<'_> {
            fn drop(&mut self) {
                *self.0.cancel.lock() = CancelToken::new();
            }
        }
        let _fresh = Fresh(shared);
        body(shared)
    }

    pub fn snapshot(&self) -> Snapshot {
        Snapshot {
            shared: self.shared.clone(),
            revision: self.revision(),
        }
    }

    /// Reads at the current revision.
    pub fn run<T>(&self, body: impl FnOnce(&Cx<'_>) -> T) -> Result<T, Cancelled> {
        self.snapshot().run(body)
    }

    /// Whether interned values hold more than the limit; a long running
    /// session then makes a new database.
    pub fn interner_over_limit(&self) -> bool {
        let tables = self.shared.all_tables();
        let bytes: usize = tables.map(|(_, t)| t.interned_bytes()).sum();
        bytes as u64 > self.shared.options.limits.interner_bytes
    }

    pub fn memory_report(&self) -> Vec<MemoryUse> {
        let mut report: Vec<MemoryUse> =
            self.shared.all_tables().map(|(_, t)| t.memory()).collect();
        report.sort_by_key(|m| m.name);
        report
    }

    pub fn query_stats(&self) -> Vec<QueryStats> {
        let tables = self.shared.all_tables();
        let mut stats: Vec<QueryStats> = tables.filter_map(|(_, t)| t.stats()).collect();
        stats.sort_by_key(|s| s.query);
        stats
    }

    /// What the engine did, if the options record it.
    pub fn events(&self) -> Vec<Event> {
        self.shared.events.lock().clone()
    }

    /// Why `query(key)` last ran, one line per step of the chain.
    pub fn explain(&self, query: &str, key: &str) -> Vec<String> {
        explain(&self.shared.events.lock(), query, key)
    }
}

fn evict(shared: &Shared) {
    for (_, table) in shared.all_tables() {
        table.evict(shared);
    }
}

impl Snapshot {
    pub fn revision(&self) -> Revision {
        self.revision
    }

    /// Runs `body`, or gives `Cancelled` if a write has superseded the
    /// snapshot's revision or arrives while it runs.
    pub fn run<T>(&self, body: impl FnOnce(&Cx<'_>) -> T) -> Result<T, Cancelled> {
        let shared = &*self.shared;
        let _gate = shared.gate.read();
        if shared.revision() != self.revision {
            return Err(Cancelled);
        }
        let token = shared.cancel.lock().clone();
        let cx = Cx::new(shared, token);
        catch_unwind(AssertUnwindSafe(|| body(&cx))).or_else(|payload| {
            if payload.is::<Cancelled>() {
                Err(Cancelled)
            } else {
                resume_unwind(payload)
            }
        })
    }
}
