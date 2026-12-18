//! The state shared by every reader and the per-thread state of one reader.

use std::any::{Any, TypeId};
use std::cell::RefCell;
use std::hash::{BuildHasher, BuildHasherDefault};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use mote_base::{CancelToken, DiagSink, Diagnostic};
use parking_lot::{Mutex, RwLock};
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};

use crate::cx::Cx;
use crate::db::{DbOptions, MemoryUse, QueryStats};
use crate::events::{Event, EventKind};
use crate::query::{Durability, Participant, Revision};

/// Most kinds of query, input and interned value in one database.
const TABLES: usize = 512;

/// One slot of one table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Dep {
    pub table: u32,
    pub slot: u32,
}

/// The frame of a call that records for no memo of its own.
pub(crate) const SCRATCH: Dep = Dep {
    table: u32::MAX,
    slot: 0,
};

/// When a result last differed and how rarely its inputs change.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Stamp {
    pub changed_at: Revision,
    pub durability: Durability,
}

/// The dependencies a computation has read, in first-read order.
#[derive(Clone, Debug)]
pub(crate) struct Reads {
    pub deps: Vec<Dep>,
    seen: FxHashSet<Dep>,
    pub durability: Durability,
}

impl Default for Reads {
    fn default() -> Self {
        Reads {
            deps: Vec::new(),
            seen: FxHashSet::default(),
            durability: Durability::High,
        }
    }
}

impl Reads {
    pub fn add(&mut self, dep: Dep, durability: Durability) {
        self.durability = self.durability.min(durability);
        if self.seen.insert(dep) {
            self.deps.push(dep);
        }
    }
}

/// One query in progress on this thread.
pub(crate) struct Frame {
    pub dep: Dep,
    /// Checking old dependencies, not running the function.
    pub verifying: bool,
    /// Lowest stack position this frame reaches through a cycle.
    pub low: usize,
    pub cyclic: bool,
    pub reads: Reads,
    pub diags: DiagSink,
}

/// A finished member of a cycle whose first member is still running.
pub(crate) struct Pending {
    pub dep: Dep,
    pub low: usize,
    pub reads: Reads,
}

/// The queries one thread is computing.
pub(crate) struct Worker {
    pub id: u64,
    pub stack: RefCell<Vec<Frame>>,
    pub pending: RefCell<Vec<Pending>>,
}

/// Unwinds to the verifying frame at this position, which then computes.
pub(crate) struct Restart(pub usize);

/// Unwinds a thread that would close a ring of waiting threads.
pub(crate) struct Backoff(pub Dep);

/// What the engine asks of a table without knowing its types.
///
/// Inputs and interned values hold no memos and keep the defaults.
pub(crate) trait Table: Any + Send + Sync {
    fn name(&self) -> &'static str;

    fn describe(&self, slot: u32) -> String;

    /// Brings the slot up to date.
    fn refresh(&self, _cx: &Cx<'_>, _dep: Dep) -> Stamp {
        mote_base::ice!("{} is not a dependency", self.name())
    }

    fn recovers(&self) -> bool {
        false
    }

    fn participant(&self, _slot: u32) -> Participant {
        mote_base::ice!("{} is in no cycle", self.name())
    }

    /// Gives a member of a cycle its recovery value.
    fn recover(&self, _cx: &Cx<'_>, _dep: Dep, _cycle: &[Participant], _: &Reads, _: &[Dep]) {
        mote_base::ice!("{} is in no cycle", self.name())
    }

    /// Ends the claim of `worker` on the slot.
    fn release(&self, _slot: u32, _worker: u64) {}

    fn wait_unclaimed(&self, _cx: &Cx<'_>, _dep: Dep) {}

    fn diagnostics(&self, _slot: u32) -> Vec<Diagnostic> {
        Vec::new()
    }

    /// What the memo read, with the other members of its cycle.
    fn dependencies(&self, _slot: u32) -> Vec<Dep> {
        Vec::new()
    }

    /// Every memo and the revision that last found it up to date.
    fn memos(&self) -> Vec<(u32, Revision)> {
        Vec::new()
    }

    fn forget(&self, _slot: u32) {}

    /// Drops the least recently used values past the capacity.
    fn evict(&self, _db: &Shared) {}

    fn memory(&self) -> MemoryUse;

    /// Bytes this table holds as interned values.
    fn interned_bytes(&self) -> usize {
        0
    }

    fn stats(&self) -> Option<QueryStats> {
        None
    }
}

/// One table, found by the id of its type.
type Registered = OnceLock<(TypeId, Box<dyn Table>)>;

pub(crate) struct Shared {
    revision: AtomicU32,
    /// Per class, the last revision that changed an input at least as durable.
    last_changed: [AtomicU32; 3],
    tables: Box<[Registered]>,
    /// Held for reading while queries run and for writing while inputs change.
    pub gate: RwLock<()>,
    pub cancel: Mutex<CancelToken>,
    /// Which thread waits for which.
    pub waits: Mutex<FxHashMap<u64, u64>>,
    workers: AtomicU64,
    pub options: DbOptions,
    pub events: Mutex<Vec<Event>>,
}

impl Shared {
    pub fn new(options: DbOptions) -> Shared {
        Shared {
            revision: AtomicU32::new(1),
            last_changed: Default::default(),
            tables: (0..TABLES).map(|_| OnceLock::new()).collect(),
            gate: RwLock::new(()),
            cancel: Mutex::new(CancelToken::new()),
            waits: Mutex::default(),
            workers: AtomicU64::new(0),
            options,
            events: Mutex::default(),
        }
    }

    pub fn revision(&self) -> Revision {
        Revision(self.revision.load(Ordering::Acquire))
    }

    pub fn set_revision(&self, revision: Revision) {
        self.revision.store(revision.0, Ordering::Release);
    }

    pub fn last_changed(&self, durability: Durability) -> Revision {
        Revision(self.last_changed[durability as usize].load(Ordering::Acquire))
    }

    /// Records a change to an input of `durability`.
    pub fn mark_changed(&self, durability: Durability, revision: Revision) {
        for class in &self.last_changed[..=durability as usize] {
            class.store(revision.0, Ordering::Release);
        }
    }

    pub fn worker(&self) -> Worker {
        Worker {
            id: self.workers.fetch_add(1, Ordering::Relaxed),
            stack: RefCell::default(),
            pending: RefCell::default(),
        }
    }

    /// The table of type `T` and its number, made on first use.
    pub fn table<T: Table + Default>(&self) -> (u32, &T) {
        let id = TypeId::of::<T>();
        let start = BuildHasherDefault::<FxHasher>::default().hash_one(id) as usize;
        for probe in 0..TABLES {
            let at = start.wrapping_add(probe) % TABLES;
            let (found, table) =
                self.tables[at].get_or_init(|| (id, Box::new(T::default()) as Box<dyn Table>));
            if *found == id {
                let table: &dyn Any = &**table;
                let table = table.downcast_ref().expect("the type ids are equal");
                return (at as u32, table);
            }
        }
        mote_base::ice!("a database holds at most {TABLES} tables")
    }

    pub fn table_at(&self, index: u32) -> &dyn Table {
        match self.tables[index as usize].get() {
            Some((_, table)) => &**table,
            None => mote_base::ice!("no table {index}"),
        }
    }

    pub fn all_tables(&self) -> impl Iterator<Item = (u32, &dyn Table)> {
        (0..).zip(&self.tables).filter_map(|(index, cell)| {
            let (_, table) = cell.get()?;
            Some((index, &**table))
        })
    }

    pub fn describe(&self, dep: Dep) -> String {
        let table = self.table_at(dep.table);
        format!("{}({})", table.name(), table.describe(dep.slot))
    }

    pub fn records_events(&self) -> bool {
        self.options.record_events || self.options.log
    }

    pub fn record(&self, query: &'static str, key: String, kind: EventKind) {
        let event = Event {
            revision: self.revision(),
            query,
            key,
            kind,
        };
        if self.options.log {
            eprintln!("db: {event:?}");
        }
        if self.options.record_events {
            self.events.lock().push(event);
        }
    }
}
