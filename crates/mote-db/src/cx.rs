//! The handle a reader and a query body read through.

use std::any::Any;
use std::hash::Hash;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use mote_base::FxHashSet;
use mote_base::{CancelToken, Cancelled, DiagSink, Id, Limits, LintLevels, Report};

use crate::db::Schedule;
use crate::derived::{DerivedTable, Fetched};
use crate::input::InputTable;
use crate::interned::InternTable;
use crate::query::{Durability, Input, Query, Revision};
use crate::runtime::{Backoff, Dep, Frame, Reads, Shared, Worker};

/// A query to collect diagnostics from.
pub struct Root(Box<dyn Fn(&Cx<'_>) -> Dep + Send + Sync>);

impl Root {
    pub fn new<Q: Query>(key: Q::Key) -> Root {
        Root(Box::new(move |cx| {
            let (table, derived) = cx.db.table::<DerivedTable<Q>>();
            Dep {
                table,
                slot: derived.id(key),
            }
        }))
    }
}

/// Read access to the database at one revision, for one thread.
pub struct Cx<'db> {
    pub(crate) db: &'db Shared,
    token: CancelToken,
    pub(crate) revision: Revision,
    pub(crate) worker: Worker,
}

impl<'db> Cx<'db> {
    pub(crate) fn new(db: &'db Shared, token: CancelToken) -> Cx<'db> {
        Cx {
            db,
            token,
            revision: db.revision(),
            worker: db.worker(),
        }
    }

    pub fn revision(&self) -> Revision {
        self.revision
    }

    pub fn limits(&self) -> &Limits {
        &self.db.options.limits
    }

    /// The token of this revision, for phases that poll it themselves.
    pub fn cancel_token(&self) -> &CancelToken {
        &self.token
    }

    /// Unwinds if a write is waiting. Loops that may run long call it.
    #[inline]
    pub fn check_cancelled(&self) {
        if self.token.is_cancelled() {
            self.cancel();
        }
    }

    pub(crate) fn cancel(&self) -> ! {
        resume_unwind(Box::new(Cancelled))
    }

    /// The result of `Q` for `key`, computed if it is not up to date.
    pub fn get<Q: Query>(&self, key: Q::Key) -> Q::Value {
        self.check_cancelled();
        let (table, derived) = self.db.table::<DerivedTable<Q>>();
        if let Some((slot, value, durability)) = derived.hit(key, self.revision) {
            self.record(Dep { table, slot }, durability);
            return value;
        }
        let dep = Dep {
            table,
            slot: derived.id(key),
        };
        // Deep chains of queries nest one Rust call each.
        let fetched = self.as_root(|| mote_base::stack_guard(|| derived.fetch(self, dep, true)));
        match fetched {
            Fetched::Ready(value, stamp) => {
                self.record(dep, stamp.durability);
                value.expect("a value was asked for")
            }
            Fetched::Provisional(value) => {
                self.record(dep, Durability::High);
                value
            }
        }
    }

    /// The value of an input, or `None` while it is not set.
    pub fn input<I: Input>(&self, key: I::Key) -> Option<I::Value> {
        self.check_cancelled();
        let (table, inputs) = self.db.table::<InputTable<I>>();
        let (slot, value, durability) = inputs.read(key);
        self.record(Dep { table, slot }, durability);
        value
    }

    /// The keys of `I` that have a value, in no particular order.
    pub(crate) fn input_keys<I: Input>(&self) -> Vec<I::Key> {
        self.db.table::<InputTable<I>>().1.set_keys()
    }

    /// The id of `value`, the same for equal values.
    pub fn intern<T>(&self, value: T) -> Id<T>
    where
        T: Clone + Eq + Hash + Send + Sync + 'static,
    {
        self.db.table::<InternTable<T>>().1.intern(value)
    }

    pub fn lookup<T>(&self, id: Id<T>) -> T
    where
        T: Clone + Eq + Hash + Send + Sync + 'static,
    {
        self.db.table::<InternTable<T>>().1.lookup(id)
    }

    /// Reports into the diagnostics of the running query.
    pub fn diags(&self, report: impl FnOnce(&mut DiagSink)) {
        let mut stack = self.worker.stack.borrow_mut();
        let Some(frame) = stack.last_mut() else {
            mote_base::ice!("a diagnostic was reported outside a query");
        };
        let mut sink = std::mem::take(&mut frame.diags);
        drop(stack);
        report(&mut sink);
        if let Some(frame) = self.worker.stack.borrow_mut().last_mut() {
            frame.diags = sink;
        }
    }

    fn record(&self, dep: Dep, durability: Durability) {
        if let Some(frame) = self.worker.stack.borrow_mut().last_mut() {
            frame.reads.add(dep, durability);
        }
    }

    pub(crate) fn push(&self, dep: Dep, reads: Reads) -> usize {
        let mut stack = self.worker.stack.borrow_mut();
        let depth = stack.len();
        stack.push(Frame {
            dep,
            verifying: false,
            low: depth,
            cyclic: false,
            reads,
            diags: DiagSink::collecting(),
        });
        depth
    }

    pub(crate) fn pop(&self) -> Frame {
        let frame = self.worker.stack.borrow_mut().pop();
        frame.expect("every pop follows a push")
    }

    fn at_root(&self) -> bool {
        self.worker.stack.borrow().is_empty()
    }

    /// Retries `read` if it had to give way to another thread. Only a read
    /// with no query below it catches that, having released every claim.
    fn as_root<R>(&self, read: impl Fn() -> R) -> R {
        if !self.at_root() {
            return read();
        }
        let mut blocked: Option<Dep> = None;
        loop {
            let attempt = || {
                if let Some(dep) = blocked {
                    self.db.table_at(dep.table).wait_unclaimed(self, dep);
                }
                read()
            };
            match catch_unwind(AssertUnwindSafe(attempt)) {
                Ok(result) => return result,
                Err(payload) => {
                    let Some(&Backoff(dep)) = payload.downcast_ref::<Backoff>() else {
                        resume_unwind(payload);
                    };
                    blocked = Some(dep);
                    std::thread::yield_now();
                }
            }
        }
    }

    /// Blocks until `owner` releases `dep`, unless `owner` waits for this
    /// thread.
    pub(crate) fn wait(&self, dep: Dep, owner: u64, block: impl FnOnce()) {
        {
            let mut waits = self.db.waits.lock();
            let mut at = owner;
            while at != self.worker.id {
                match waits.get(&at) {
                    Some(&next) => at = next,
                    None => break,
                }
            }
            if at == self.worker.id {
                drop(waits);
                resume_unwind(Box::new(Backoff(dep)));
            }
            waits.insert(self.worker.id, owner);
        }
        block();
        self.db.waits.lock().remove(&self.worker.id);
        self.check_cancelled();
    }

    /// `f` of every key, in key order, on the database's threads.
    ///
    /// Only a reader calls this: a query body that did would wait for threads
    /// that may wait for it.
    pub fn par_map<K, T>(&self, keys: &[K], f: impl Fn(&Cx<'_>, K) -> T + Sync) -> Vec<T>
    where
        K: Copy + Sync,
        T: Send,
    {
        if !self.at_root() {
            mote_base::ice!("par_map was called from a query");
        }
        let mut order: Vec<usize> = (0..keys.len()).collect();
        let threads = match self.db.options.schedule {
            Schedule::Sequential => 1,
            Schedule::Parallel => self.db.options.threads,
            Schedule::Random(seed) => {
                shuffle(&mut order, seed);
                self.db.options.threads
            }
        };
        let threads = threads.min(keys.len());
        if threads <= 1 {
            return keys.iter().map(|&key| f(self, key)).collect();
        }
        let next = AtomicUsize::new(0);
        let (db, token, revision) = (self.db, &self.token, self.revision);
        let work = || {
            let cx = Cx {
                db,
                token: token.clone(),
                revision,
                worker: db.worker(),
            };
            let mut done = Vec::new();
            while let Some(&index) = order.get(next.fetch_add(1, Relaxed)) {
                done.push((index, f(&cx, keys[index])));
            }
            done
        };
        let mut done: Vec<(usize, T)> = Vec::with_capacity(keys.len());
        let mut failed: Option<Box<dyn Any + Send>> = None;
        std::thread::scope(|scope| {
            let spawn = |_| {
                let thread = std::thread::Builder::new().stack_size(mote_base::COMPILER_STACK);
                thread
                    .spawn_scoped(scope, work)
                    .unwrap_or_else(|error| mote_base::ice!("a worker did not start: {error}"))
            };
            let handles: Vec<_> = (0..threads).map(spawn).collect();
            for handle in handles {
                match handle.join() {
                    Ok(results) => done.extend(results),
                    Err(payload) => failed = Some(payload),
                }
            }
        });
        if let Some(payload) = failed {
            resume_unwind(payload);
        }
        done.sort_by_key(|&(index, _)| index);
        done.into_iter().map(|(_, result)| result).collect()
    }

    /// The diagnostics of `roots` and of everything they read, each query
    /// once, sorted and cut to the error limit.
    pub fn all_diagnostics(
        &self,
        roots: &[Root],
        levels: LintLevels,
        deny_warnings: bool,
    ) -> Report {
        if !self.at_root() {
            mote_base::ice!("diagnostics were collected from a query");
        }
        let mut sink = DiagSink::new();
        sink.levels = levels;
        let mut seen = FxHashSet::default();
        // Each query is reported after what it read.
        let mut pending: Vec<(Dep, bool)> =
            roots.iter().rev().map(|r| ((r.0)(self), false)).collect();
        while let Some((dep, expanded)) = pending.pop() {
            let table = self.db.table_at(dep.table);
            if expanded {
                for diag in table.diagnostics(dep.slot) {
                    sink.replay(&diag);
                }
            } else if seen.insert(dep) {
                self.check_cancelled();
                self.as_root(|| table.refresh(self, dep));
                pending.push((dep, true));
                let reads = table.dependencies(dep.slot);
                pending.extend(reads.into_iter().rev().map(|d| (d, false)));
            }
        }
        sink.finish(&self.sources(), self.limits().max_errors, deny_warnings)
    }

    /// The queries whose memos read `Q` for `key`, as `name(key)`, sorted.
    pub fn dependents<Q: Query>(&self, key: Q::Key) -> Vec<String> {
        let (table, derived) = self.db.table::<DerivedTable<Q>>();
        let target = Dep {
            table,
            slot: derived.id(key),
        };
        let mut found = Vec::new();
        for (table, reader) in self.db.all_tables() {
            for (slot, _) in reader.memos() {
                if reader.dependencies(slot).contains(&target) {
                    found.push(self.db.describe(Dep { table, slot }));
                }
            }
        }
        found.sort();
        found
    }
}

/// Puts `order` in a fixed pseudo-random order for `seed`.
fn shuffle(order: &mut [usize], seed: u64) {
    let mut state = seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1;
    for i in (1..order.len()).rev() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        order.swap(i, (state % (i as u64 + 1)) as usize);
    }
}
