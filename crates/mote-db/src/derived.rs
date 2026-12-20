//! Memos: reading, checking against dependencies, computing and cycles.

use std::mem::{size_of, size_of_val};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use mote_base::{Code, DiagSink, Diagnostic, Fingerprint, ice_context};
use parking_lot::{Condvar, Mutex};

use crate::cx::Cx;
use crate::db::{MemoryUse, QueryStats};
use crate::events::{Cause, EventKind};
use crate::query::{Durability, Participant, Query, Revision};
use crate::runtime::{Dep, Frame, Pending, Reads, Restart, SCRATCH, Shared, Stamp, Table};
use crate::slots::{Slot, Slots};

struct Memo<V> {
    /// `None` once dropped to bound memory.
    value: Option<V>,
    verified_at: Revision,
    changed_at: Revision,
    diag_changed_at: Revision,
    durability: Durability,
    used: u64,
    deps: Arc<[Dep]>,
    extra: Option<Box<Extra>>,
}

/// What few memos have.
#[derive(Default)]
struct Extra {
    /// The memo holds a recovery value.
    in_cycle: bool,
    /// The other members of the memo's cycle.
    peers: Vec<Dep>,
    diags: Vec<Diagnostic>,
    /// Identity of a dropped value.
    dropped: Option<Fingerprint>,
}

impl<V> Memo<V> {
    fn stamp(&self) -> Stamp {
        Stamp {
            changed_at: self.changed_at,
            durability: self.durability,
        }
    }

    fn diags(&self) -> &[Diagnostic] {
        self.extra.as_ref().map_or(&[], |e| &e.diags)
    }

    fn peers(&self) -> &[Dep] {
        self.extra.as_ref().map_or(&[], |e| &e.peers)
    }
}

struct State<V> {
    /// The worker computing or checking the slot.
    owner: Option<u64>,
    memo: Option<Memo<V>>,
}

pub(crate) struct Cell<V> {
    state: Mutex<State<V>>,
    released: Condvar,
}

impl<V> Default for Cell<V> {
    fn default() -> Self {
        Cell {
            state: Mutex::new(State {
                owner: None,
                memo: None,
            }),
            released: Condvar::new(),
        }
    }
}

type Entry<Q> = Slot<<Q as Query>::Key, Cell<<Q as Query>::Value>>;

pub(crate) enum Fetched<V> {
    Ready(Option<V>, Stamp),
    /// The read closed a cycle whose first member is still running.
    Provisional(V),
}

/// What is known of an old memo before it is checked.
struct Seen {
    verified_at: Revision,
    durability: Durability,
    deps: Arc<[Dep]>,
    in_cycle: bool,
}

/// A claimed slot with its frame; dropped while unwinding it undoes both.
struct Running<'a, 'db> {
    cx: &'a Cx<'db>,
    dep: Dep,
    /// Position of the frame.
    depth: usize,
    /// Cycle members finished before this frame began.
    pending: usize,
    done: bool,
}

impl<'a, 'db> Running<'a, 'db> {
    fn start(cx: &'a Cx<'db>, dep: Dep) -> Running<'a, 'db> {
        let depth = cx.push(dep, Reads::default());
        Running {
            cx,
            dep,
            depth,
            pending: cx.worker.pending.borrow().len(),
            done: false,
        }
    }
}

impl Drop for Running<'_, '_> {
    fn drop(&mut self) {
        if self.done {
            return;
        }
        let db = self.cx.db;
        let worker = &self.cx.worker;
        worker.stack.borrow_mut().truncate(self.depth);
        for member in worker.pending.borrow_mut().drain(self.pending..) {
            db.table_at(member.dep.table)
                .release(member.dep.slot, worker.id);
        }
        db.table_at(self.dep.table)
            .release(self.dep.slot, worker.id);
    }
}

pub(crate) struct DerivedTable<Q: Query> {
    slots: Slots<Q::Key, Cell<Q::Value>>,
    clock: AtomicU64,
    computed: AtomicU64,
    cut: AtomicU64,
}

impl<Q: Query> Default for DerivedTable<Q> {
    fn default() -> Self {
        const { assert!(size_of::<Q::Key>() <= 32, "a query key is at most 32 bytes") };
        DerivedTable {
            slots: Slots::default(),
            clock: AtomicU64::new(0),
            computed: AtomicU64::new(0),
            cut: AtomicU64::new(0),
        }
    }
}

impl<Q: Query> DerivedTable<Q> {
    fn tick(&self) -> u64 {
        match Q::CAPACITY {
            Some(_) => self.clock.fetch_add(1, Relaxed) + 1,
            None => 0,
        }
    }

    pub fn id(&self, key: Q::Key) -> u32 {
        self.slots.id(&key)
    }

    /// The value of a memo already known to be up to date.
    #[inline]
    pub fn hit(&self, key: Q::Key, revision: Revision) -> Option<(u32, Q::Value, Durability)> {
        let found = self.slots.with(&key, |slot, cell| {
            let mut state = cell.state.lock();
            let memo = state.memo.as_mut()?;
            if memo.verified_at != revision {
                return None;
            }
            let value = memo.value.clone()?;
            memo.used = self.tick();
            Some((slot, value, memo.durability))
        });
        found.flatten()
    }

    /// Brings a slot up to date, with its value if `need_value`.
    pub fn fetch(&self, cx: &Cx<'_>, dep: Dep, need_value: bool) -> Fetched<Q::Value> {
        let entry = self.slots.get(dep.slot);
        loop {
            let mut state = entry.data.state.lock();
            if let Some(memo) = &mut state.memo
                && memo.verified_at == cx.revision
                && (!need_value || memo.value.is_some())
            {
                memo.used = self.tick();
                let value = need_value.then(|| memo.value.clone()).flatten();
                return Fetched::Ready(value, memo.stamp());
            }
            match state.owner {
                None => {
                    state.owner = Some(cx.worker.id);
                    break;
                }
                Some(owner) => {
                    drop(state);
                    if owner == cx.worker.id {
                        return Fetched::Provisional(self.close_cycle(cx, dep));
                    }
                    cx.wait(dep, owner, || wait_while_owned(&entry.data, owner));
                }
            }
        }
        self.update(cx, dep, &entry, need_value)
    }

    /// Checks or computes the claimed slot.
    fn update(
        &self,
        cx: &Cx<'_>,
        dep: Dep,
        entry: &Entry<Q>,
        need_value: bool,
    ) -> Fetched<Q::Value> {
        let seen = entry.data.state.lock().memo.as_ref().map(|memo| Seen {
            verified_at: memo.verified_at,
            durability: memo.durability,
            deps: memo.deps.clone(),
            in_cycle: memo.extra.as_ref().is_some_and(|e| e.in_cycle),
        });
        let mut running = Running::start(cx, dep);
        let mut cause = Cause::New;
        if let Some(seen) = seen {
            match self.check(cx, &running, &seen) {
                Ok(durability) => {
                    let ready = {
                        let mut state = entry.data.state.lock();
                        let memo = state.memo.as_mut().expect("the claim keeps the memo");
                        let checked = memo.verified_at < cx.revision;
                        memo.verified_at = cx.revision;
                        memo.durability = durability;
                        memo.used = self.tick();
                        let ready = !need_value || memo.value.is_some();
                        ready.then(|| (memo.value.clone(), memo.stamp(), checked))
                    };
                    if let Some((value, stamp, checked)) = ready {
                        if checked {
                            self.verified(cx, &running, entry, &seen);
                        }
                        self.finish(cx, &mut running);
                        let value = need_value.then_some(value).flatten();
                        return Fetched::Ready(value, stamp);
                    }
                    cause = Cause::Evicted;
                }
                Err(changed) => cause = changed,
            }
        }
        self.compute(cx, running, entry, cause)
    }

    /// The durability of the memo if it is up to date, or why it is not.
    fn check(
        &self,
        cx: &Cx<'_>,
        running: &Running<'_, '_>,
        seen: &Seen,
    ) -> Result<Durability, Cause> {
        // No input as durable as the memo's has changed since it was checked.
        if seen.verified_at >= cx.db.last_changed(seen.durability) {
            return Ok(seen.durability);
        }
        cx.worker.stack.borrow_mut()[running.depth].verifying = true;
        let checked = catch_unwind(AssertUnwindSafe(|| {
            let mut durability = Durability::High;
            for &dep in seen.deps.iter() {
                let stamp = cx.db.table_at(dep.table).refresh(cx, dep);
                if stamp.changed_at > seen.verified_at {
                    let table = cx.db.table_at(dep.table);
                    return Err(Cause::Changed {
                        query: table.name(),
                        key: table.describe(dep.slot),
                    });
                }
                durability = durability.min(stamp.durability);
            }
            Ok(durability)
        }));
        checked.unwrap_or_else(|payload| match payload.downcast_ref::<Restart>() {
            Some(&Restart(depth)) if depth == running.depth => {
                // Members finished under this check belong to no cycle yet.
                let mut pending = cx.worker.pending.borrow_mut();
                for member in pending.drain(running.pending..) {
                    let table = cx.db.table_at(member.dep.table);
                    table.release(member.dep.slot, cx.worker.id);
                }
                Err(Cause::Cycle)
            }
            _ => resume_unwind(payload),
        })
    }

    /// Records a green memo and, in verify mode, computes a sample again.
    fn verified(&self, cx: &Cx<'_>, running: &Running<'_, '_>, entry: &Entry<Q>, seen: &Seen) {
        let db = cx.db;
        if db.records_events() {
            db.record(Q::NAME, format!("{:?}", entry.key), EventKind::Verified);
        }
        let rate = db.options.verify_one_in;
        let sampled = rate != 0
            && running
                .dep
                .slot
                .wrapping_add(cx.revision.0)
                .is_multiple_of(rate)
            && !seen.in_cycle;
        if !sampled {
            return;
        }
        let old = entry
            .data
            .state
            .lock()
            .memo
            .as_ref()
            .and_then(|m| m.value.clone());
        let Some(old) = old else {
            return;
        };
        cx.worker.stack.borrow_mut()[running.depth].verifying = false;
        if Q::compute(cx, entry.key) != old {
            let new: Vec<Dep> = cx.worker.stack.borrow()[running.depth].reads.deps.clone();
            let names = |deps: &[Dep]| {
                let names: Vec<String> = deps.iter().map(|&d| db.describe(d)).collect();
                names.join(", ")
            };
            mote_base::ice::raise_code(
                Code::E9022,
                format!(
                    "{}({:?}) gave another value from the same inputs; it read [{}], then [{}]",
                    Q::NAME,
                    entry.key,
                    names(&seen.deps),
                    names(&new),
                ),
            );
        }
    }

    /// Pops the frame and releases the claim.
    fn finish(&self, cx: &Cx<'_>, running: &mut Running<'_, '_>) {
        cx.worker.stack.borrow_mut().truncate(running.depth);
        self.release(running.dep.slot, cx.worker.id);
        running.done = true;
    }

    fn compute(
        &self,
        cx: &Cx<'_>,
        mut running: Running<'_, '_>,
        entry: &Entry<Q>,
        cause: Cause,
    ) -> Fetched<Q::Value> {
        cx.check_cancelled();
        let key = entry.key;
        {
            let mut stack = cx.worker.stack.borrow_mut();
            let frame = &mut stack[running.depth];
            frame.verifying = false;
            frame.reads = Reads::default();
            frame.diags = DiagSink::collecting();
        }
        self.computed.fetch_add(1, Relaxed);
        let context = ice_context("db", Q::NAME, format!("{key:?}"));
        let timer = mote_base::trace::span("db", Q::NAME);
        let result = catch_unwind(AssertUnwindSafe(|| Q::compute(cx, key)));
        // Dropped here, not by the unwind, so that the context is popped.
        drop(context);
        drop(timer);
        let value = result.unwrap_or_else(|payload| resume_unwind(payload));

        let frame = cx.pop();
        if frame.low < running.depth {
            // The function ran inside a cycle that began lower on the stack.
            let mut pending = cx.worker.pending.borrow_mut();
            for member in &mut pending[running.pending..] {
                member.low = frame.low;
            }
            pending.push(Pending {
                dep: running.dep,
                low: frame.low,
                reads: frame.reads,
            });
            drop(pending);
            let mut stack = cx.worker.stack.borrow_mut();
            let parent = stack.last_mut().expect("the cycle began below");
            parent.low = parent.low.min(frame.low);
            parent.cyclic = true;
            drop(stack);
            running.done = true;
            return Fetched::Provisional(self.provisional(cx, key));
        }
        if frame.cyclic {
            finalize(cx, &running, frame.reads);
            running.done = true;
            let state = entry.data.state.lock();
            let memo = state.memo.as_ref().expect("recovery stores a memo");
            return Fetched::Ready(memo.value.clone(), memo.stamp());
        }
        let diags = frame.diags.into_diagnostics();
        let (value, stamp) = self.publish(cx, entry, value, &frame.reads, diags, &[], cause);
        self.release(running.dep.slot, cx.worker.id);
        running.done = true;
        Fetched::Ready(Some(value), stamp)
    }

    /// Stores a computed value, keeping the old stamp if the value is equal.
    #[allow(clippy::too_many_arguments)]
    fn publish(
        &self,
        cx: &Cx<'_>,
        entry: &Entry<Q>,
        value: Q::Value,
        reads: &Reads,
        diags: Vec<Diagnostic>,
        peers: &[Dep],
        cause: Cause,
    ) -> (Q::Value, Stamp) {
        let mut state = entry.data.state.lock();
        let old = state.memo.take();
        let same = old.as_ref().is_some_and(|memo| match &memo.value {
            Some(old) => *old == value,
            None => {
                let dropped = memo.extra.as_ref().and_then(|e| e.dropped);
                dropped == Some(Fingerprint::of(&value))
            }
        });
        let revision = cx.revision;
        let changed_at = match &old {
            Some(memo) if same => memo.changed_at,
            _ => revision,
        };
        let diag_changed_at = match &old {
            Some(memo) if memo.diags() == diags => memo.diag_changed_at,
            _ => revision,
        };
        // An equal value keeps the old allocation.
        let value = match old.and_then(|memo| memo.value) {
            Some(old) if same => old,
            _ => value,
        };
        let in_cycle = cause == Cause::Cycle;
        let extra = (!diags.is_empty() || in_cycle).then(|| {
            Box::new(Extra {
                in_cycle,
                peers: peers.to_vec(),
                diags,
                dropped: None,
            })
        });
        let memo = Memo {
            value: Some(value.clone()),
            verified_at: revision,
            changed_at,
            diag_changed_at,
            durability: reads.durability,
            used: self.tick(),
            deps: reads.deps.as_slice().into(),
            extra,
        };
        let stamp = memo.stamp();
        state.memo = Some(memo);
        drop(state);
        if same {
            self.cut.fetch_add(1, Relaxed);
        }
        if cx.db.records_events() {
            let kind = EventKind::Computed {
                cause,
                changed: !same,
            };
            cx.db.record(Q::NAME, format!("{:?}", entry.key), kind);
        }
        (value, stamp)
    }

    fn member(&self, key: Q::Key) -> Participant {
        Participant {
            query: Q::NAME,
            key: Arc::new(key),
            text: format!("{key:?}"),
        }
    }

    /// The value a member of an unfinished cycle reads.
    fn provisional(&self, cx: &Cx<'_>, key: Q::Key) -> Q::Value {
        let recover = Q::RECOVER.expect("checked when the cycle closed");
        let depth = cx.push(SCRATCH, Reads::default());
        let value = recover(cx, key, &[self.member(key)]);
        cx.worker.stack.borrow_mut().truncate(depth);
        value
    }

    /// Handles a read of a slot this thread has already claimed.
    fn close_cycle(&self, cx: &Cx<'_>, dep: Dep) -> Q::Value {
        let db = cx.db;
        let stack = cx.worker.stack.borrow();
        let running = stack.iter().position(|frame| frame.dep == dep);
        let at = running.or_else(|| {
            let pending = cx.worker.pending.borrow();
            pending.iter().find(|p| p.dep == dep).map(|p| p.low)
        });
        let Some(at) = at else {
            mote_base::ice!(
                "a recovery read {}, a member of its cycle",
                db.describe(dep)
            );
        };
        // Old dependencies may not be what the functions read now.
        if let Some(depth) = (at..stack.len()).find(|&i| stack[i].verifying) {
            drop(stack);
            resume_unwind(Box::new(Restart(depth)));
        }
        let path = stack[at..].iter().map(|frame| frame.dep).chain([dep]);
        let path: Vec<Dep> = path.filter(|&d| d != SCRATCH).collect();
        if !path.iter().all(|d| db.table_at(d.table).recovers()) {
            let names: Vec<String> = path.iter().map(|&d| db.describe(d)).collect();
            mote_base::ice::raise_code(Code::E9020, format!("query cycle: {}", names.join(" -> ")));
        }
        drop(stack);
        let mut stack = cx.worker.stack.borrow_mut();
        stack[at].cyclic = true;
        let top = stack.last_mut().expect("a read happens inside a frame");
        top.low = top.low.min(at);
        drop(stack);
        self.provisional(cx, self.slots.get(dep.slot).key)
    }
}

/// Gives every member of the cycle rooted at `running` its recovery value.
fn finalize(cx: &Cx<'_>, running: &Running<'_, '_>, root: Reads) {
    let db = cx.db;
    let mut members: Vec<(String, Dep, Reads)> = cx.worker.pending.borrow()[running.pending..]
        .iter()
        .map(|p| (db.describe(p.dep), p.dep, p.reads.clone()))
        .collect();
    members.push((db.describe(running.dep), running.dep, root));
    // The order does not depend on which member was read first.
    members.sort_by(|a, b| a.0.cmp(&b.0));
    let peers: Vec<Dep> = members.iter().map(|m| m.1).collect();
    let cycle: Vec<Participant> = peers
        .iter()
        .map(|d| db.table_at(d.table).participant(d.slot))
        .collect();
    let mut outside = Reads::default();
    for (_, _, reads) in &members {
        outside.durability = outside.durability.min(reads.durability);
        for &dep in reads.deps.iter().filter(|d| !peers.contains(d)) {
            outside.add(dep, outside.durability);
        }
    }
    for &dep in &peers {
        let others: Vec<Dep> = peers.iter().copied().filter(|&d| d != dep).collect();
        let table = db.table_at(dep.table);
        table.recover(cx, dep, &cycle, &outside, &others);
        table.release(dep.slot, cx.worker.id);
    }
    cx.worker.pending.borrow_mut().truncate(running.pending);
}

fn wait_while_owned<V>(cell: &Cell<V>, owner: u64) {
    let mut state = cell.state.lock();
    while state.owner == Some(owner) {
        cell.released.wait(&mut state);
    }
}

impl<Q: Query> Table for DerivedTable<Q> {
    fn name(&self) -> &'static str {
        Q::NAME
    }

    fn describe(&self, slot: u32) -> String {
        format!("{:?}", self.slots.get(slot).key)
    }

    fn refresh(&self, cx: &Cx<'_>, dep: Dep) -> Stamp {
        match mote_base::stack_guard(|| self.fetch(cx, dep, false)) {
            Fetched::Ready(_, stamp) => stamp,
            Fetched::Provisional(_) => {
                mote_base::ice!("a cycle reached a check of {}", cx.db.describe(dep))
            }
        }
    }

    fn recovers(&self) -> bool {
        Q::RECOVER.is_some()
    }

    fn participant(&self, slot: u32) -> Participant {
        self.member(self.slots.get(slot).key)
    }

    fn recover(
        &self,
        cx: &Cx<'_>,
        dep: Dep,
        cycle: &[Participant],
        outside: &Reads,
        peers: &[Dep],
    ) {
        let entry = self.slots.get(dep.slot);
        let recover = Q::RECOVER.expect("checked when the cycle closed");
        let depth = cx.push(SCRATCH, outside.clone());
        let value = recover(cx, entry.key, cycle);
        let frame: Frame = cx.pop();
        debug_assert_eq!(cx.worker.stack.borrow().len(), depth);
        let diags = frame.diags.into_diagnostics();
        self.publish(cx, &entry, value, &frame.reads, diags, peers, Cause::Cycle);
    }

    fn release(&self, slot: u32, worker: u64) {
        let entry = self.slots.get(slot);
        let mut state = entry.data.state.lock();
        if state.owner == Some(worker) {
            state.owner = None;
            entry.data.released.notify_all();
        }
    }

    fn wait_unclaimed(&self, cx: &Cx<'_>, dep: Dep) {
        let entry = self.slots.get(dep.slot);
        let owner = entry.data.state.lock().owner;
        if let Some(owner) = owner {
            cx.wait(dep, owner, || wait_while_owned(&entry.data, owner));
        }
    }

    fn diagnostics(&self, slot: u32) -> Vec<Diagnostic> {
        let entry = self.slots.get(slot);
        let state = entry.data.state.lock();
        state
            .memo
            .as_ref()
            .map_or_else(Vec::new, |m| m.diags().to_vec())
    }

    fn dependencies(&self, slot: u32) -> Vec<Dep> {
        let entry = self.slots.get(slot);
        let state = entry.data.state.lock();
        state.memo.as_ref().map_or_else(Vec::new, |memo| {
            memo.deps.iter().chain(memo.peers()).copied().collect()
        })
    }

    fn memos(&self) -> Vec<(u32, Revision)> {
        let all = self.slots.all().into_iter();
        all.filter_map(|(id, slot)| {
            let state = slot.data.state.lock();
            Some((id, state.memo.as_ref()?.verified_at))
        })
        .collect()
    }

    fn forget(&self, slot: u32) {
        self.slots.get(slot).data.state.lock().memo = None;
    }

    fn evict(&self, db: &Shared) {
        let Some(capacity) = Q::CAPACITY.and_then(|limit| limit(&db.options.limits)) else {
            return;
        };
        let mut kept: Vec<(u64, u32)> = self
            .slots
            .all()
            .into_iter()
            .filter_map(|(id, slot)| {
                let state = slot.data.state.lock();
                let memo = state.memo.as_ref()?;
                memo.value.as_ref().map(|_| (memo.used, id))
            })
            .collect();
        kept.sort_unstable_by(|a, b| b.cmp(a));
        for &(_, id) in kept.iter().skip(capacity) {
            let entry = self.slots.get(id);
            let mut state = entry.data.state.lock();
            if let Some(memo) = &mut state.memo
                && let Some(value) = memo.value.take()
            {
                memo.extra.get_or_insert_default().dropped = Some(Fingerprint::of(&value));
            }
        }
    }

    fn memory(&self) -> MemoryUse {
        let mut entries = 0;
        let mut bytes = 0;
        for (_, slot) in self.slots.all() {
            let state = slot.data.state.lock();
            if let Some(memo) = &state.memo {
                entries += 1;
                bytes += size_of::<Memo<Q::Value>>()
                    + memo.deps.len() * size_of::<Dep>()
                    + size_of_val(memo.peers())
                    + size_of_val(memo.diags());
            }
        }
        MemoryUse {
            name: Q::NAME,
            entries,
            bytes,
        }
    }

    fn stats(&self) -> Option<QueryStats> {
        Some(QueryStats {
            query: Q::NAME,
            computed: self.computed.load(Relaxed),
            cut: self.cut.load(Relaxed),
        })
    }
}
