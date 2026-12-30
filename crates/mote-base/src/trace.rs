//! Timing spans, recorded per thread while tracing is on.

use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::{LazyLock, Mutex};
use std::time::Instant;

static ENABLED: AtomicBool = AtomicBool::new(false);
static NEXT_THREAD: AtomicU64 = AtomicU64::new(0);
static FINISHED: Mutex<Vec<Event>> = Mutex::new(Vec::new());
static EPOCH: LazyLock<Instant> = LazyLock::new(Instant::now);

#[derive(Clone, Debug)]
pub struct Event {
    pub phase: &'static str,
    pub name: String,
    pub thread: u64,
    pub start_ns: u64,
    pub duration_ns: u64,
}

struct Buffer {
    thread: u64,
    events: Vec<Event>,
}

impl Buffer {
    fn flush(&mut self) {
        let mut finished = FINISHED.lock().unwrap_or_else(|e| e.into_inner());
        finished.append(&mut self.events);
    }
}

impl Drop for Buffer {
    fn drop(&mut self) {
        self.flush();
    }
}

thread_local! {
    static BUFFER: RefCell<Buffer> = RefCell::new(Buffer {
        thread: NEXT_THREAD.fetch_add(1, Relaxed),
        events: Vec::new(),
    });
}

pub fn enable(on: bool) {
    ENABLED.store(on, Relaxed);
}

/// Records the time until it is dropped.
pub struct Guard {
    phase: &'static str,
    name: String,
    start: Instant,
}

/// Starts a span, or returns `None` while tracing is off.
pub fn span(phase: &'static str, name: &str) -> Option<Guard> {
    if !ENABLED.load(Relaxed) {
        return None;
    }
    LazyLock::force(&EPOCH);
    Some(Guard {
        phase,
        name: name.to_string(),
        start: Instant::now(),
    })
}

impl Drop for Guard {
    fn drop(&mut self) {
        let duration_ns = self.start.elapsed().as_nanos() as u64;
        BUFFER.with_borrow_mut(|buffer| {
            buffer.events.push(Event {
                phase: self.phase,
                name: std::mem::take(&mut self.name),
                thread: buffer.thread,
                start_ns: self.start.duration_since(*EPOCH).as_nanos() as u64,
                duration_ns,
            });
        });
    }
}

/// Takes the events of this thread and of every thread that has ended.
pub fn drain() -> Vec<Event> {
    BUFFER.with_borrow_mut(Buffer::flush);
    std::mem::take(&mut FINISHED.lock().unwrap_or_else(|e| e.into_inner()))
}

/// The time and number of the spans of one name, without the spans inside them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfTime {
    pub phase: &'static str,
    pub name: String,
    pub nanos: u64,
    pub count: u64,
}

/// The self time of each name, the longest first.
pub fn self_times(mut events: Vec<Event>) -> Vec<SelfTime> {
    // An enclosing span starts first, or lasts longer from the same start.
    events.sort_by_key(|e| (e.thread, e.start_ns, std::cmp::Reverse(e.duration_ns)));
    let mut own: Vec<u64> = events.iter().map(|e| e.duration_ns).collect();
    let mut open: Vec<usize> = Vec::new();
    for (at, event) in events.iter().enumerate() {
        while let Some(&parent) = open.last() {
            let outer = &events[parent];
            if outer.thread == event.thread && event.start_ns < outer.start_ns + outer.duration_ns {
                own[parent] = own[parent].saturating_sub(event.duration_ns);
                break;
            }
            open.pop();
        }
        open.push(at);
    }
    let mut totals = std::collections::BTreeMap::new();
    for (event, nanos) in events.into_iter().zip(own) {
        let total = totals.entry((event.phase, event.name)).or_insert((0, 0));
        total.0 += nanos;
        total.1 += 1;
    }
    let mut found: Vec<SelfTime> = totals
        .into_iter()
        .map(|((phase, name), (nanos, count))| SelfTime {
            phase,
            name,
            nanos,
            count,
        })
        .collect();
    found.sort_by_key(|time| std::cmp::Reverse(time.nanos));
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn self_time_leaves_out_the_spans_inside() {
        let event = |name: &str, thread, start_ns, duration_ns| Event {
            phase: "test",
            name: name.to_string(),
            thread,
            start_ns,
            duration_ns,
        };
        let times = self_times(vec![
            event("inner", 0, 2, 3),
            event("outer", 0, 0, 10),
            event("inner", 0, 6, 1),
            event("outer", 1, 1, 4),
        ]);
        let found: Vec<_> = times
            .iter()
            .map(|t| (t.name.as_str(), t.nanos, t.count))
            .collect();
        assert_eq!(found, [("outer", 10, 2), ("inner", 4, 2)]);
    }

    #[test]
    fn records_only_while_enabled() {
        assert!(span("test", "off").is_none());
        enable(true);
        drop(span("test", "on"));
        enable(false);
        let names: Vec<_> = drain().into_iter().map(|event| event.name).collect();
        assert_eq!(names, ["on"]);
    }
}
