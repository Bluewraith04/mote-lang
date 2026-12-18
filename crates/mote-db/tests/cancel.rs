//! Cancellation leaves no partial memo and no claimed slot.

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::SeqCst};

use common::{Def, Node, Random, model, value};
use mote_base::{Cancelled, NormPath};
use mote_db::{Db, DbOptions, Durability, input, query};

const NODES: u32 = 12;

input! {
    pub struct Flag as fn flag(()) -> u32
}

static COUNTDOWN: AtomicU32 = AtomicU32::new(0);

query! {
    /// Cancels its revision at the query entry that the countdown names.
    pub struct Tripping as fn tripping(cx, node: u32) -> u32 {
        if COUNTDOWN.fetch_sub(1, SeqCst) == 1 {
            cx.cancel_token().cancel();
        }
        let below: u32 = if node == 0 { 0 } else { tripping(cx, node / 2) };
        below + value(cx, node)
    }
}

/// A write that changes nothing still gives readers a fresh token.
fn renew(db: &mut Db) {
    db.write(|_| {});
}

#[test]
fn cancelling_at_any_entry_leaves_a_consistent_database() {
    for seed in 0..200 {
        let mut random = Random(seed * 2 + 1);
        let mut db = Db::new(DbOptions {
            verify_one_in: 1,
            ..DbOptions::default()
        });
        let defs: Vec<Option<Def>> = (0..NODES)
            .map(|node| Some(random.def(node, NODES, seed % 2 == 0)))
            .collect();
        db.write(|w| {
            let file = w.file_id(NormPath::new("nodes"));
            w.set_file_text(file, "x".repeat(20).into(), Durability::High);
            for (node, def) in (0..).zip(&defs) {
                let def = Arc::new(def.clone().unwrap());
                w.set::<Node>(node, def, Durability::Low);
            }
        });
        let top = NODES - 1;
        COUNTDOWN.store(1 + random.below(4), SeqCst);
        assert_eq!(db.run(|cx| tripping(cx, top)), Err(Cancelled), "{seed}");
        renew(&mut db);
        COUNTDOWN.store(0, SeqCst);
        let expected = model(&defs);
        let mut sum = 0;
        let mut node = top;
        loop {
            sum += expected[node as usize];
            if node == 0 {
                break;
            }
            node /= 2;
        }
        assert_eq!(db.run(|cx| tripping(cx, top)), Ok(sum), "{seed}: {defs:?}");
    }
}

static STARTED: AtomicBool = AtomicBool::new(false);

query! {
    /// Runs until cancelled while the flag is zero.
    pub struct Slow as fn slow(cx, _key: ()) -> u32 {
        let flag = flag(cx, ()).unwrap_or(0);
        STARTED.store(true, SeqCst);
        if flag == 0 {
            loop {
                cx.check_cancelled();
                std::thread::yield_now();
            }
        }
        flag
    }
}

#[test]
fn a_write_cancels_running_readers_and_their_waiters() {
    let mut db = Db::new(DbOptions::default());
    let readers: Vec<_> = (0..4)
        .map(|_| {
            let snapshot = db.snapshot();
            std::thread::spawn(move || snapshot.run(|cx| slow(cx, ())))
        })
        .collect();
    while !STARTED.load(SeqCst) {
        std::thread::yield_now();
    }
    let stale = db.snapshot();
    db.write(|w| w.set::<Flag>((), 5, Durability::Low));
    for reader in readers {
        assert_eq!(reader.join().unwrap(), Err(Cancelled));
    }
    assert_eq!(stale.run(|cx| slow(cx, ())), Err(Cancelled));
    assert_eq!(db.run(|cx| slow(cx, ())), Ok(5));
}
