//! Dropped values, swept memos and the accounting of what is held.

use mote_db::syntax::{item_tree, parse_file};
use mote_db::testing::TestDb;
use mote_db::{Cause, DbOptions, Durability, EventKind, Limits, input, query};

input! {
    pub struct Number as fn number(u32) -> u32
}

query! {
    pub struct Square as fn square(cx, key: u32) -> u32 {
        number(cx, key).map_or(0, |n| n * n)
    }
}

fn limited(limits: Limits) -> TestDb {
    TestDb::with_options(DbOptions {
        limits,
        record_events: true,
        // Verifying would read, and so refill, a dropped tree.
        ..DbOptions::default()
    })
}

#[test]
fn a_dropped_tree_is_parsed_again_and_still_equal() {
    let mut db = limited(Limits {
        lru_files: Some(1),
        ..Limits::default()
    });
    let a = db.set_file("a.mt", "fn a() {}");
    let b = db.set_file("b.mt", "fn b() {}");
    db.run(|cx| (item_tree(cx, a), item_tree(cx, b)));
    // The write keeps the tree read last.
    db.db.write(|w| w.set::<Number>(0, 1, Durability::Low));
    db.run(|cx| (item_tree(cx, a), item_tree(cx, b)));
    db.assert_not_ran(&["parse_file", "item_tree"]);
    db.run(|cx| parse_file(cx, a).map(|p| p.green().len()));
    db.assert_ran(&["parse_file"]);
    db.assert_not_ran(&["item_tree"]);
    let last = db.db.events().pop().unwrap();
    let kind = EventKind::Computed {
        cause: Cause::Evicted,
        changed: false,
    };
    assert_eq!(last.kind, kind);
}

#[test]
fn sweeping_drops_what_no_recent_read_reaches() {
    let mut db = limited(Limits::default());
    db.db.write(|w| {
        w.set::<Number>(1, 1, Durability::Low);
        w.set::<Number>(2, 2, Durability::Low);
    });
    db.run(|cx| (square(cx, 1), square(cx, 2)));
    let held = |db: &TestDb| {
        let report = db.db.memory_report();
        let square = report.iter().find(|m| m.name == "square").unwrap();
        (square.entries, square.bytes)
    };
    let (entries, bytes) = held(&db);
    assert_eq!(entries, 2);
    assert!(bytes <= entries * (64 + 8), "{bytes}");
    for n in 0..4 {
        db.db.write(|w| w.set::<Number>(9, n, Durability::Low));
        db.run(|cx| square(cx, 1));
    }
    db.db.sweep();
    assert_eq!(held(&db).0, 1);
    assert_eq!(db.run(|cx| square(cx, 2)), 4);
}

#[test]
fn interned_values_are_counted_against_the_limit() {
    let db = limited(Limits {
        interner_bytes: 1000,
        ..Limits::default()
    });
    db.run(|cx| cx.intern([0u64; 4]));
    assert!(!db.db.interner_over_limit());
    db.run(|cx| {
        for n in 0..20u64 {
            cx.intern([n; 4]);
        }
    });
    assert!(db.db.interner_over_limit());
}
