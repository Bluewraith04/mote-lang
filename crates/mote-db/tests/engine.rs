//! Reading, checking, computing, cutoff, durability and diagnostics.

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

use common::warn;
use mote_base::ice::Ice;
use mote_base::{Code, Level, LintLevels, NormPath};
use mote_db::testing::TestDb;
use mote_db::{Db, DbOptions, Durability, Root, input, query};

input! {
    pub struct Number as fn number(u32) -> u32
}

query! {
    pub struct Parity as fn parity(cx, key: u32) -> u32 {
        number(cx, key).unwrap_or(0) % 2
    }
}

query! {
    pub struct Label as fn label(cx, key: u32) -> u32 {
        parity(cx, key) * 10
    }
}

query! {
    /// Reads `1` only while `0` is even.
    pub struct First as fn first(cx, _key: ()) -> u32 {
        let even = parity(cx, 0) == 0;
        let again = parity(cx, 0);
        again + if even { parity(cx, 1) } else { 0 }
    }
}

fn set(db: &mut TestDb, key: u32, value: u32, durability: Durability) {
    db.db.write(|w| w.set::<Number>(key, value, durability));
}

/// A database that does not compute green memos a second time.
fn plain() -> TestDb {
    TestDb::with_options(DbOptions {
        record_events: true,
        ..DbOptions::default()
    })
}

#[test]
fn an_equal_result_stops_the_recomputation() {
    let mut db = plain();
    set(&mut db, 0, 2, Durability::Low);
    assert_eq!(db.run(|cx| label(cx, 0)), 0);
    db.assert_ran(&["label", "parity"]);

    set(&mut db, 0, 4, Durability::Low);
    assert_eq!(db.run(|cx| label(cx, 0)), 0);
    db.assert_ran(&["parity"]);
    db.assert_not_ran(&["label"]);

    set(&mut db, 0, 5, Durability::Low);
    assert_eq!(db.run(|cx| label(cx, 0)), 10);
    db.assert_ran(&["parity", "label"]);
    assert_eq!(
        db.db.explain("label", "0"),
        [
            "label(0) ran because parity(0) changed",
            "parity(0) ran because number(0) changed",
            "number(0) had no result",
        ][..2]
    );
    let stats = db.db.query_stats();
    let parity = stats.iter().find(|s| s.query == "parity").unwrap();
    assert_eq!((parity.computed, parity.cut), (3, 1));
}

#[test]
fn setting_an_equal_value_keeps_the_revision() {
    let mut db = plain();
    set(&mut db, 0, 1, Durability::Low);
    let before = db.db.revision();
    set(&mut db, 0, 1, Durability::Low);
    assert_eq!(db.db.revision(), before);
    db.db.write(|w| {
        w.set::<Number>(1, 1, Durability::Low);
        w.set::<Number>(2, 1, Durability::Low);
    });
    assert_eq!(db.db.revision().0, before.0 + 1);
}

#[test]
fn an_absent_input_is_a_dependency() {
    let mut db = plain();
    assert_eq!(db.run(|cx| parity(cx, 7)), 0);
    set(&mut db, 7, 3, Durability::High);
    assert_eq!(db.run(|cx| parity(cx, 7)), 1);
    db.db.write(|w| w.remove::<Number>(7));
    assert_eq!(db.run(|cx| parity(cx, 7)), 0);
}

#[test]
fn dependencies_are_recorded_once_in_read_order() {
    let mut db = plain();
    set(&mut db, 0, 2, Durability::Low);
    set(&mut db, 1, 1, Durability::Low);
    assert_eq!(db.run(|cx| first(cx, ())), 1);
    let readers = db.run(|cx| cx.dependents::<Parity>(0));
    assert_eq!(readers, ["first(())"]);

    // The first changed dependency ends the check: `parity(1)` is not read.
    set(&mut db, 0, 3, Durability::Low);
    set(&mut db, 1, 2, Durability::Low);
    assert_eq!(db.run(|cx| first(cx, ())), 1);
    db.assert_ran(&["first", "parity(0)"]);
    db.assert_not_ran(&["parity(1)"]);
    assert_eq!(
        db.run(|cx| cx.dependents::<Parity>(1)),
        Vec::<String>::new()
    );
}

static STABLE: AtomicU32 = AtomicU32::new(0);

query! {
    pub struct Stable as fn stable(cx, _key: ()) -> u32 {
        STABLE.fetch_add(1, Relaxed);
        number(cx, 100).unwrap_or(0)
    }
}

#[test]
fn durable_memos_are_not_checked_after_volatile_edits() {
    let mut db = plain();
    set(&mut db, 100, 8, Durability::High);
    set(&mut db, 0, 1, Durability::Low);
    assert_eq!(db.run(|cx| stable(cx, ())), 8);
    let events = db.db.events().len();
    set(&mut db, 0, 2, Durability::Low);
    assert_eq!(db.run(|cx| stable(cx, ())), 8);
    // One event for the shortcut and none for its dependency.
    assert_eq!(db.db.events().len(), events + 1);
    assert_eq!(STABLE.load(Relaxed), 1);
    set(&mut db, 100, 9, Durability::High);
    assert_eq!(db.run(|cx| stable(cx, ())), 9);
}

#[test]
fn a_lowered_durability_reaches_every_reader() {
    let mut db = plain();
    set(&mut db, 0, 1, Durability::High);
    assert_eq!(db.run(|cx| label(cx, 0)), 10);
    set(&mut db, 0, 1, Durability::Low);
    assert_eq!(db.run(|cx| label(cx, 0)), 10);
    set(&mut db, 0, 2, Durability::Low);
    assert_eq!(db.run(|cx| label(cx, 0)), 0);
}

query! {
    pub struct Chain as fn chain(cx, depth: u32) -> u32 {
        match depth {
            0 => number(cx, 0).unwrap_or(0),
            _ => chain(cx, depth - 1) + 1,
        }
    }
}

#[test]
fn long_chains_do_not_overflow_the_stack() {
    let mut db = plain();
    set(&mut db, 0, 1, Durability::Low);
    assert_eq!(db.run(|cx| chain(cx, 10_000)), 10_001);
    set(&mut db, 0, 2, Durability::Low);
    assert_eq!(db.run(|cx| chain(cx, 10_000)), 10_002);
}

query! {
    /// The value ignores the number; the warning does not.
    pub struct Noisy as fn noisy(cx, key: u32) -> u32 {
        warn(cx, key, number(cx, key).unwrap_or(0));
        0
    }
}

query! {
    pub struct Listener as fn listener(cx, _key: ()) -> u32 {
        warn(cx, 9, 9);
        noisy(cx, 1) + noisy(cx, 2) + noisy(cx, 1)
    }
}

fn report(db: &TestDb, levels: LintLevels, deny: bool) -> (Vec<String>, usize) {
    db.run(|cx| {
        let roots = [Root::new::<Listener>(()), Root::new::<Noisy>(2)];
        let report = cx.all_diagnostics(&roots, levels, deny);
        let messages = report.diagnostics.iter().map(|d| d.message.clone());
        (messages.collect(), report.errors)
    })
}

#[test]
fn diagnostics_change_without_invalidating_readers() {
    let mut db = plain();
    db.db.write(|w| {
        let file = w.file_id(NormPath::new("numbers"));
        w.set_file_text(file, "0123456789".into(), Durability::High);
        w.set::<Number>(1, 1, Durability::Low);
        w.set::<Number>(2, 1, Durability::Low);
    });
    let (messages, _) = report(&db, LintLevels::default(), false);
    // Each memo once, in source order.
    assert_eq!(messages, ["node 1: 1", "node 2: 1", "node 9: 9"]);

    set(&mut db, 2, 5, Durability::Low);
    let (messages, _) = report(&db, LintLevels::default(), false);
    assert_eq!(messages, ["node 1: 1", "node 2: 5", "node 9: 9"]);
    db.assert_ran(&["noisy(2)"]);
    db.assert_not_ran(&["listener"]);

    let (_, errors) = report(&db, LintLevels::default(), true);
    assert_eq!(errors, 3);
    let mut allow = LintLevels::default();
    let name = Code::W1002.info().lint.expect("a lint").name;
    allow.push(name, Level::Allow).unwrap();
    assert_eq!(report(&db, allow, false).0, Vec::<String>::new());
}

static IMPURE: AtomicU32 = AtomicU32::new(0);

query! {
    pub struct Impure as fn impure(cx, _key: ()) -> u32 {
        number(cx, 100);
        IMPURE.fetch_add(1, Relaxed)
    }
}

#[test]
fn verify_mode_finds_an_impure_query() {
    let mut db = TestDb::new();
    set(&mut db, 100, 1, Durability::Low);
    db.run(|cx| impure(cx, ()));
    set(&mut db, 0, 1, Durability::Low);
    let failed = std::panic::catch_unwind(|| db.run(|cx| impure(cx, ())));
    let ice = failed.unwrap_err().downcast::<Ice>().expect("an ICE");
    assert_eq!(ice.code, Code::E9022);
    assert!(ice.message.starts_with("impure(())"), "{}", ice.message);
    // The claim was released by the unwind.
    set(&mut db, 100, 2, Durability::Low);
    assert_eq!(db.run(|cx| parity(cx, 100)), 0);
}

#[test]
fn defaults_read_no_environment() {
    let options = DbOptions::default();
    assert_eq!((options.verify_one_in, options.log), (0, false));
    let db = Db::new(options);
    let values: Arc<[u32]> = [1, 2].into();
    let id = db.run(|cx| cx.intern(values.clone())).unwrap();
    assert_eq!(db.run(|cx| cx.intern(values.clone())), Ok(id));
    assert_eq!(db.run(|cx| cx.lookup(id)), Ok(values));
}
