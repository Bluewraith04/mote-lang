//! Recovery, its determinism and cycles across threads.

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::time::{Duration, Instant};

use common::{Def, Node, Value, warn};
use mote_base::ice::Ice;
use mote_base::{Code, LintLevels, NormPath};
use mote_db::testing::TestDb;
use mote_db::{Cx, Db, DbOptions, Durability, Participant, Root, query};

fn graph(reads: &[&[u32]]) -> TestDb {
    let mut db = TestDb::new();
    db.db.write(|w| {
        let file = w.file_id(NormPath::new("nodes"));
        w.set_file_text(file, "x".repeat(20).into(), Durability::High);
        for (node, reads) in (0..).zip(reads) {
            let def = Def {
                base: 1,
                reads: reads.to_vec(),
            };
            w.set::<Node>(node, Arc::new(def), Durability::Low);
        }
    });
    db
}

/// The values of every node and the reported messages, read in `order`.
fn read(db: &TestDb, order: &[u32]) -> (Vec<u32>, Vec<String>) {
    db.run(|cx| {
        for &node in order {
            cx.get::<Value>(node);
        }
        let mut nodes = order.to_vec();
        nodes.sort_unstable();
        let values = nodes.iter().map(|&n| cx.get::<Value>(n)).collect();
        let roots: Vec<Root> = nodes.iter().map(|&n| Root::new::<Value>(n)).collect();
        let report = cx.all_diagnostics(&roots, LintLevels::default(), false);
        let messages = report.diagnostics.into_iter().map(|d| d.message);
        (values, messages.collect())
    })
}

#[test]
fn a_node_reading_itself_recovers() {
    let db = graph(&[&[0]]);
    assert_eq!(read(&db, &[0]), (vec![100], vec![]));
}

#[test]
fn every_start_order_gives_the_same_result() {
    // Two cycles that share node 1, and a reader outside both.
    let reads: &[&[u32]] = &[&[1], &[0, 2], &[1], &[0, 2]];
    let expected = (vec![100, 101, 102, 0], vec!["node 0: 1000".to_string()]);
    for order in [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 2, 1, 0]] {
        let db = graph(reads);
        let (values, messages) = read(&db, &order);
        assert_eq!(values, expected.0, "{order:?}");
        assert_eq!(messages, expected.1, "{order:?}");
    }
}

#[test]
fn a_cycle_that_an_edit_removes_is_forgotten() {
    let mut db = graph(&[&[1], &[0]]);
    assert_eq!(read(&db, &[0, 1]).0, [100, 101]);
    let def = Def {
        base: 3,
        reads: vec![],
    };
    db.db
        .write(|w| w.set::<Node>(1, Arc::new(def), Durability::Low));
    assert_eq!(read(&db, &[0, 1]).0, [4, 3]);
}

#[test]
fn an_old_dependency_that_turned_around_is_no_cycle() {
    let mut db = graph(&[&[1], &[]]);
    assert_eq!(read(&db, &[0, 1]).0, [2, 1]);
    db.db.write(|w| {
        for (node, reads) in [(0, vec![]), (1, vec![0])] {
            let def = Def { base: 1, reads };
            w.set::<Node>(node, Arc::new(def), Durability::Low);
        }
    });
    let (values, messages) = read(&db, &[0, 1]);
    assert_eq!((values, messages.len()), (vec![1, 2], 0));
}

query! {
    pub struct Endless as fn endless(cx, key: u32) -> u32 {
        endless(cx, (key + 1) % 2)
    }
}

#[test]
fn a_cycle_without_recovery_names_its_path() {
    let db = TestDb::new();
    let failed = std::panic::catch_unwind(|| db.run(|cx| endless(cx, 0)));
    let ice = failed.unwrap_err().downcast::<Ice>().expect("an ICE");
    assert_eq!(ice.code, Code::E9020);
    assert_eq!(
        ice.message,
        "query cycle: endless(0) -> endless(1) -> endless(0)"
    );
}

static ARRIVED: AtomicU32 = AtomicU32::new(0);

/// Holds each of two threads until both have claimed a node.
fn meet() {
    let start = Instant::now();
    ARRIVED.fetch_add(1, Relaxed);
    while ARRIVED.load(Relaxed) < 2 && start.elapsed() < Duration::from_secs(5) {
        std::thread::yield_now();
    }
}

query! {
    pub struct Ring as fn ring(cx, key: u32) -> u32, recover = broken {
        meet();
        ring(cx, (key + 1) % 2) + 1
    }
}

fn broken(cx: &Cx<'_>, key: u32, cycle: &[Participant]) -> u32 {
    if cycle.len() > 1 && key == 0 {
        warn(cx, 0, cycle.len() as u32);
    }
    50 + key
}

#[test]
fn a_cycle_across_threads_is_found() {
    let db = Db::new(DbOptions {
        threads: 2,
        ..DbOptions::default()
    });
    let values = db.run(|cx| cx.par_map(&[0, 1], ring)).unwrap();
    assert_eq!(values, [50, 51]);
}
