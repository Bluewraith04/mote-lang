//! Time taken. Run with `--release -- --ignored --nocapture`.

use std::hint::black_box;
use std::time::Instant;

use mote_db::syntax::item_tree;
use mote_db::testing::TestDb;
use mote_db::{Db, DbOptions, query};

query! {
    pub struct Same as fn same(_cx, key: u32) -> u32 {
        key
    }
}

#[test]
#[ignore = "a measurement"]
fn memoized_read() {
    let db = Db::new(DbOptions::default());
    db.run(|cx| {
        same(cx, 1);
        let reads = 10_000_000;
        let start = Instant::now();
        for _ in 0..reads {
            black_box(same(cx, black_box(1)));
        }
        println!("read    {:?}", start.elapsed() / reads);
    })
    .unwrap();
}

#[test]
#[ignore = "a measurement"]
fn one_edit_of_a_large_file() {
    let source = "fn area(r: Float) -> Float {\n    3.14 * r * r\n}\n\n".repeat(500);
    let mut db = TestDb::with_options(DbOptions::default());
    let file = db.set_file("a.mt", &source);
    db.run(|cx| item_tree(cx, file));
    let edited = source.replacen("3.14", "3.15", 1);
    let start = Instant::now();
    db.set_file("a.mt", &edited);
    db.run(|cx| mote_db::syntax::parse_file(cx, file));
    println!("parse   {:?}", start.elapsed());
    db.run(|cx| item_tree(cx, file));
    println!(
        "edit    {:?} for {} lines",
        start.elapsed(),
        edited.lines().count()
    );
}
