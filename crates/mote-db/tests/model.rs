//! Random edit scripts: every read equals evaluating from scratch.

mod common;

use std::sync::Arc;

use common::{Def, Node, Random, Value, model, value};
use mote_base::{LintLevels, NormPath};
use mote_db::{Db, DbOptions, Durability, Root, Schedule};

const NODES: u32 = 12;

fn database(options: DbOptions) -> Db {
    let mut db = Db::new(options);
    db.write(|w| {
        // The file that the test diagnostics point into.
        let file = w.file_id(NormPath::new("nodes"));
        w.set_file_text(
            file,
            "x".repeat(NODES as usize + 1).into(),
            Durability::High,
        );
    });
    db
}

/// Changes some nodes, in the database and in the model.
fn edit(db: &mut Db, defs: &mut [Option<Def>], random: &mut Random, cycles: bool) {
    db.write(|w| {
        for _ in 0..=random.below(3) {
            let node = random.below(NODES);
            let durability = match random.below(6) {
                0 => Durability::High,
                1 => Durability::Medium,
                _ => Durability::Low,
            };
            if random.below(10) == 0 {
                defs[node as usize] = None;
                w.remove::<Node>(node);
            } else {
                let def = random.def(node, NODES, cycles);
                defs[node as usize] = Some(def.clone());
                w.set::<Node>(node, Arc::new(def), durability);
            }
        }
    });
}

fn messages(db: &Db, roots: &[u32]) -> Vec<String> {
    let roots: Vec<Root> = roots.iter().map(|&n| Root::new::<Value>(n)).collect();
    db.run(|cx| {
        let report = cx.all_diagnostics(&roots, LintLevels::default(), false);
        report.diagnostics.into_iter().map(|d| d.message).collect()
    })
    .unwrap()
}

fn script(seed: u64, cycles: bool, options: DbOptions) {
    let mut random = Random(seed * 2 + 1);
    let mut db = database(options.clone());
    let mut defs: Vec<Option<Def>> = vec![None; NODES as usize];
    for step in 0..60 {
        edit(&mut db, &mut defs, &mut random, cycles);
        let expected = model(&defs);
        for _ in 0..random.below(8) {
            let node = random.below(NODES);
            let found = db.run(|cx| value(cx, node)).unwrap();
            assert_eq!(
                found, expected[node as usize],
                "seed {seed} step {step} node {node}: {defs:?}"
            );
        }
        if random.below(9) == 0 {
            db.sweep();
        }
        if step % 10 == 9 {
            // Reports equal those of a database with no history.
            let all: Vec<u32> = (0..NODES).collect();
            let mut fresh = database(options.clone());
            fresh.write(|w| {
                for (node, def) in (0..).zip(&defs) {
                    if let Some(def) = def {
                        w.set::<Node>(node, Arc::new(def.clone()), Durability::Low);
                    }
                }
            });
            assert_eq!(
                messages(&db, &all),
                messages(&fresh, &all),
                "seed {seed} step {step}: {defs:?}"
            );
        }
    }
}

fn verifying() -> DbOptions {
    DbOptions {
        verify_one_in: 1,
        ..DbOptions::default()
    }
}

#[test]
fn acyclic_graphs_match_the_model() {
    for seed in 0..200 {
        script(seed, false, verifying());
    }
}

#[test]
fn cyclic_graphs_match_the_model() {
    for seed in 0..300 {
        script(seed, true, verifying());
    }
}

#[test]
fn shortcuts_without_verification_match_the_model() {
    for seed in 0..200 {
        script(seed, true, DbOptions::default());
    }
}

#[test]
fn parallel_schedules_give_the_same_results() {
    let keys: Vec<u32> = (0..NODES).collect();
    for seed in 0..1000 {
        let mut random = Random(seed * 2 + 1);
        let options = DbOptions {
            threads: 1 + (seed % 8) as usize,
            schedule: Schedule::Random(seed),
            ..DbOptions::default()
        };
        let mut db = database(options);
        let mut alone = database(DbOptions {
            schedule: Schedule::Sequential,
            ..DbOptions::default()
        });
        let mut defs: Vec<Option<Def>> = vec![None; NODES as usize];
        let cycles = seed % 2 == 0;
        for _ in 0..3 {
            let start = random.0;
            edit(&mut db, &mut defs, &mut random, cycles);
            edit(&mut alone, &mut defs, &mut Random(start), cycles);
            let found = db.run(|cx| cx.par_map(&keys, value)).unwrap();
            assert_eq!(found, model(&defs), "seed {seed}: {defs:?}");
            let one = alone.run(|cx| cx.par_map(&keys, value)).unwrap();
            assert_eq!(found, one, "seed {seed}: {defs:?}");
            assert_eq!(messages(&db, &keys), messages(&alone, &keys), "seed {seed}");
        }
    }
}
