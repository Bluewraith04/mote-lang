//! An edit re-checks only what it can change.

use mote_base::LintLevels;
use mote_db::testing::TestDb;
use mote_types::{PackageSources, set_package};

const PATH: &str = "src/main.mote";

fn bodies_checked(db: &TestDb) -> usize {
    db.run(|cx| {
        let report = mote_types::check(cx, LintLevels::default(), false);
        assert!(report.diagnostics.is_empty());
    });
    let ran = db.ran();
    ran.iter()
        .filter(|ran| ran.starts_with("typecheck_body("))
        .count()
}

/// How many constants are evaluated to check the package.
fn constants_evaluated(db: &TestDb) -> usize {
    db.run(|cx| {
        let report = mote_types::check(cx, LintLevels::default(), false);
        assert!(report.diagnostics.is_empty());
    });
    let ran = db.ran();
    ran.iter()
        .filter(|ran| ran.starts_with("const_value("))
        .count()
}

#[test]
fn a_constant_is_evaluated_again_only_when_what_it_calls_changes() {
    let text = |used: u32, other: u32| {
        format!(
            "fn used() -> Int {{ {used} }}\n\nfn other() -> Int {{ {other} }}\n\n\
             const VALUE: Int = used()\n\nfn main() {{}}\n"
        )
    };
    let mut db = TestDb::new();
    let root = db.set_file(PATH, &text(1, 1));
    db.db.write(|writer| {
        set_package(
            writer,
            PackageSources {
                root,
                files: vec![root],
                prelude: true,
            },
        );
        mote_types::comptime::set_engine(writer, mote_ir::interp::engine);
    });
    assert_eq!(constants_evaluated(&db), 1);

    db.set_file(PATH, &text(1, 2));
    assert_eq!(constants_evaluated(&db), 0);

    db.set_file(PATH, &text(2, 2));
    assert_eq!(constants_evaluated(&db), 1);
}

#[test]
fn editing_one_body_checks_only_that_body() {
    let mut db = TestDb::new();
    let root = db.set_file(PATH, "fn one() {}\n\nfn two() {}\n\nfn main() {}\n");
    db.db.write(|writer| {
        set_package(
            writer,
            PackageSources {
                root,
                files: vec![root],
                prelude: true,
            },
        );
    });
    assert_eq!(bodies_checked(&db), 3);

    db.set_file(
        PATH,
        "fn one() {\n    one()\n}\n\nfn two() {}\n\nfn main() {}\n",
    );
    assert_eq!(bodies_checked(&db), 1);
}
