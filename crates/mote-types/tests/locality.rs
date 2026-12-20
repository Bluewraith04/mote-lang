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
