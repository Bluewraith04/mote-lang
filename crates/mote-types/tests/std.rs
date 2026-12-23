//! The standard library checks cleanly, its bodies included.

use mote_base::LintLevels;
use mote_db::testing::TestDb;
use mote_types::ty::DefKind;
use mote_types::{PackageSources, check_std, def_map, set_package, typecheck_body};

#[test]
fn every_body_of_std_checks_without_a_diagnostic() {
    let mut db = TestDb::new();
    let root = db.set_file("src/main.mote", "fn main() {}\n");
    db.db.write(|writer| {
        let sources = PackageSources {
            root,
            files: vec![root],
            prelude: true,
        };
        set_package(writer, sources);
    });
    db.run(|cx| {
        let map = def_map(cx, ());
        let functions = map
            .defs
            .iter()
            .filter(|d| d.kind == DefKind::Function && map.is_std(d.module));
        let mut checked = 0;
        for data in functions {
            let body = typecheck_body(cx, data.def);
            assert!(body.diags.is_empty(), "{}: {:?}", data.name, body.diags);
            checked += 1;
        }
        assert!(checked > 0);
        let report = check_std(cx, LintLevels::default(), false);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    });
}
