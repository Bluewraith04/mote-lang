//! Lays out the types of a package held in one source text.
#![allow(dead_code)] // Each test file uses a part.

use std::sync::Arc;

use mote_base::{LintLevels, Severity, Target, intern};
use mote_db::testing::TestDb;
use mote_db::{Cx, Root};
use mote_layout::{Layout, LayoutOf, layout_of};
use mote_types::ty::DefKind;
use mote_types::{PackageSources, Ty, def_map, set_package};

pub struct Package {
    db: TestDb,
}

/// The type a name stands for: a primitive, a struct or an enum.
fn named(cx: &Cx<'_>, name: &str) -> Ty {
    if let Some(ty) = Ty::primitive(name) {
        return ty;
    }
    let symbol = intern(name);
    let map = def_map(cx, ());
    let data = map
        .defs
        .iter()
        .find(|d| d.name == symbol && matches!(d.kind, DefKind::Struct | DefKind::Enum))
        .unwrap_or_else(|| panic!("no type `{name}`"));
    Ty::Adt(data.def)
}

impl Package {
    pub fn new(source: &str) -> Package {
        let mut db = TestDb::new();
        let file = db.set_file("src/main.mote", source);
        db.db.write(|writer| {
            set_package(
                writer,
                PackageSources {
                    root: file,
                    files: vec![file],
                    prelude: true,
                },
            );
        });
        Package { db }
    }

    /// The codes of what names and types report.
    pub fn errors(&self) -> Vec<String> {
        self.db.run(|cx| {
            let report = mote_types::check(cx, LintLevels::default(), false);
            report
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .map(|d| d.code.as_str().to_string())
                .collect()
        })
    }

    pub fn ty(&self, name: &str) -> Ty {
        self.db.run(|cx| named(cx, name))
    }

    pub fn find(&self, name: &str, target: Target) -> Option<Arc<Layout>> {
        self.db.run(|cx| layout_of(cx, (named(cx, name), target)))
    }

    pub fn of(&self, ty: Ty, target: Target) -> Arc<Layout> {
        self.db
            .run(|cx| layout_of(cx, (ty, target)))
            .expect("a type that fits")
    }

    #[track_caller]
    pub fn layout(&self, name: &str, target: Target) -> Arc<Layout> {
        self.find(name, target).expect("a type that fits")
    }

    /// The codes and messages that laying out `name` reports.
    pub fn layout_reports(&self, name: &str, target: Target) -> Vec<(String, String)> {
        self.db.run(|cx| {
            let root = Root::new::<LayoutOf>((named(cx, name), target));
            let report = cx.all_diagnostics(&[root], LintLevels::default(), false);
            report
                .diagnostics
                .iter()
                .map(|d| (d.code.as_str().to_string(), d.message.clone()))
                .collect()
        })
    }
}
