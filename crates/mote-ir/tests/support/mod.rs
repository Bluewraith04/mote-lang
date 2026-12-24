//! Checks and lowers a package held in memory.
#![allow(dead_code)] // Each test file uses a part.

use mote_base::{LintLevels, Severity, Target};
use mote_db::testing::TestDb;
use mote_db::{Cx, Root};
use mote_ir::lower::instance_name;
use mote_ir::mono::{Instance, mono_set};
use mote_ir::queries::{IrOfInstance, ir_of_instance};
use mote_ir::{Function, Module};

use mote_types::{PackageSources, def_map, set_package};

pub struct Package {
    pub db: TestDb,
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
            mote_types::comptime::set_engine(writer, mote_ir::interp::engine);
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

    /// The instances of the package with their IR names, in a fixed order.
    pub fn functions(&self) -> Vec<(String, Instance)> {
        self.db.run(functions)
    }

    /// The codes that lowering every function reports.
    pub fn lowering_codes(&self, target: Target) -> Vec<String> {
        self.db.run(|cx| {
            let roots: Vec<Root> = functions(cx)
                .into_iter()
                .map(|(_, def)| Root::new::<IrOfInstance>((def, target)))
                .collect();
            let report = cx.all_diagnostics(&roots, LintLevels::default(), false);
            report
                .diagnostics
                .iter()
                .map(|d| d.code.as_str().to_string())
                .collect()
        })
    }

    /// The function at level L0.
    pub fn l0(&self, name: &str, target: Target) -> Option<Function> {
        self.db.run(|cx| {
            let (_, def) = functions(cx).into_iter().find(|(n, _)| n == name)?;
            ir_of_instance(cx, (def, target)).0.clone()
        })
    }

    /// Every function that lowers, at level L0.
    pub fn l0_module(&self, target: Target) -> Module {
        self.db.run(|cx| {
            let mut module = Module::default();
            for (_, def) in functions(cx) {
                if let Some(function) = ir_of_instance(cx, (def, target)).0.clone() {
                    module.insert(function);
                }
            }
            module
        })
    }
}

fn functions(cx: &Cx<'_>) -> Vec<(String, Instance)> {
    let map = def_map(cx, ());
    let mut found: Vec<(String, Instance)> = mono_set(cx, ())
        .0
        .iter()
        .map(|&(def, args)| (instance_name(cx, &map, def, args), (def, args)))
        .collect();
    found.sort_by(|a, b| a.0.cmp(&b.0));
    found
}
