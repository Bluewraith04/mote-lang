//! Checks a package held in memory and gives its IR at each level.
#![allow(dead_code)] // Each test file uses a part.

use mote_base::{LintLevels, Severity, Target};
use mote_db::testing::TestDb;
use mote_db::{Cx, Root};
use mote_ir::lower::instance_name;
use mote_ir::mono::{Instance, mono_set};
use mote_ir::queries::{IrOfInstance, OwnedIr, ir_of_instance, owned_ir};
use mote_ir::{Function, Module};
use mote_legalize::{LegalizedIr, legalized_ir};

use mote_types::config::{BuildConfig, Profile, set_build_config};
use mote_types::{PackageSources, def_map, set_package};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum At {
    L0,
    L1,
    L2,
}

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
            // Built for speed, so that nothing of `std` is added to check it.
            let config = BuildConfig {
                profile: Profile::Speed,
                ..BuildConfig::default()
            };
            set_build_config(writer, config);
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

    /// The codes that lowering every function to level L2 reports.
    pub fn codes(&self, target: Target) -> Vec<String> {
        self.db.run(|cx| {
            let roots: Vec<Root> = functions(cx)
                .into_iter()
                .map(|(_, def)| Root::new::<LegalizedIr>((def, target)))
                .chain(
                    functions(cx)
                        .into_iter()
                        .map(|(_, def)| Root::new::<OwnedIr>((def, target))),
                )
                .chain(
                    functions(cx)
                        .into_iter()
                        .map(|(_, def)| Root::new::<IrOfInstance>((def, target))),
                )
                .collect();
            let report = cx.all_diagnostics(&roots, LintLevels::default(), false);
            let mut codes: Vec<String> = report
                .diagnostics
                .iter()
                .map(|d| d.code.as_str().to_string())
                .collect();
            codes.sort();
            codes.dedup();
            codes
        })
    }

    /// Every function that lowers, at a level.
    pub fn module(&self, at: At, target: Target) -> Module {
        self.db.run(|cx| {
            let mut module = Module::default();
            for (_, def) in functions(cx) {
                let ir = match at {
                    At::L0 => ir_of_instance(cx, (def, target)),
                    At::L1 => owned_ir(cx, (def, target)),
                    At::L2 => legalized_ir(cx, (def, target)),
                };
                if let Some(function) = ir.0.clone() {
                    module.insert(function);
                }
            }
            module
        })
    }

    pub fn function(&self, name: &str, at: At, target: Target) -> Option<Function> {
        self.module(at, target).get(name).cloned()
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
