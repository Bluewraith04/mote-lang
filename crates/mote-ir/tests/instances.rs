//! Which instances a package compiles, and what an edit compiles again.

mod support;

use mote_base::Target;
use mote_db::testing::TestDb;
use mote_ir::lower::instance_name;
use mote_ir::mono::mono_set;
use mote_ir::queries::owned_ir;
use mote_types::config::{BuildConfig, Profile, set_build_config};
use mote_types::def_map;
use support::Package;

const SOURCE: &str = "
fn main() {
    let a = twice(1)
    let b = twice(true)
    if b && a == 1 {}
}

fn identity<T>(move value: T) -> T {
    value
}

fn twice<T>(move value: T) -> T {
    identity(identity(value))
}
";

/// The package built for speed, so that nothing of `std` is added to check it.
fn unchecked(source: &str) -> Package {
    let mut package = Package::new(source);
    let config = BuildConfig {
        profile: Profile::Speed,
        ..BuildConfig::default()
    };
    package
        .db
        .db
        .write(|writer| set_build_config(writer, config));
    package
}

/// Lowers every instance and gives their names.
fn lower(db: &TestDb) -> Vec<String> {
    db.run(|cx| {
        let map = def_map(cx, ());
        mono_set(cx, ())
            .0
            .iter()
            .map(|&instance| {
                let ir = owned_ir(cx, (instance, Target::X86_64LinuxGnu));
                assert!(ir.0.is_some(), "every instance lowers");
                instance_name(cx, &map, instance.0, instance.1)
            })
            .collect()
    })
}

/// How many instances changed their IR since the last time this was asked.
fn lowered(db: &TestDb) -> usize {
    db.ran()
        .iter()
        .filter(|ran| ran.starts_with("owned_ir("))
        .count()
}

#[test]
fn each_set_of_type_arguments_is_one_instance() {
    let package = unchecked(SOURCE);
    let mut names = lower(&package.db);
    names.sort();
    assert_eq!(
        names,
        [
            "pkg.identity<Bool>",
            "pkg.identity<Int64>",
            "pkg.main",
            "pkg.twice<Bool>",
            "pkg.twice<Int64>",
        ]
    );
}

#[test]
fn an_edit_of_a_generic_body_changes_only_its_instances() {
    let mut package = unchecked(SOURCE);
    lower(&package.db);
    assert_eq!(lowered(&package.db), 5);
    let edited = SOURCE.replace(
        "identity(identity(value))",
        "identity(identity(identity(value)))",
    );
    package.db.set_file("src/main.mote", &edited);
    lower(&package.db);
    assert_eq!(lowered(&package.db), 2);
}
