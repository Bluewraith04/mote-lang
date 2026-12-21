//! Every program that checks lowers to IR that verifies at each level.

mod support;

use std::fs;
use std::path::PathBuf;

use mote_base::Target;
use support::{At, Package};

fn programs() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../mote-types/tests/corpus/pass");
    let mut found = Vec::new();
    for entry in fs::read_dir(dir).expect("the corpus directory") {
        let path = entry.expect("a directory entry").path();
        if path.extension().is_some_and(|e| e == "mote") {
            let name = path.file_stem().unwrap().to_string_lossy().to_string();
            found.push((name, fs::read_to_string(&path).expect("a program")));
        }
    }
    found.sort();
    found
}

#[test]
fn programs_lower_and_verify() {
    let mut problems = Vec::new();
    let mut lowered = 0;
    for (name, source) in programs() {
        let package = Package::new(&source);
        if !package.errors().is_empty() {
            continue;
        }
        lowered += 1;
        for target in [Target::X86_64LinuxGnu, Target::Wasm32Freestanding] {
            let codes = package.codes(target);
            if codes.iter().any(|c| c != "E8775") {
                problems.push(format!("{name} on {target:?}: {codes:?}"));
            }
            for at in [At::L0, At::L1, At::L2] {
                let errors = package.module(at, target).verify();
                if !errors.is_empty() {
                    problems.push(format!("{name} {at:?} on {target:?}: {:?}", errors.first()));
                }
            }
        }
    }
    assert_eq!(problems, Vec::<String>::new());
    assert!(lowered > 20, "only {lowered} programs lowered");
}
