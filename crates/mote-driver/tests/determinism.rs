//! Every output of the compiler is the same whatever seed its hash maps have
//! and however many threads it runs.

mod support;

use std::collections::hash_map::RandomState;
use std::fs;
use std::hash::BuildHasher;
use std::path::Path;
use std::process::Command;

use support::{Ran, program, scratch, text};

const THREADS: [&str; 3] = ["1", "2", "8"];

/// Programs with several modules, generics, traits, closures, compile time
/// evaluation, derives and reflection.
const PROGRAMS: [&str; 8] = [
    "traits",
    "generics",
    "closure_methods",
    "comptime",
    "derive",
    "derive_shapes",
    "reflect",
    "construct",
];

/// A package with several errors and warnings in two files.
const BROKEN: [(&str, &str); 2] = [
    (
        "main.mote",
        "import other\n\n@derive(Eq)\nstruct Pair {\n    a: other.Opaque\n}\n\n\
         fn main() {\n    let x: Int = true\n    let y = missing\n}\n",
    ),
    (
        "other.mote",
        "pub struct Opaque {}\n\nfn unused(n: Int) -> Bool {\n    n\n}\n",
    ),
];

/// `mote` with a hash seed.
fn mote(args: &[&str], seed: u64, cache: &Path) -> Ran {
    let output = Command::new(env!("CARGO_BIN_EXE_mote"))
        .args(args)
        .env("MOTE_CACHE_DIR", cache)
        .env("MOTE_HASH_SEED", seed.to_string())
        .output()
        .expect("the mote binary starts");
    Ran::of(&output)
}

/// A seed that differs from run to run of the test.
fn random_seed() -> u64 {
    RandomState::new().hash_one(0u8)
}

/// The IR text and the built files of a program.
fn outputs(name: &str, seed: u64, threads: &str) -> Vec<Vec<u8>> {
    let folder = scratch(&format!("determinism-{name}-{threads}"));
    let cache = folder.join("cache");
    let jobs = format!("--jobs={threads}");
    let main = program(name);
    let mut found = Vec::new();
    for target in [None, Some("--target=wasm32-wasi")] {
        let file = folder.join("out");
        let output = format!("--output={}", text(&file));
        let mut args = vec!["build", text(&main), "--no-object-cache", &jobs, &output];
        args.extend(target);
        let built = mote(&args, seed, &cache);
        assert_eq!(built.status, Some(0), "{name}: {}", built.stderr);
        found.push(fs::read(&file).expect("the built file"));
    }
    let output = format!("--output={}", text(&folder.join("with-ir")));
    let args = [
        "build",
        text(&main),
        "--emit=ir",
        "--no-db-cache",
        &jobs,
        &output,
    ];
    let ir = mote(&args, seed, &cache);
    assert_eq!(ir.status, Some(0), "{name}: {}", ir.stderr);
    found.push(ir.stdout.into_bytes());
    found
}

#[test]
fn built_files_do_not_depend_on_the_hash_seed_or_the_threads() {
    for name in PROGRAMS {
        let expected = outputs(name, 0, THREADS[0]);
        for threads in THREADS {
            let seed = random_seed();
            let found = outputs(name, seed, threads);
            assert!(
                found == expected,
                "{name} differs with seed {seed} and {threads} threads"
            );
        }
    }
}

#[test]
fn diagnostics_do_not_depend_on_the_hash_seed_or_the_threads() {
    let folder = scratch("determinism-diagnostics");
    for (path, source) in BROKEN {
        fs::write(folder.join(path), source).expect("the file is written");
    }
    let main = folder.join("main.mote");
    for format in ["--format=human", "--format=json"] {
        let check = |seed: u64, threads: &str| {
            let cache = folder.join(format!("cache-{threads}"));
            let _ = fs::remove_dir_all(&cache);
            let jobs = format!("--jobs={threads}");
            mote(&["check", text(&main), format, &jobs], seed, &cache)
        };
        let expected = check(0, THREADS[0]);
        assert_eq!(expected.status, Some(1), "{}", expected.stderr);
        for threads in THREADS {
            let seed = random_seed();
            assert_eq!(
                check(seed, threads),
                expected,
                "seed {seed}, {threads} threads"
            );
        }
    }
}
