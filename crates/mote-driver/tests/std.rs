//! Programs that use what `std` keeps to itself, as executables and as Wasm
//! modules.

mod support;

use std::path::{Path, PathBuf};

use support::{Ran, mote, run_file, run_wasm, scratch, text};

fn source(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/std/{name}/main.mote"))
}

/// Builds the program `name` with the flags and gives the file.
#[track_caller]
fn build(name: &str, folder: &Path, file: &str, flags: &[&str]) -> PathBuf {
    let output = folder.join(file);
    let mut args: Vec<String> = ["build", text(&source(name)), "--no-db-cache"]
        .iter()
        .chain(flags)
        .map(|arg| (*arg).to_string())
        .collect();
    args.push(format!("--output={}", text(&output)));
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = mote_driver::run_with_std_internals(&args, &mut out, &mut err);
    assert_eq!(status, 0, "{}", String::from_utf8_lossy(&err));
    output
}

/// Runs `name` built checked and built for speed, on both back ends.
#[track_caller]
fn on_both(name: &str, flags: &[&str]) -> (Ran, Ran) {
    let folder = scratch(&format!("std-{name}{}", flags.concat()));
    let exe = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    let native = build(name, &folder, &exe, flags);
    let wasm_flags = [flags, &["--target=wasm32-wasi"]].concat();
    let wasm = build(name, &folder, &format!("{name}.wasm"), &wasm_flags);
    (run_file(&native), run_wasm(&wasm))
}

#[test]
fn counted_objects_count_promote_and_die() {
    for flags in [&["--check-unsafe"][..], &[]] {
        let (native, wasm) = on_both("counts", flags);
        assert_eq!(native.stdout, "counts ok\n", "{}", native.stderr);
        assert_eq!(native.stderr, "");
        assert_eq!(native, wasm);
    }
}

#[test]
fn a_reused_block_holds_a_list_of_its_own_length() {
    for flags in [&["--check-unsafe"][..], &[]] {
        let (native, wasm) = on_both("reuse", flags);
        assert_eq!(native.stdout, "2:\n2:\n", "{}", native.stderr);
        assert_eq!(native, wasm);
    }
}

#[test]
fn a_count_that_cannot_grow_and_a_foreign_owner_fault() {
    for (name, message) in [
        ("count_overflow", "fault: refcount overflow"),
        ("atomic_overflow", "fault: refcount overflow"),
        ("owner", "unshared object touched by another thread"),
    ] {
        let (native, wasm) = on_both(name, &["--check-unsafe"]);
        assert_eq!(native.status, Some(101), "{name}: {}", native.stderr);
        assert!(native.stderr.contains(message), "{}", native.stderr);
        assert_eq!(native, wasm);
    }
}

#[test]
fn a_program_of_the_command_cannot_use_what_std_keeps() {
    let folder = scratch("std-private");
    let ran = mote(
        &["check", text(&source("counts")), "--no-db-cache"],
        &folder.join("cache"),
    );
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    assert!(ran.stderr.contains("E1030"), "{}", ran.stderr);
}
