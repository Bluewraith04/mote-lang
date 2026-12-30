//! `mote fmt`: what it writes, what it reports and that programs behave the
//! same after it.

mod support;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use support::{Ran, mote, mote_in, scratch, text};

const UNTIDY: &str = "fn main(){println( \"a\" )}\n";
const TIDY: &str = "fn main() {\n    println(\"a\")\n}\n";

/// A folder holding one file, and the path of the file.
fn holding(test: &str, source: &str) -> (PathBuf, PathBuf) {
    let folder = scratch(test);
    let file = folder.join("main.mote");
    fs::write(&file, source).expect("the file is written");
    (folder, file)
}

fn fmt(folder: &Path, args: &[&str]) -> Ran {
    let args: Vec<&str> = ["fmt"].iter().chain(args).copied().collect();
    mote_in(&args, &folder.join("cache"), Some(folder))
}

fn read(file: &Path) -> String {
    fs::read_to_string(file).expect("the file is read")
}

#[test]
fn a_file_is_formatted_in_place() {
    let (folder, file) = holding("fmt-write", UNTIDY);
    let ran = fmt(&folder, &[]);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(read(&file), TIDY);
}

#[test]
fn check_names_what_would_change_and_writes_nothing() {
    let (folder, file) = holding("fmt-check", UNTIDY);
    let ran = fmt(&folder, &["--check"]);
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    assert!(ran.stdout.contains("main.mote"), "{}", ran.stdout);
    assert_eq!(read(&file), UNTIDY);
    fs::write(&file, TIDY).expect("the file is written");
    let clean = fmt(&folder, &["--check"]);
    assert_eq!((clean.status, clean.stdout.as_str()), (Some(0), ""));
}

#[test]
fn diff_shows_the_change() {
    let (folder, file) = holding("fmt-diff", UNTIDY);
    let ran = fmt(&folder, &["--diff", "main.mote"]);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stdout.contains("-fn main(){"), "{}", ran.stdout);
    assert!(ran.stdout.contains("+fn main() {"), "{}", ran.stdout);
    assert_eq!(read(&file), UNTIDY);
}

#[test]
fn a_range_formats_only_its_entry() {
    let (folder, file) = holding("fmt-range", "fn a(){}\nfn b(){}\n");
    let ran = fmt(&folder, &["--range", "2:1-2:2", "main.mote"]);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(read(&file), "fn a(){}\nfn b() {}\n");
}

#[test]
fn a_parse_error_leaves_the_file_alone() {
    let source = "fn a(){}\nfn b( {\n";
    let (folder, file) = holding("fmt-error", source);
    let ran = fmt(&folder, &[]);
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    assert!(ran.stderr.contains("error[E0"), "{}", ran.stderr);
    assert_eq!(read(&file), source);
    let forced = fmt(&folder, &["--force"]);
    assert_eq!(forced.status, Some(0), "{}", forced.stderr);
    assert!(read(&file).starts_with("fn a() {}\n"), "{}", read(&file));
}

#[test]
fn generated_files_are_formatted_only_when_named() {
    let source = "// @generated\nfn a(){}\n";
    let (folder, file) = holding("fmt-generated", source);
    assert_eq!(fmt(&folder, &[]).status, Some(0));
    assert_eq!(read(&file), source);
    assert_eq!(fmt(&folder, &["main.mote"]).status, Some(0));
    assert_eq!(read(&file), "// @generated\nfn a() {}\n");
}

#[test]
fn switches_that_conflict_are_refused() {
    let folder = scratch("fmt-conflict");
    for args in [
        &["--stdin", "."][..],
        &["--stdin-path", "a.mote"],
        &["--range", "1:1-1:2"],
        &["--range", "1-2", "main.mote"],
    ] {
        let ran = fmt(&folder, args);
        assert_eq!(ran.status, Some(3), "{args:?}: {}", ran.stderr);
    }
}

/// The codes of the errors a run reports.
fn codes(ran: &Ran) -> Vec<String> {
    let mut out: Vec<String> = ran
        .stderr
        .split("error[")
        .skip(1)
        .filter_map(|rest| rest.split(']').next())
        .map(str::to_string)
        .collect();
    out.sort();
    out
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("the folder is made");
    for entry in fs::read_dir(from).expect("a program") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.path().is_dir() {
            copy(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).expect("the file is copied");
        }
    }
}

#[test]
fn programs_behave_the_same_after_formatting() {
    let programs = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs");
    let folder = scratch("fmt-programs");
    let cache = folder.join("cache");
    for entry in fs::read_dir(programs).expect("the programs") {
        let original = entry.expect("a program").path();
        let formatted = folder.join(original.file_name().expect("a name"));
        copy(&original, &formatted);
        let wrote = mote(&["fmt", text(&formatted)], &cache);
        assert_eq!(wrote.status, Some(0), "{original:?}: {}", wrote.stderr);
        // One seed for both runs, so that a program that prints a hash agrees.
        let run = |folder: &Path| {
            let output = Command::new(env!("CARGO_BIN_EXE_mote"))
                .args(["run", text(&folder.join("main.mote"))])
                .env("MOTE_CACHE_DIR", &cache)
                .env("MOTE_HASH_SEED", "1")
                .output()
                .expect("the mote binary starts");
            Ran::of(&output)
        };
        let (before, after) = (run(&original), run(&formatted));
        assert_eq!(before.stdout, after.stdout, "{original:?}");
        assert_eq!(before.status, after.status, "{original:?}");
        assert_eq!(codes(&before), codes(&after), "{original:?}");
    }
}

#[test]
fn a_long_line_is_warned_of_only_when_asked() {
    let source = format!("fn main() {{\n    println(\"{}\")\n}}\n", "a".repeat(100));
    let (folder, file) = holding("fmt-long-line", &source);
    let cache = folder.join("cache");
    let quiet = mote(&["check", text(&file)], &cache);
    assert!(!quiet.stderr.contains("W0310"), "{}", quiet.stderr);
    let asked = mote(&["check", "--warn", "line-too-long", text(&file)], &cache);
    assert!(asked.stderr.contains("warning[W0310]"), "{}", asked.stderr);
    assert_eq!(asked.status, Some(0), "{}", asked.stderr);
}
