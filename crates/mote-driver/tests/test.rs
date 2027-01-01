//! `mote test`.

mod support;

use std::fs;

use support::{Ran, mote, program, scratch, text};

#[track_caller]
fn test_program(name: &str, more: &[&str]) -> Ran {
    let path = program(name);
    let mut args = vec!["test", text(&path)];
    args.extend(more);
    mote(&args, &scratch(&format!("test-{name}{}", more.concat())))
}

const ALL: &str = "test adds\nok adds\ntest gives_ok\nok gives_ok\ntest gives_an_error\n\
                   FAILED gives_an_error\ntest leaks_a_cycle\nFAILED leaks_a_cycle\n\
                   test leaks_raw_memory\nFAILED leaks_raw_memory\ntest runs_after_a_leak\n\
                   ok runs_after_a_leak\n3 passed, 3 failed\n";

#[test]
fn each_test_runs_and_a_failure_or_a_leak_fails_it() {
    let ran = test_program("tests_run", &[]);
    assert_eq!((ran.stdout.as_str(), ran.status), (ALL, Some(1)));
    for said in [
        "error: not today\n",
        "leak cycle: Node.next -> Node",
        "leak: 1 raw blocks",
    ] {
        assert!(ran.stderr.contains(said), "{said}: {}", ran.stderr);
    }
}

#[test]
fn leaks_are_found_in_a_release_build() {
    let ran = test_program("tests_run", &["--release"]);
    assert_eq!((ran.stdout.as_str(), ran.status), (ALL, Some(1)));
}

#[test]
fn the_wasm_build_runs_the_tests_alike() {
    let ran = test_program("tests_run", &["--target=wasm32-wasi"]);
    assert_eq!((ran.stdout.as_str(), ran.status), (ALL, Some(1)));
}

#[test]
fn filters_choose_tests_by_part_of_a_name_or_by_the_whole() {
    let ran = test_program("tests_run", &["adds", "gives_ok"]);
    let expected = "test adds\nok adds\ntest gives_ok\nok gives_ok\n2 passed, 0 failed\n";
    assert_eq!((ran.stdout.as_str(), ran.status), (expected, Some(0)));
    let ran = test_program("tests_run", &["--exact", "add"]);
    assert_eq!((ran.stdout.as_str(), ran.status), ("no tests\n", Some(0)));
}

#[test]
fn a_fault_ends_the_run_after_naming_its_test() {
    let ran = test_program("tests_fault", &[]);
    let expected = "test passes\nok passes\ntest faults\n";
    assert_eq!((ran.stdout.as_str(), ran.status), (expected, Some(101)));
    let report = "fault: assertion failed: \"a\" == \"b\"\n";
    assert!(ran.stderr.starts_with(report), "{}", ran.stderr);
}

/// What `command` says of a program written here.
fn of_source(name: &str, command: &str, source: &str) -> Ran {
    let folder = scratch(name);
    let main = folder.join("main.mote");
    fs::write(&main, source).expect("a program");
    mote(&[command, text(&main)], &folder.join("cache"))
}

#[test]
fn a_test_is_part_of_a_test_build_only() {
    let source = "@test\nfn t() {\n    let x: Int = true\n}\n\nfn main() {}\n";
    let ran = of_source("test-absent", "check", source);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    let ran = of_source("test-present", "test", source);
    assert_eq!(ran.status, Some(1), "{}", ran.stdout);
    assert!(ran.stderr.starts_with("error[E2001]"), "{}", ran.stderr);
}

#[test]
fn a_test_of_another_shape_is_refused() {
    for (name, source, code) in [
        ("test-parameter", "@test\nfn t(n: Int) {}\n", "error[E8780]"),
        (
            "test-result",
            "@test\nfn t() -> Int {\n    1\n}\n",
            "error[E8780]",
        ),
        (
            "test-argument",
            "@test(faults)\nfn t() {}\n",
            "error[E8781]",
        ),
    ] {
        let ran = of_source(name, "test", source);
        assert_eq!(ran.status, Some(1), "{name}: {}", ran.stdout);
        assert!(ran.stderr.starts_with(code), "{name}: {}", ran.stderr);
    }
}
