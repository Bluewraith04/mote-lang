//! Builds the programs of `tests/programs` with `mote build`, runs the files
//! and compares what they do with what `mote run` does.

mod support;

use std::fs;

use support::{Ran, build_native, jit, mote, mote_in, program, run_file, scratch, text};

/// The built program and `mote run` do the same thing.
#[track_caller]
fn same_as_run(name: &str) {
    let folder = scratch(&format!("build-{name}"));
    let built = run_file(&build_native(name, &folder, &folder.join("cache")));
    let run = jit(name, &folder.join("cache"));
    assert_eq!(built, run, "{name}");
}

#[test]
fn hello_world_prints_its_line() {
    same_as_run("hello");
    let folder = scratch("build-hello-line");
    let built = run_file(&build_native("hello", &folder, &folder.join("cache")));
    assert_eq!(built.stdout, "hello\n");
    assert_eq!(built.status, Some(0));
}

#[test]
fn arithmetic_does_what_run_does() {
    same_as_run("arithmetic");
}

#[test]
fn structs_do_what_run_does() {
    same_as_run("structs");
}

#[test]
fn enums_do_what_run_does() {
    same_as_run("enums");
}

#[test]
fn control_flow_does_what_run_does() {
    same_as_run("control");
}

#[test]
fn a_128_bit_integer_passes_through_a_built_call() {
    same_as_run("wide_call");
    let folder = scratch("build-wide-call");
    let built = run_file(&build_native("wide_call", &folder, &folder.join("cache")));
    assert_eq!(built.stdout, "wide call ok\n");
}

#[test]
fn a_built_program_converts_between_128_bit_integers_and_floats() {
    same_as_run("wide_float");
}

#[test]
fn a_built_program_returns_two_128_bit_integers() {
    same_as_run("wide_return");
}

#[test]
fn exit_ends_the_built_program_with_its_status() {
    same_as_run("exit_code");
    let folder = scratch("build-exit-status");
    let built = run_file(&build_native("exit_code", &folder, &folder.join("cache")));
    assert_eq!(built.status, Some(7));
}

#[test]
fn faults_report_the_same_and_end_with_status_101() {
    for name in ["fault_overflow", "fault_divide", "fault_shift"] {
        same_as_run(name);
        let folder = scratch(&format!("build-{name}-status"));
        let built = run_file(&build_native(name, &folder, &folder.join("cache")));
        assert_eq!(built.status, Some(101), "{name}");
        assert!(built.stderr.starts_with("fault: "), "{name}");
    }
}

#[test]
fn every_profile_builds_a_program_that_does_the_same() {
    for profile in ["--opt=debug", "--opt=speed", "--opt=size", "--release"] {
        for name in ["arithmetic", "structs", "enums", "control"] {
            let folder = scratch(&format!("build-profile-{name}"));
            let output = folder.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
            let built = mote(
                &[
                    "build",
                    text(&program(name)),
                    profile,
                    &format!("--output={}", text(&output)),
                ],
                &folder.join("cache"),
            );
            assert_eq!(built.status, Some(0), "{name} {profile}: {}", built.stderr);
            let ran = run_file(&output);
            assert_eq!(ran.status, Some(0), "{name} {profile}: {}", ran.stderr);
            assert_eq!(ran.stdout, format!("{name} ok\n"), "{name} {profile}");
        }
    }
}

#[test]
fn a_program_that_cannot_be_built_stops_with_the_message_of_run() {
    for (name, code) in [
        ("error_type", "E2001"),
        ("error_unsupported", "E8775"),
        ("error_no_main", "E5101"),
        ("error_main_params", "E5101"),
    ] {
        let folder = scratch(&format!("build-refused-{name}"));
        let cache = folder.join("cache");
        let output = folder.join("program");
        let built = mote(
            &[
                "build",
                text(&program(name)),
                &format!("--output={}", text(&output)),
            ],
            &cache,
        );
        let run = jit(name, &cache);
        assert_eq!(built.status, Some(1), "{name}");
        assert!(
            built.stderr.starts_with(&format!("error[{code}]")),
            "{name}: {}",
            built.stderr
        );
        assert_eq!(built.stderr, run.stderr, "{name}");
        assert!(!output.exists(), "{name}: a file was made");
    }
}

#[test]
fn equal_input_gives_a_file_of_equal_bytes() {
    let a = scratch("build-determinism-a");
    let b = scratch("build-determinism-b");
    let first = fs::read(build_native("structs", &a, &a.join("cache"))).unwrap();
    let second = fs::read(build_native("structs", &b, &b.join("cache"))).unwrap();
    assert_eq!(first, second);
}

#[test]
fn the_default_output_is_named_after_the_source_in_the_current_folder() {
    let folder = scratch("build-default-output");
    let result = mote_in(
        &["build", text(&program("hello"))],
        &folder.join("cache"),
        Some(&folder),
    );
    assert_eq!(result.status, Some(0), "{}", result.stderr);
    let file = folder.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    assert!(file.is_file(), "no file at {}", file.display());
}

#[test]
fn a_file_that_cannot_be_written_is_an_error_and_leaves_nothing() {
    let folder = scratch("build-unwritable");
    let output = folder.join("no_such_folder").join("program");
    let result = mote(
        &[
            "build",
            text(&program("hello")),
            &format!("--output={}", text(&output)),
        ],
        &folder.join("cache"),
    );
    assert_eq!(result.status, Some(1));
    assert!(
        result.stderr.starts_with("error[E8013]"),
        "{}",
        result.stderr
    );
    assert!(!output.exists());
}

#[test]
fn a_failed_move_leaves_no_half_file() {
    let folder = scratch("build-blocked");
    // A folder where the output belongs cannot be replaced by a file.
    let output = folder.join("program");
    fs::create_dir(&output).unwrap();
    let result = mote(
        &[
            "build",
            text(&program("hello")),
            &format!("--output={}", text(&output)),
        ],
        &folder.join("cache"),
    );
    assert_eq!(result.status, Some(1));
    assert!(result.stderr.starts_with("error[E8013]"));
    assert!(!folder.join("program.tmp").exists());
}

#[test]
fn a_missing_source_file_stops_the_build() {
    let result: Ran = mote(
        &["build", "tests/programs/none/main.mote"],
        &scratch("build-missing"),
    );
    assert_eq!(result.status, Some(1));
    assert!(result.stderr.starts_with("error[E8012]"));
}
