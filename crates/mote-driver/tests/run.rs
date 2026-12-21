//! Runs the programs of `tests/programs` with `mote run`.

use std::path::PathBuf;
use std::process::{Command, Output};

fn run(program: &str) -> Output {
    let path: PathBuf = [
        env!("CARGO_MANIFEST_DIR"),
        "tests",
        "programs",
        program,
        "main.mote",
    ]
    .iter()
    .collect();
    Command::new(env!("CARGO_BIN_EXE_mote"))
        .arg("run")
        .arg(&path)
        .output()
        .expect("the mote binary starts")
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[track_caller]
fn passes(program: &str, expected_output: &str) {
    let output = run(program);
    assert_eq!(
        (stdout(&output), output.status.code()),
        (expected_output.to_string(), Some(0)),
        "{program}: {}",
        stderr(&output)
    );
}

#[test]
fn hello_world_prints_its_line() {
    passes("hello", "hello\n");
}

#[test]
fn arithmetic_gives_the_expected_results() {
    passes("arithmetic", "arithmetic ok\n");
}

#[test]
fn structs_give_the_expected_results() {
    passes("structs", "structs ok\n");
}

#[test]
fn enums_give_the_expected_results() {
    passes("enums", "enums ok\n");
}

#[test]
fn control_flow_gives_the_expected_results() {
    passes("control", "control ok\n");
}

#[test]
fn exit_ends_the_program_with_its_status() {
    let output = run("exit_code");
    assert_eq!(output.status.code(), Some(7));
    assert_eq!(stdout(&output), "");
}

#[test]
fn an_overflow_faults_with_status_101() {
    let output = run("fault_overflow");
    assert_eq!(output.status.code(), Some(101));
    let report = stderr(&output);
    assert!(
        report.starts_with("fault: integer overflow: addition overflowed\n"),
        "{report}"
    );
    assert!(report.contains("main.mote:2:5"), "{report}");
    assert!(report.contains("= in: pkg.add"), "{report}");
}

#[test]
fn a_division_by_zero_faults_with_status_101() {
    let output = run("fault_divide");
    assert_eq!(output.status.code(), Some(101));
    let report = stderr(&output);
    assert!(report.starts_with("fault: division by zero\n"), "{report}");
    assert!(report.contains("main.mote:2:5"), "{report}");
}

#[test]
fn a_shift_out_of_range_faults_with_the_amount() {
    let output = run("fault_shift");
    assert_eq!(output.status.code(), Some(101));
    let report = stderr(&output);
    assert!(
        report.starts_with("fault: shift out of range: shift amount 40 out of range\n"),
        "{report}"
    );
}

#[track_caller]
fn refused(program: &str, code: &str) {
    let output = run(program);
    assert_eq!(output.status.code(), Some(1), "{program}");
    assert_eq!(stdout(&output), "", "nothing runs: {program}");
    let report = stderr(&output);
    assert!(
        report.starts_with(&format!("error[{code}]")),
        "{program}: {report}"
    );
}

#[test]
fn a_type_error_stops_the_run() {
    refused("error_type", "E2001");
}

#[test]
fn a_construct_the_compiler_does_not_support_stops_the_run() {
    refused("error_unsupported", "E8775");
}

#[test]
fn a_program_without_main_stops_the_run() {
    refused("error_no_main", "E5101");
}

#[test]
fn a_main_with_parameters_stops_the_run() {
    refused("error_main_params", "E5101");
}

#[test]
fn a_missing_file_stops_the_run() {
    let output = Command::new(env!("CARGO_BIN_EXE_mote"))
        .args(["run", "tests/programs/none/main.mote"])
        .output()
        .expect("the mote binary starts");
    assert_eq!(output.status.code(), Some(1));
    assert!(
        stderr(&output).starts_with("error[E8012]"),
        "{}",
        stderr(&output)
    );
}

#[test]
fn an_unknown_command_prints_the_usage() {
    let output = Command::new(env!("CARGO_BIN_EXE_mote"))
        .arg("walk")
        .output()
        .expect("the mote binary starts");
    assert_eq!(output.status.code(), Some(3));
    assert!(stderr(&output).starts_with("usage: mote run"));
}
