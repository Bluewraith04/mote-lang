//! Builds the programs of `tests/programs` with `mote build`, runs the files
//! and compares what they do with what `mote run` does.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn program(name: &str) -> PathBuf {
    [
        env!("CARGO_MANIFEST_DIR"),
        "tests",
        "programs",
        name,
        "main.mote",
    ]
    .iter()
    .collect()
}

/// A folder for the files one test makes.
fn scratch(test: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("build")
        .join(test);
    let _ = fs::remove_dir_all(&folder);
    fs::create_dir_all(&folder).expect("the folder is made");
    folder
}

fn mote(args: &[&Path]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_mote"))
        .args(args)
        .output()
        .expect("the mote binary starts")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Builds `name` into `folder` and gives the path of the file.
#[track_caller]
fn build(name: &str, folder: &Path) -> PathBuf {
    let output = folder.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
    let result = mote(&[Path::new("build"), &program(name), Path::new("-o"), &output]);
    assert_eq!(
        result.status.code(),
        Some(0),
        "{name}: {}",
        text(&result.stderr)
    );
    assert_eq!(text(&result.stdout), "", "{name}");
    assert!(output.is_file(), "{name}: no file at {}", output.display());
    output
}

/// The built program and `mote run` do the same thing.
#[track_caller]
fn same_as_run(name: &str) {
    let folder = scratch(name);
    let built = build(name, &folder);
    let built = Command::new(&built).output().expect("the program starts");
    let run = mote(&[Path::new("run"), &program(name)]);
    assert_eq!(
        (
            text(&built.stdout),
            text(&built.stderr),
            built.status.code()
        ),
        (text(&run.stdout), text(&run.stderr), run.status.code()),
        "{name}"
    );
}

#[test]
fn hello_world_prints_its_line() {
    same_as_run("hello");
    let folder = scratch("hello_line");
    let built = Command::new(build("hello", &folder)).output().unwrap();
    assert_eq!(text(&built.stdout), "hello\n");
    assert_eq!(built.status.code(), Some(0));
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
fn exit_ends_the_built_program_with_its_status() {
    same_as_run("exit_code");
    let folder = scratch("exit_status");
    let built = Command::new(build("exit_code", &folder)).output().unwrap();
    assert_eq!(built.status.code(), Some(7));
}

#[test]
fn faults_report_the_same_and_end_with_status_101() {
    for name in ["fault_overflow", "fault_divide", "fault_shift"] {
        same_as_run(name);
        let folder = scratch(&format!("{name}_status"));
        let built = Command::new(build(name, &folder)).output().unwrap();
        assert_eq!(built.status.code(), Some(101), "{name}");
        assert!(text(&built.stderr).starts_with("fault: "), "{name}");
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
        let folder = scratch(name);
        let output = folder.join("program");
        let built = mote(&[Path::new("build"), &program(name), Path::new("-o"), &output]);
        let run = mote(&[Path::new("run"), &program(name)]);
        assert_eq!(built.status.code(), Some(1), "{name}");
        assert!(
            text(&built.stderr).starts_with(&format!("error[{code}]")),
            "{name}: {}",
            text(&built.stderr)
        );
        assert_eq!(text(&built.stderr), text(&run.stderr), "{name}");
        assert!(!output.exists(), "{name}: a file was made");
    }
}

#[test]
fn equal_input_gives_a_file_of_equal_bytes() {
    let first = fs::read(build("structs", &scratch("determinism_a"))).unwrap();
    let second = fs::read(build("structs", &scratch("determinism_b"))).unwrap();
    assert_eq!(first, second);
}

#[test]
fn the_default_output_is_named_after_the_source_in_the_current_folder() {
    let folder = scratch("default_output");
    let result = Command::new(env!("CARGO_BIN_EXE_mote"))
        .current_dir(&folder)
        .arg("build")
        .arg(program("hello"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(0), "{}", text(&result.stderr));
    let file = folder.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    assert!(file.is_file(), "no file at {}", file.display());
}

#[test]
fn a_file_that_cannot_be_written_is_an_error_and_leaves_nothing() {
    let folder = scratch("unwritable");
    let output = folder.join("no_such_folder").join("program");
    let result = mote(&[
        Path::new("build"),
        &program("hello"),
        Path::new("-o"),
        &output,
    ]);
    assert_eq!(result.status.code(), Some(1));
    assert!(
        text(&result.stderr).starts_with("error[E8013]"),
        "{}",
        text(&result.stderr)
    );
    assert!(!output.exists());
}

#[test]
fn a_failed_move_leaves_no_half_file() {
    let folder = scratch("blocked");
    // A folder where the output belongs cannot be replaced by a file.
    let output = folder.join("program");
    fs::create_dir(&output).unwrap();
    let result = mote(&[
        Path::new("build"),
        &program("hello"),
        Path::new("-o"),
        &output,
    ]);
    assert_eq!(result.status.code(), Some(1));
    assert!(text(&result.stderr).starts_with("error[E8013]"));
    assert!(!folder.join("program.tmp").exists());
}

#[test]
fn a_command_line_that_is_not_understood_prints_the_usage() {
    let cases: [&[&str]; 5] = [
        &["build"],
        &["build", "a.mote", "b.mote"],
        &["build", "a.mote", "-o"],
        &["build", "a.mote", "--release"],
        &["build", "a.mote", "-o", "x", "-o", "y"],
    ];
    for args in cases {
        let paths: Vec<&Path> = args.iter().map(Path::new).collect();
        let result = mote(&paths);
        assert_eq!(result.status.code(), Some(3), "{args:?}");
        assert!(
            text(&result.stderr).contains("usage: mote build <file.mote> [-o <output>]"),
            "{args:?}: {}",
            text(&result.stderr)
        );
    }
}

#[test]
fn a_missing_source_file_stops_the_build() {
    let result = mote(&[
        Path::new("build"),
        Path::new("tests/programs/none/main.mote"),
    ]);
    assert_eq!(result.status.code(), Some(1));
    assert!(text(&result.stderr).starts_with("error[E8012]"));
}
