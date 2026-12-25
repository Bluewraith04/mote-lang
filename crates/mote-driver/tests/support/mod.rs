//! What the tests of the commands share.

#![allow(dead_code)] // Each test file uses part of it.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

/// Every file under `folder`.
pub fn files(folder: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let Ok(entries) = fs::read_dir(folder) else {
        return found;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            found.extend(files(&path));
        } else {
            found.push(path);
        }
    }
    found
}

/// Copies a program of the corpus into `folder` and gives its main file.
pub fn copy_program(name: &str, folder: &Path) -> PathBuf {
    let written = program(name);
    let source = written.parent().expect("a program folder");
    for file in files(source) {
        let below = file.strip_prefix(source).expect("below the program");
        fs::copy(&file, folder.join(below)).expect("the program is copied");
    }
    folder.join("main.mote")
}

/// Builds `main` to `output`, which must succeed, and gives the time it took.
#[track_caller]
pub fn build(main: &Path, output: &Path, cache: &Path, extra: &[&str]) -> Duration {
    let output_flag = format!("--output={}", text(output));
    let mut args = vec!["build", text(main), output_flag.as_str()];
    args.extend_from_slice(extra);
    let start = Instant::now();
    let ran = mote(&args, cache);
    let elapsed = start.elapsed();
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    elapsed
}

/// Replaces the first `from` of a file by `to`.
pub fn edit(main: &Path, from: &str, to: &str) {
    let source = fs::read_to_string(main).expect("the file reads");
    assert!(source.contains(from), "{from:?} is in the file");
    fs::write(main, source.replacen(from, to, 1)).expect("the file is written");
}

/// The main file of a program of `tests/programs`.
pub fn program(name: &str) -> PathBuf {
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

/// An empty folder for the files one test makes.
pub fn scratch(test: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&folder);
    fs::create_dir_all(&folder).expect("the folder is made");
    folder
}

/// What a process did.
#[derive(Debug, PartialEq, Eq)]
pub struct Ran {
    pub stdout: String,
    pub stderr: String,
    pub status: Option<i32>,
}

impl Ran {
    pub fn of(output: &Output) -> Ran {
        Ran {
            stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            status: output.status.code(),
        }
    }
}

/// `mote` with the arguments, using `cache` as its cache folder.
pub fn mote(args: &[&str], cache: &Path) -> Ran {
    mote_in(args, cache, None)
}

/// `mote` run in a folder.
pub fn mote_in(args: &[&str], cache: &Path, folder: Option<&Path>) -> Ran {
    let mut command = Command::new(env!("CARGO_BIN_EXE_mote"));
    command.args(args).env("MOTE_CACHE_DIR", cache);
    if let Some(folder) = folder {
        command.current_dir(folder);
    }
    Ran::of(&command.output().expect("the mote binary starts"))
}

/// A path as the command line takes it.
pub fn text(path: &Path) -> &str {
    path.to_str().expect("a path of text")
}

/// The program run by `mote run`, which compiles it in memory.
pub fn jit(name: &str, cache: &Path) -> Ran {
    mote(&["run", text(&program(name))], cache)
}

/// Builds the program `name` for the host and gives the file.
#[track_caller]
pub fn build_native(name: &str, folder: &Path, cache: &Path) -> PathBuf {
    let output = folder.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
    let built = mote(
        &[
            "build",
            text(&program(name)),
            &format!("--output={}", text(&output)),
        ],
        cache,
    );
    assert_eq!(built.status, Some(0), "{name}: {}", built.stderr);
    assert_eq!(built.stdout, "", "{name}");
    assert!(output.is_file(), "{name}: no file at {}", output.display());
    output
}

/// Runs a built program.
pub fn run_file(path: &Path) -> Ran {
    Ran::of(&Command::new(path).output().expect("the program starts"))
}

/// Builds the program `name` as a Wasm module and gives the file.
#[track_caller]
pub fn build_wasm(name: &str, folder: &Path, cache: &Path) -> PathBuf {
    let output = folder.join(format!("{name}.wasm"));
    let built = mote(
        &[
            "build",
            text(&program(name)),
            "--target=wasm32-wasi",
            &format!("--output={}", text(&output)),
        ],
        cache,
    );
    assert_eq!(built.status, Some(0), "{name}: {}", built.stderr);
    assert_eq!(built.stdout, "", "{name}");
    output
}

/// Runs a Wasm module under wasmtime.
#[track_caller]
pub fn run_wasm(path: &Path) -> Ran {
    let output = Command::new("wasmtime")
        .arg("run")
        .arg(path)
        .output()
        .expect("wasmtime is installed and on the search path");
    Ran::of(&output)
}
