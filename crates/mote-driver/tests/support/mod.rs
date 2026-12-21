//! What the tests of the commands share.

#![allow(dead_code)] // Each test file uses part of it.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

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
