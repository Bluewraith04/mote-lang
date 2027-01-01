//! `mote run`: compiles a program and runs it, in memory for the host and
//! under a runner for another target.

use std::path::{Path, PathBuf};
use std::process::Command;

use mote_base::{Code, Diag, Target};
use mote_codegen_cranelift::{Opt, compile_with};

use crate::args::CompileFlags;
use crate::build::wasm_module;
use crate::cache::Cache;
use crate::command::{FAILED, prepare};
use crate::output::{Output, render_diag};
use crate::pipeline::{at_root, entry, place};

pub fn command(flags: &CompileFlags, out: &mut Output<'_>) -> u8 {
    let cache = Cache::open();
    let prepared = match prepare(flags, out, &cache, Opt::Debug, flags.tests.is_none()) {
        Ok(prepared) => prepared,
        Err(status) => return status,
    };
    let analysis = &prepared.analysis;
    let Some(module) = &analysis.module else {
        return FAILED;
    };
    if flags.target == Target::Wasm32Wasi {
        let bytes = match wasm_module(module, analysis, prepared.settings.render) {
            Ok(bytes) => bytes,
            Err(rendered) => {
                out.diagnostics(&rendered);
                out.finish();
                return FAILED;
            }
        };
        return run_wasm(&bytes, flags, &prepared, out);
    }
    let timer = mote_base::trace::span("pass", "JIT compile");
    let program = match compile_with(module, prepared.opt, &|loc| place(&analysis.sources, loc)) {
        Ok(program) => program,
        Err(errors) => {
            for error in errors {
                let at = at_root(analysis, |span| error.diag(span), prepared.settings.render);
                out.diagnostics(&at);
            }
            out.finish();
            return FAILED;
        }
    };
    drop(timer);
    out.finish();
    match program.run(entry(module)) {
        Ok(()) => 0,
        Err(error) => {
            out.error_text(&format!("{error}\n"));
            FAILED
        }
    }
}

/// The first `wasmtime` on the search path.
fn find_runner() -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    let suffixes: &[&str] = if cfg!(windows) {
        &[".exe", ".cmd", ""]
    } else {
        &[""]
    };
    std::env::split_paths(&path)
        .flat_map(|dir| {
            suffixes
                .iter()
                .map(move |s| dir.join(format!("wasmtime{s}")))
        })
        .find(|candidate| candidate.is_file())
}

fn run_wasm(
    bytes: &[u8],
    flags: &CompileFlags,
    prepared: &crate::command::Prepared<'_>,
    out: &mut Output<'_>,
) -> u8 {
    let analysis = &prepared.analysis;
    let Some(runner) = find_runner() else {
        let rendered = render_diag(
            Diag::error(Code::E8611, "no runner for wasm32-wasi")
                .primary(
                    mote_base::Span::new(analysis.root_file, 0, 0),
                    "the program is run from here",
                )
                .rule("a program for another target runs under the runner of that target")
                .help("install wasmtime and put it on the search path"),
            &analysis.sources,
            prepared.settings.render,
        );
        out.diagnostics(&rendered);
        out.finish();
        return FAILED;
    };
    let file = std::env::temp_dir().join(format!(
        "mote-run-{}-{}.wasm",
        std::process::id(),
        flags
            .file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("program")
    ));
    if let Err(error) = std::fs::write(&file, bytes) {
        out.error_text(&format!("cannot write `{}`: {error}\n", file.display()));
        return FAILED;
    }
    out.detail(&format!(
        "running: {} run {}",
        runner.display(),
        file.display()
    ));
    out.finish();
    let mut command = Command::new(&runner);
    command.arg("run");
    // A module sees no variable of the host that is not passed on.
    if std::env::var_os("MOTE_HASH_SEED").is_some() {
        command.args(["--env", "MOTE_HASH_SEED"]);
    }
    let status = command.arg(&file).status();
    remove(&file);
    match status {
        Ok(status) => status.code().map_or(FAILED, |code| code as u8),
        Err(error) => {
            out.error_text(&format!("cannot start `{}`: {error}\n", runner.display()));
            FAILED
        }
    }
}

fn remove(file: &Path) {
    let _ = std::fs::remove_file(file);
}
