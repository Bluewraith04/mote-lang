//! `mote run`: compiles a package into memory and runs its `main`.

use std::path::Path;
use std::process::ExitCode;

use mote_base::{Code, Span};
use mote_codegen_cranelift::{compile, host_target};

use crate::pipeline::{ENTRY, load, lower, place, render_one, unreadable};

/// The exit status of a run that did not start the program.
const FAILED: u8 = 1;

pub fn command(args: &[String]) -> ExitCode {
    let [path] = args else {
        eprintln!("usage: mote run <file.mote>");
        return ExitCode::from(3);
    };
    match run(Path::new(path)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(rendered) => {
            eprint!("{rendered}");
            ExitCode::from(FAILED)
        }
    }
}

/// Compiles the package whose root module is `root` and runs it.
fn run(root: &Path) -> Result<(), String> {
    let Some(target) = host_target() else {
        return Err(unreadable(
            root,
            Code::E7005,
            "the JIT does not run on this machine",
            "the JIT runs programs for the host target only",
            "build the program for a target the JIT runs",
        ));
    };
    let (db, root_file) = load(root)?;
    let at = Span::new(root_file, 0, 0);
    let (module, sources) = db
        .run(|cx| lower(cx, target, at))
        .map_err(|_| "the run was cancelled\n".to_string())??;
    let program = compile(&module, &|loc| place(&sources, loc)).map_err(|errors| {
        errors
            .iter()
            .map(|e| render_one(e.diag(at), &sources))
            .collect::<String>()
    })?;
    program.run(ENTRY).map_err(|error| format!("{error}\n"))
}
