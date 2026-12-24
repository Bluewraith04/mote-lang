//! `mote check`: reports the errors of a program without building it.

use mote_base::Target;
use mote_codegen_cranelift::Opt;

use crate::args::CompileFlags;
use crate::cache::Cache;
use crate::command::{FAILED, prepare, settings};
use crate::output::Output;
use crate::pipeline::analyze;

pub fn command(flags: &CompileFlags, out: &mut Output<'_>) -> u8 {
    let cache = Cache::open();
    if flags.all_targets {
        return every_target(flags, out, &cache);
    }
    match prepare(flags, out, &cache, Opt::Debug, false) {
        Ok(_) => {
            out.finish();
            0
        }
        Err(status) => status,
    }
}

/// Checks the package for each target, printing what several targets report
/// alike once.
fn every_target(flags: &CompileFlags, out: &mut Output<'_>, cache: &Cache) -> u8 {
    let mut printed = Vec::new();
    let mut status = 0;
    for target in Target::ALL {
        let mut settings = settings(flags, out, cache, Opt::Debug);
        settings.target = target;
        let (rendered, failed) = match analyze(&flags.file, &settings) {
            Ok(analysis) => (analysis.rendered, analysis.module.is_none()),
            Err(rendered) => (rendered, true),
        };
        if failed {
            status = FAILED;
        }
        if rendered.is_empty() || printed.contains(&rendered.json) {
            continue;
        }
        if !out.json() {
            out.error_text(&format!("for the target {}:\n", target.spec().triple));
        }
        out.diagnostics(&rendered);
        printed.push(rendered.json);
    }
    out.finish();
    status
}
