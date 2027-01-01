//! What `check`, `build` and `run` do before they part ways.

use mote_codegen_cranelift::Opt;
use mote_types::config::Profile;

use crate::args::{CompileFlags, Format};
use crate::cache::Cache;
use crate::output::Output;
use crate::pipeline::{Analysis, Settings, analyze, check_main, ir_text};

/// The exit status of a command that found an error.
pub(crate) const FAILED: u8 = 1;

/// The exit status of a command line that is not understood.
pub(crate) const USAGE: u8 = 3;

/// A package that is checked and lowered, with what it was lowered for.
pub(crate) struct Prepared<'c> {
    pub analysis: Analysis,
    pub settings: Settings<'c>,
    pub opt: Opt,
}

/// What the flags of a command ask of the compiler.
pub(crate) fn settings<'c>(
    flags: &CompileFlags,
    out: &Output<'_>,
    cache: &'c Cache,
    default_opt: Opt,
) -> Settings<'c> {
    Settings {
        target: flags.target,
        profile: match flags.opt.unwrap_or(default_opt) {
            Opt::Debug => Profile::Debug,
            Opt::Speed => Profile::Speed,
            Opt::Size => Profile::Size,
        },
        check_unsafe: flags.check_unsafe,
        detect_leaks: flags.detect_leaks || flags.tests.is_some(),
        deny_leaks: flags.deny_leaks && flags.tests.is_none(),
        leak_json: out.global.format == Format::Json,
        std_internals: flags.std_internals,
        tests: flags.tests.clone(),
        levels: flags.levels.clone(),
        deny_warnings: flags.deny_warnings,
        error_limit: flags.error_limit,
        comptime_steps: flags.comptime_steps,
        jobs: out.global.jobs,
        cache: flags.db_cache.then_some(cache),
        render: out.render_options(),
    }
}

/// Checks and lowers the package of a command, and prints what it found.
///
/// The `Err` is the exit status of a command that cannot go on.
pub(crate) fn prepare<'c>(
    flags: &CompileFlags,
    out: &mut Output<'_>,
    cache: &'c Cache,
    default_opt: Opt,
    need_main: bool,
) -> Result<Prepared<'c>, u8> {
    let settings = settings(flags, out, cache, default_opt);
    let analysis = match analyze(&flags.file, &settings) {
        Ok(analysis) => analysis,
        Err(rendered) => {
            out.diagnostics(&rendered);
            out.finish();
            return Err(FAILED);
        }
    };
    out.diagnostics(&analysis.rendered);
    for note in cache.take_notes() {
        out.detail(&note);
    }
    if analysis.module.is_none() {
        out.finish();
        return Err(FAILED);
    }
    if analysis.cached {
        out.detail("the lowered program was read from the cache");
    }
    if let Some(level) = flags.emit_ir {
        out.data(&ir_text(&analysis, &settings, level));
    }
    if need_main
        && let Some(module) = &analysis.module
        && let Err(rendered) = check_main(module, &analysis, settings.render)
    {
        out.diagnostics(&rendered);
        out.finish();
        return Err(FAILED);
    }
    let opt = flags.opt.unwrap_or(default_opt);
    Ok(Prepared {
        analysis,
        settings,
        opt,
    })
}
