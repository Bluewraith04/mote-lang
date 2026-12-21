//! `mote check`: reports the errors of a program without building it.

use crate::args::CompileFlags;
use crate::cache::Cache;
use crate::command::prepare;
use crate::output::Output;
use mote_codegen_cranelift::Opt;

pub fn command(flags: &CompileFlags, out: &mut Output<'_>) -> u8 {
    let cache = Cache::open();
    match prepare(flags, out, &cache, Opt::Debug, false) {
        Ok(_) => {
            out.finish();
            0
        }
        Err(status) => status,
    }
}
