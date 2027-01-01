//! The `mote` command: its command line, and one function per command.

mod args;
mod build;
mod cache;
mod check;
mod command;
mod fmt;
mod output;
mod pipeline;
mod run;

use std::io::Write;

use mote_base::RenderOptions;

use crate::args::{Command, Global, parse};
use crate::command::USAGE;
use crate::output::Output;

pub use crate::args::UsageError;

/// Runs the command the arguments name, and gives its exit status.
///
/// `args` are the arguments after the program name. Diagnostics and
/// records go to `out` and `err` as the flags choose.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    run_as(args, out, err, false)
}

/// `run` for a package that may use what `std` declares `pub(pkg)`, as the
/// tests of `std` do.
pub fn run_with_std_internals(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    run_as(args, out, err, true)
}

fn run_as(args: &[String], out: &mut dyn Write, err: &mut dyn Write, std_internals: bool) -> u8 {
    let mut invocation = match parse(args) {
        Ok(invocation) => invocation,
        Err(error) => {
            let _ = err.write_all(error.render(RenderOptions::default()).as_bytes());
            let _ = writeln!(
                err,
                "usage: mote [FLAGS] COMMAND [FLAGS] FILE (see `mote help`)"
            );
            return USAGE;
        }
    };
    if let Command::Check(flags)
    | Command::Build(flags)
    | Command::Run(flags)
    | Command::Test(flags) = &mut invocation.command
    {
        flags.std_internals = std_internals;
    }
    if invocation.global.time_passes {
        mote_base::trace::enable(true);
    }
    let mut output = Output::new(invocation.global, out, err);
    match invocation.command {
        Command::Help(topic) => match args::help(topic.as_deref()) {
            Ok(text) => {
                output.data(&text);
                0
            }
            Err(topic) => {
                output.error_text(&args::unknown_topic(&topic).render(RenderOptions::default()));
                USAGE
            }
        },
        Command::Version => {
            let host = mote_codegen_cranelift::host_target().map_or("unknown", |t| t.spec().triple);
            output.data(&format!("mote {} ({host})\n", env!("CARGO_PKG_VERSION")));
            0
        }
        Command::Check(flags) => check::command(&flags, &mut output),
        Command::Build(flags) => build::command(&flags, &mut output),
        Command::Run(flags) | Command::Test(flags) => run::command(&flags, &mut output),
        Command::Fmt(flags) => fmt::command(&flags, &mut output),
    }
}

/// The flags every command takes, as the command line gave them.
pub fn global_of(args: &[String]) -> Option<Global> {
    parse(args).ok().map(|i| i.global)
}
