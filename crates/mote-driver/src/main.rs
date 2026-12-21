//! Entry point of the `mote` command.

mod build;
mod pipeline;
mod run;

use std::process::ExitCode;

fn main() -> ExitCode {
    let target = mote_codegen_cranelift::host_target().map_or("unknown", |t| t.spec().triple);
    mote_base::install_ice_hook(env!("CARGO_PKG_VERSION"), target);
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("run") => run::command(&args[1..]),
        Some("build") => build::command(&args[1..]),
        _ => {
            eprintln!("usage: mote run <file.mote> | mote build <file.mote> [-o <output>]");
            ExitCode::from(3)
        }
    }
}
