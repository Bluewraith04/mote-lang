//! Entry point of the `mote` command.

use std::process::ExitCode;

fn main() -> ExitCode {
    let target = mote_codegen_cranelift::host_target().map_or("unknown", |t| t.spec().triple);
    mote_base::install_ice_hook(env!("CARGO_PKG_VERSION"), target);
    let args: Vec<String> = std::env::args().skip(1).collect();
    let status = mote_driver::run(&args, &mut std::io::stdout(), &mut std::io::stderr());
    ExitCode::from(status)
}
