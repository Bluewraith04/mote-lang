//! Entry point of the `mote` command.

use std::process::ExitCode;

fn main() -> ExitCode {
    let target = mote_codegen_cranelift::host_target().map_or("unknown", |t| t.spec().triple);
    mote_base::install_ice_hook(env!("CARGO_PKG_VERSION"), target);
    let args: Vec<String> = std::env::args().skip(1).collect();
    // The main thread of some hosts has a small stack.
    let compiler = std::thread::Builder::new()
        .stack_size(mote_base::COMPILER_STACK)
        .spawn(move || mote_driver::run(&args, &mut std::io::stdout(), &mut std::io::stderr()));
    match compiler.map(std::thread::JoinHandle::join) {
        Ok(Ok(status)) => ExitCode::from(status),
        Ok(Err(panic)) => std::panic::resume_unwind(panic),
        Err(error) => {
            eprintln!("error: the compiler did not start: {error}");
            ExitCode::FAILURE
        }
    }
}
