//! Entry point of the `mote` command.

use std::process::ExitCode;

fn main() -> ExitCode {
    eprintln!("mote: no commands are available");
    ExitCode::from(3)
}
