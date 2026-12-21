//! The just-in-time code generator: machine-ready IR becomes native code in
//! the memory of the running process.

mod error;
mod jit;
pub mod runtime;
mod translate;

pub use error::{CodegenError, RunError};
pub use jit::{Program, compile, host_target};
