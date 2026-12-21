//! The just-in-time code generator: machine-ready IR becomes native code in
//! the memory of the running process.

mod error;
mod jit;
mod object;
mod opt;
mod rtobj;
pub mod runtime;
mod translate;

pub use error::{CodegenError, RunError};
pub use jit::{Program, compile, compile_with, host_target};
pub use object::{
    BuildTarget, ObjectFormat, check_module, compile_object, data_object, function_object,
    runtime_object,
};
pub use opt::Opt;
