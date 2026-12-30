//! The intermediate representation between the typed tree and the code
//! generators: data model, verifier, text form and lowering from bodies.

pub mod analysis;
pub mod builder;
pub mod cleanup;
pub mod fault;
pub mod interp;
pub mod ir;
pub mod layouts;
pub mod lints;
pub mod lower;
pub mod mangle;
pub mod mem2reg;
pub mod module;
pub mod mono;
pub mod ownership;
pub mod pass;
pub mod queries;
pub mod text;
pub mod verify;

pub use ir::*;
pub use module::Module;
