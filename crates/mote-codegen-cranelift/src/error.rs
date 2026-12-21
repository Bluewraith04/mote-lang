//! What can go wrong while compiling or starting a program.

use std::fmt;

use mote_base::{Code, Diag, Span};
use mote_ir::pass::PassError;

/// A failure of the code generator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodegenError {
    /// The IR given to the code generator does not verify.
    Invalid(PassError),
    /// The IR is lowered for a pointer width the host does not have.
    Target { function: String, pointer_bits: u8 },
    /// Cranelift's verifier refused the code made for a function.
    Verifier { function: String, message: String },
    /// Cranelift could not compile a function that verified.
    Compile { function: String, message: String },
    /// Two globals share a symbol but not their contents.
    GlobalClash { symbol: String },
}

impl CodegenError {
    fn code(&self) -> Code {
        match self {
            CodegenError::Invalid(_) => Code::E9060,
            CodegenError::Target { .. } => Code::E7005,
            CodegenError::Verifier { .. } => Code::E9100,
            CodegenError::Compile { .. } | CodegenError::GlobalClash { .. } => Code::E9101,
        }
    }

    fn message(&self) -> String {
        match self {
            CodegenError::Invalid(PassError::Invalid { errors, .. }) => {
                let first = errors.first().map(|e| e.to_string()).unwrap_or_default();
                format!("the IR given to the code generator is invalid: {first}")
            }
            CodegenError::Invalid(PassError::WrongLevel {
                function, found, ..
            }) => {
                format!("`{function}` is at {found} when it reaches the code generator")
            }
            CodegenError::Target {
                function,
                pointer_bits,
            } => format!(
                "`{function}` is lowered for {pointer_bits} bit pointers, which the JIT does not run"
            ),
            CodegenError::Verifier { function, message } => {
                format!("the code made for `{function}` does not verify: {message}")
            }
            CodegenError::Compile { function, message } => {
                format!("`{function}` could not be compiled: {message}")
            }
            CodegenError::GlobalClash { symbol } => {
                format!("two globals named `{symbol}` hold different bytes")
            }
        }
    }

    /// The diagnostic for this error, placed at `at`.
    pub fn diag(&self, at: Span) -> Diag {
        let (rule, help) = match self {
            CodegenError::Invalid(_) => (
                "the IR given to the code generator verifies",
                "report a compiler bug with the source file and the message",
            ),
            CodegenError::Target { .. } => (
                "the JIT runs programs for the host target only",
                "run the program on a machine of the target it is built for",
            ),
            CodegenError::Verifier { .. } => (
                "the code made for every function verifies",
                "report a compiler bug with the source file and the message",
            ),
            CodegenError::Compile { .. } | CodegenError::GlobalClash { .. } => (
                "every function that verifies compiles",
                "report a compiler bug with the source file and the message",
            ),
        };
        Diag::error(self.code(), self.message())
            .primary(at, "the program is compiled here")
            .rule(rule)
            .help(help)
    }
}

impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for CodegenError {}

/// Why a function of a compiled program could not be started.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunError {
    /// The program has no function of this name.
    NoFunction(String),
    /// The function does not take and give what the caller passes.
    Signature { function: String, expected: String },
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RunError::NoFunction(name) => write!(f, "the program has no function `{name}`"),
            RunError::Signature { function, expected } => {
                write!(f, "`{function}` is not a function {expected}")
            }
        }
    }
}

impl std::error::Error for RunError {}
