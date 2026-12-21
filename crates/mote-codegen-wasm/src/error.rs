//! What can go wrong while compiling a module to Wasm.

use std::fmt;

use mote_base::{Code, Diag, Span};
use mote_ir::pass::PassError;

/// A failure of the Wasm code generator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WasmError {
    /// The IR given to the code generator does not verify.
    Invalid(PassError),
    /// The IR is lowered for a pointer width other than 32 bits.
    Target { function: String, pointer_bits: u8 },
    /// A function uses something the Wasm back end has no form for.
    Unsupported { function: String, what: String },
    /// Two globals share a symbol but not their contents.
    GlobalClash { symbol: String },
    /// The function the module starts in is not in the module.
    NoEntry { name: String },
    /// The module made does not pass the Wasm validator.
    Validation { message: String },
}

impl WasmError {
    fn code(&self) -> Code {
        match self {
            WasmError::Invalid(_) => Code::E9060,
            WasmError::Target { .. } => Code::E7005,
            WasmError::Unsupported { .. } => Code::E8775,
            WasmError::GlobalClash { .. }
            | WasmError::NoEntry { .. }
            | WasmError::Validation { .. } => Code::E9110,
        }
    }

    fn message(&self) -> String {
        match self {
            WasmError::Invalid(PassError::Invalid { errors, .. }) => {
                let first = errors.first().map(|e| e.to_string()).unwrap_or_default();
                format!("the IR given to the code generator is invalid: {first}")
            }
            WasmError::Invalid(PassError::WrongLevel {
                function, found, ..
            }) => format!("`{function}` is at {found} when it reaches the code generator"),
            WasmError::Target {
                function,
                pointer_bits,
            } => format!("`{function}` is lowered for {pointer_bits} bit pointers, not 32"),
            WasmError::Unsupported { function, what } => {
                format!("`{function}` uses {what}, which the Wasm back end does not support")
            }
            WasmError::GlobalClash { symbol } => {
                format!("two globals named `{symbol}` hold different bytes")
            }
            WasmError::NoEntry { name } => format!("the module has no function `{name}`"),
            WasmError::Validation { message } => {
                format!("the module made does not validate: {message}")
            }
        }
    }

    /// The diagnostic for this error, placed at `at`.
    pub fn diag(&self, at: Span) -> Diag {
        let (rule, help) = match self {
            WasmError::Invalid(_) => (
                "the IR given to the code generator verifies",
                "report a compiler bug with the source file and the message",
            ),
            WasmError::Target { .. } => (
                "a Wasm module is made from IR lowered for 32 bit pointers",
                "report a compiler bug with the source file and the message",
            ),
            WasmError::Unsupported { .. } => (
                "a construct of the language that this compiler does not implement is an error",
                "write the program without the construct named in the message",
            ),
            WasmError::GlobalClash { .. }
            | WasmError::NoEntry { .. }
            | WasmError::Validation { .. } => (
                "every module the code generator makes passes the Wasm validator",
                "report a compiler bug with the source file and the message",
            ),
        };
        Diag::error(self.code(), self.message())
            .primary(at, "the program is compiled here")
            .rule(rule)
            .help(help)
    }
}

impl fmt::Display for WasmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for WasmError {}
