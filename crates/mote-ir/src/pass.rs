//! Passes over functions, and the checks that run between them.

use mote_base::{Code, Diag, Span};

use crate::ir::{Function, Level};
use crate::verify::{VerifyError, verify};

/// What a pass says about itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PassInfo {
    pub name: &'static str,
    /// The level a function must be at.
    pub input: Level,
    /// The level the function is at afterwards.
    pub output: Level,
}

/// A rewrite of one function that takes a verified function and gives one.
pub trait Pass {
    fn info(&self) -> PassInfo;
    fn run(&self, f: &mut Function);
}

/// Why a pass could not be run or left a function that does not verify.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PassError {
    WrongLevel {
        pass: &'static str,
        function: String,
        expected: Level,
        found: Level,
    },
    Invalid {
        /// The pass that ran last, or `lowering`.
        after: &'static str,
        errors: Vec<VerifyError>,
    },
}

impl PassError {
    /// The internal error this stands for, placed at `at`.
    pub fn diag(&self, at: Span) -> Diag {
        match self {
            PassError::WrongLevel {
                pass,
                function,
                expected,
                found,
            } => Diag::error(
                Code::E9061,
                format!("the pass `{pass}` ran on `{function}` at {found}, not {expected}"),
            )
            .primary(at, "the function is lowered here")
            .rule("a pass runs only on functions of its input level")
            .help("report a compiler bug with the source file and the message"),
            PassError::Invalid { after, errors } => {
                let first = errors.first();
                let function = first.map_or("?", |e| e.function.as_str());
                let detail = first.map_or(String::new(), |e| format!(": {e}"));
                Diag::error(
                    Code::E9060,
                    format!("the IR of `{function}` is invalid after `{after}`{detail}"),
                )
                .primary(at, "the function is lowered here")
                .rule("the IR of a function verifies after lowering and after every pass")
                .help("report a compiler bug with the source file and the message")
            }
        }
    }
}

/// Verifies a function, naming the pass that ran last.
pub fn check(f: &Function, after: &'static str) -> Result<(), PassError> {
    let errors = verify(f);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(PassError::Invalid { after, errors })
    }
}

/// Runs the passes in order, verifying the function after each.
///
/// `observe` sees the function after every pass.
pub fn run_pipeline(
    passes: &[&dyn Pass],
    f: &mut Function,
    mut observe: impl FnMut(&'static str, &Function),
) -> Result<(), PassError> {
    for pass in passes {
        let info = pass.info();
        if f.level != info.input {
            return Err(PassError::WrongLevel {
                pass: info.name,
                function: f.name.clone(),
                expected: info.input,
                found: f.level,
            });
        }
        pass.run(f);
        f.level = info.output;
        check(f, info.name)?;
        observe(info.name, f);
    }
    Ok(())
}
