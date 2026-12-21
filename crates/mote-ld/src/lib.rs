//! The linker: object files go in, one runnable image comes out.
//!
//! It reads COFF objects and writes a PE executable, and reads ELF objects
//! and writes a static ELF executable, both for x86_64. The image is a pure
//! function of the inputs and their order.

mod coff;
mod elf;
mod elf_image;
mod layout;
mod object;
mod pe;

use std::fmt;

use mote_base::{Code, Diag, Span};

/// The kind of image to write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flavor {
    /// COFF objects in, a PE executable out.
    Pe,
    /// ELF objects in, an ELF executable out.
    Elf,
}

/// One object file.
#[derive(Clone, Debug)]
pub struct Input {
    /// The name the object is called in messages.
    pub name: String,
    pub bytes: Vec<u8>,
}

/// What to link.
#[derive(Clone, Debug)]
pub struct Plan {
    pub flavor: Flavor,
    /// The symbol the image starts at.
    pub entry: String,
    /// The objects, in the order that sets the layout of the image.
    pub inputs: Vec<Input>,
}

/// Why a link failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkError {
    /// An input is not an object the linker takes.
    Input { name: String, message: String },
    /// No object defines a symbol that a kept section uses.
    Undefined { symbol: String, object: String },
    /// Two objects define one symbol.
    Duplicate { symbol: String },
    /// The entry symbol is not defined by an object.
    NoEntry { symbol: String },
    /// A relocation does not reach its symbol.
    Range {
        object: String,
        section: String,
        distance: i64,
    },
    /// A kind of memory needs a larger alignment than a page.
    Align { align: u64 },
}

impl LinkError {
    /// The code of the diagnostic for this error.
    pub fn code(&self) -> Code {
        match self {
            LinkError::Input { .. } => Code::E7350,
            _ => Code::E9050,
        }
    }

    /// The diagnostic for this error, placed at `at`.
    pub fn diag(&self, at: Span) -> Diag {
        let (rule, help) = match self {
            LinkError::Input { .. } => (
                "every input of the linker is an object file of the target",
                "check that the file exists and was made for the target of the build",
            ),
            _ => (
                "every symbol the program uses is defined once",
                "report a compiler bug with the source file and the message",
            ),
        };
        Diag::error(self.code(), self.to_string())
            .primary(at, "the program is linked here")
            .rule(rule)
            .help(help)
    }
}

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LinkError::Input { name, message } => {
                write!(f, "cannot read the object `{name}`: {message}")
            }
            LinkError::Undefined { symbol, object } => {
                write!(f, "the symbol `{symbol}` used by `{object}` is not defined")
            }
            LinkError::Duplicate { symbol } => {
                write!(f, "the symbol `{symbol}` is defined more than once")
            }
            LinkError::NoEntry { symbol } => {
                write!(f, "the entry symbol `{symbol}` is not defined")
            }
            LinkError::Range {
                object,
                section,
                distance,
            } => write!(
                f,
                "a reference in the section `{section}` of `{object}` spans {distance} bytes, which does not fit 32 bits"
            ),
            LinkError::Align { align } => {
                write!(
                    f,
                    "a section needs an alignment of {align} bytes, more than a page"
                )
            }
        }
    }
}

impl std::error::Error for LinkError {}

/// Links the inputs of a plan into one image.
pub fn link(plan: &Plan) -> Result<Vec<u8>, LinkError> {
    let mut objects = Vec::with_capacity(plan.inputs.len());
    for input in &plan.inputs {
        let object = match plan.flavor {
            Flavor::Pe => coff::read(&input.name, &input.bytes),
            Flavor::Elf => elf::read(&input.name, &input.bytes),
        }
        .map_err(|message| LinkError::Input {
            name: input.name.clone(),
            message,
        })?;
        objects.push(object);
    }
    match plan.flavor {
        Flavor::Pe => pe::write(objects, &plan.entry),
        Flavor::Elf => elf_image::write(objects, &plan.entry),
    }
}
