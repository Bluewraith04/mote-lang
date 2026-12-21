//! The text form of a function, for tests and dumps.
//!
//! It is line oriented and ASCII. Printing then parsing gives the same
//! function when its ids are in program order, which finished functions have.

mod names;
mod parse;
mod print;

pub use parse::{ParseError, parse_function, parse_module};
pub use print::{print_function, print_module};
