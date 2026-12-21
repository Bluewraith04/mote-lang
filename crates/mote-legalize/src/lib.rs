//! Rewrites IR into the form a code generator takes: no aggregate values,
//! memory aggregates passed and returned by address, blocks in emission
//! order.
//!
//! The passes run in the order `lower_aggregates`, `lower_abi`, `finalize`.
//! No function suspends and no vector value exists, so no pass lowers
//! suspension or vectors; the verifier refuses both at level L2.

mod abi;
mod aggregates;
mod emit;
mod finalize;
mod queries;

pub use abi::LowerAbi;
pub use aggregates::LowerAggregates;
pub use finalize::Finalize;
pub use queries::{LegalizedIr, legalize, legalized_ir};
