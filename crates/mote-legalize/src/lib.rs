//! Rewrites IR into the form a code generator takes: no aggregate values,
//! memory aggregates passed by address, blocks in emission order.
//!
//! The IR has no calls that suspend and no vector types, so no pass handles
//! them.

mod abi;
mod aggregates;
mod emit;
mod finalize;
mod queries;

pub use abi::LowerAbi;
pub use aggregates::LowerAggregates;
pub use finalize::Finalize;
pub use queries::{LegalizedIr, legalize, legalized_ir};
