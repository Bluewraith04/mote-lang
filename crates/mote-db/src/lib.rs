//! The incremental query engine that compiler phases run on.
//!
//! A [`Db`] holds inputs and the memoized results of derived queries. A read
//! goes through a [`Cx`], which records what each query read; after a
//! [`Db::write`] only the results whose dependencies changed are computed
//! again.
//!
//! A query body is a function of its key and of what it reads through `&Cx`.
//! It reads no files, clocks, environment variables or global state. A lookup
//! that needs no memo is a plain function that takes `&Cx`.

mod cx;
mod db;
mod derived;
mod events;
mod input;
mod interned;
mod query;
mod runtime;
mod slots;
pub mod store;
pub mod syntax;
pub mod testing;

pub use cx::{Cx, Root};
pub use db::{Db, DbOptions, MemoryUse, QueryStats, Schedule, Snapshot, Writer};
pub use events::{Cause, Event, EventKind};
pub use mote_base::Limits;
pub use query::{Durability, Input, Key, Participant, Query, Recover, Revision, Value};
