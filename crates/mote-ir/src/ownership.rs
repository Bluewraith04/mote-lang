//! The pass that makes ownership explicit.

use crate::ir::{Function, Level};
use crate::pass::{Pass, PassInfo};

/// Moves a function from L0 to L1.
///
/// Lowering writes the `drop` and `close` calls, and no value is reference
/// counted; the pass changes only the level.
pub struct InsertOwnership;

impl Pass for InsertOwnership {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "insert_ownership",
            input: Level::L0,
            output: Level::L1,
        }
    }

    fn run(&self, _f: &mut Function) {}
}
