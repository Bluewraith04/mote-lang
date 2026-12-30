//! Numeric limits of a session and protection from stack overflow.

use crate::diag::Diag;
use crate::ids::MAX_ITEMS;
use crate::registry::Code;
use crate::span::Span;

/// Every numeric limit; phases read them from here.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// 0 shows every error.
    pub max_errors: usize,
    pub expr_nesting: u32,
    /// Most type variables of one function body.
    pub inference_vars: u32,
    pub instantiation_depth: u32,
    pub solver_depth: u32,
    pub layout_reentry_depth: u32,
    /// Most cells of a pattern matrix an exhaustiveness check looks at.
    pub pattern_cells: u64,
    pub max_file_bytes: u64,
    pub arena_items: u32,
    /// Most bytes of interned data before a database is over its limit.
    pub interner_bytes: u64,
    /// Parsed files whose trees are kept; `None` keeps all.
    pub lru_files: Option<usize>,
    /// Most instructions one compile time evaluation runs.
    pub comptime_steps: u64,
    /// Most bytes one compile time evaluation holds.
    pub comptime_memory: u64,
    /// Most compile time calls inside one another.
    pub comptime_depth: u32,
    /// Most copies of a body a `comptime for` makes.
    pub comptime_unroll: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            max_errors: 100,
            expr_nesting: 512,
            inference_vars: 1_000_000,
            instantiation_depth: 128,
            solver_depth: 128,
            layout_reentry_depth: 64,
            pattern_cells: 4_000_000,
            max_file_bytes: u64::from(u32::MAX),
            arena_items: MAX_ITEMS,
            interner_bytes: 4 << 30,
            lru_files: None,
            comptime_steps: 10_000_000,
            comptime_memory: 256 << 20,
            comptime_depth: 1000,
            comptime_unroll: 10_000,
        }
    }
}

impl Limits {
    pub fn nesting_error(&self, at: Span) -> Diag {
        exceeded(Code::E9010, "expression nesting", self.expr_nesting, at)
            .help("move inner expressions into `let` bindings")
    }

    pub fn instantiation_error(&self, at: Span) -> Diag {
        exceeded(
            Code::E9011,
            "generic instantiation depth",
            self.instantiation_depth,
            at,
        )
        .help("end the recursion at a fixed type")
    }

    pub fn arena_error(&self, at: Span) -> Diag {
        exceeded(Code::E9012, "arena size", self.arena_items, at)
            .help("split the package into smaller packages")
    }
}

fn exceeded(code: Code, name: &str, value: u32, at: Span) -> Diag {
    Diag::error(code, format!("compiler limit exceeded: {name}"))
        .primary(at, format!("the limit is {value}"))
        .rule("the compiler bounds recursion and table sizes")
}

/// The stack of a thread that compiles. It is reserved, and large enough that
/// a fresh segment is rare: one is slow to make and to release.
pub const COMPILER_STACK: usize = 64 << 20;

/// Runs `body` on a fresh stack segment when the current one is nearly used up.
pub fn stack_guard<R>(body: impl FnOnce() -> R) -> R {
    stacker::maybe_grow(128 * 1024, 4 * 1024 * 1024, body)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn depth(left: u32) -> u32 {
        stack_guard(|| match left {
            0 => 0,
            _ => {
                let frame = std::hint::black_box([1u8; 1024]);
                depth(left - 1) + u32::from(frame[0])
            }
        })
    }

    #[test]
    fn deep_recursion_does_not_overflow() {
        assert_eq!(depth(100_000), 100_000);
    }
}
