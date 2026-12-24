//! The process-wide string interner.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{BuildHasher, BuildHasherDefault};
use std::num::NonZeroU32;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::{LazyLock, Mutex, OnceLock};

use rustc_hash::FxHasher;

use crate::span::Span;

const SHARD_BITS: u32 = 6;
const SHARDS: usize = 1 << SHARD_BITS;
const FIRST_TABLE: usize = 64;
const FIRST_CHUNK: usize = 1024;
const LEVELS: usize = 24;

/// Handle to an interned string; equality is string equality.
///
/// Symbols have no order of their own, so sorting them by id does not compile:
///
/// ```compile_fail
/// let mut names = vec![mote_base::intern("b"), mote_base::intern("a")];
/// names.sort();
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Symbol(NonZeroU32);

impl Symbol {
    pub fn as_str(self) -> &'static str {
        interner().resolve(self)
    }

    /// Orders two symbols by their text.
    pub fn cmp_str(self, other: Symbol) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// An identifier; equality compares names only.
#[derive(Clone, Copy, Debug)]
pub struct Ident {
    pub name: Symbol,
    pub span: Span,
}

impl PartialEq for Ident {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}

impl Eq for Ident {}

/// Returns the symbol of `text`, adding it on first sight.
pub fn intern(text: &str) -> Symbol {
    interner().intern(text)
}

type Table = Box<[OnceLock<(&'static str, Symbol)>]>;

/// Open-addressed tables of doubling size. Entries are written once, so
/// lookups take no lock.
struct Shard {
    tables: [OnceLock<Table>; LEVELS],
    /// Filled slots of the newest table and its level.
    writer: Mutex<(usize, usize)>,
}

impl Shard {
    fn find(&self, text: &str, hash: usize) -> Option<Symbol> {
        for table in self.tables.iter().map_while(OnceLock::get) {
            let mask = table.len() - 1;
            let mut slot = hash & mask;
            while let Some(&(known, symbol)) = table[slot].get() {
                if known == text {
                    return Some(symbol);
                }
                slot = (slot + 1) & mask;
            }
        }
        None
    }
}

struct Interner {
    shards: [Shard; SHARDS],
    strings: [OnceLock<Box<[OnceLock<&'static str>]>>; LEVELS],
    next: AtomicU32,
}

fn interner() -> &'static Interner {
    static INTERNER: LazyLock<Interner> = LazyLock::new(|| {
        let interner = Interner {
            shards: std::array::from_fn(|_| Shard {
                tables: std::array::from_fn(|_| OnceLock::new()),
                writer: Mutex::new((0, 0)),
            }),
            strings: std::array::from_fn(|_| OnceLock::new()),
            next: AtomicU32::new(0),
        };
        for text in sym::TEXTS {
            interner.intern(text);
        }
        interner
    });
    &INTERNER
}

/// Chunk and offset of a string index.
fn locate(index: usize) -> (usize, usize) {
    let chunk = (index / FIRST_CHUNK + 1).ilog2() as usize;
    (chunk, index - FIRST_CHUNK * ((1 << chunk) - 1))
}

impl Interner {
    fn intern(&self, text: &str) -> Symbol {
        let hash = BuildHasherDefault::<FxHasher>::default().hash_one(text);
        let shard = &self.shards[(hash >> (u64::BITS - SHARD_BITS)) as usize];
        let hash = hash as usize;
        if let Some(symbol) = shard.find(text, hash) {
            return symbol;
        }
        let mut writer = shard.writer.lock().unwrap_or_else(|e| e.into_inner());
        // Another thread may have added it before the lock was taken.
        if let Some(symbol) = shard.find(text, hash) {
            return symbol;
        }
        let (mut used, mut level) = *writer;
        if used * 2 >= FIRST_TABLE << level {
            (used, level) = (0, level + 1);
        }
        let table = shard.tables[level]
            .get_or_init(|| (0..FIRST_TABLE << level).map(|_| OnceLock::new()).collect());
        let stored: &'static str = Box::leak(text.into());
        let symbol = self.store(stored);
        let mask = table.len() - 1;
        let mut slot = hash & mask;
        while table[slot].set((stored, symbol)).is_err() {
            slot = (slot + 1) & mask;
        }
        *writer = (used + 1, level);
        symbol
    }

    fn store(&self, text: &'static str) -> Symbol {
        let index = self.next.fetch_add(1, Relaxed);
        let (chunk, offset) = locate(index as usize);
        let slots = self.strings[chunk]
            .get_or_init(|| (0..FIRST_CHUNK << chunk).map(|_| OnceLock::new()).collect());
        slots[offset]
            .set(text)
            .expect("a string index is handed out once");
        Symbol(NonZeroU32::MIN.saturating_add(index))
    }

    fn resolve(&self, symbol: Symbol) -> &'static str {
        let (chunk, offset) = locate(symbol.0.get() as usize - 1);
        self.strings[chunk]
            .get()
            .and_then(|slots| slots[offset].get())
            .expect("a symbol exists only after its string is stored")
    }
}

macro_rules! symbols {
    ($($name:ident = $text:literal,)*) => {
        /// Symbols interned before any other, in a fixed order.
        pub mod sym {
            use super::Symbol;
            use std::num::NonZeroU32;

            pub(super) const TEXTS: &[&str] = &[$($text),*];

            #[allow(non_camel_case_types, dead_code, clippy::upper_case_acronyms)]
            enum Index { $($name),* }

            $(pub const $name: Symbol =
                Symbol(NonZeroU32::MIN.saturating_add(Index::$name as u32));)*

            /// Every pre-interned symbol.
            pub const ALL: &[Symbol] = &[$($name),*];
        }
    };
}

symbols! {
    AS = "as", BREAK = "break", CLASS = "class", COMPTIME = "comptime",
    CONST = "const", CONTINUE = "continue", DYN = "dyn", ELSE = "else",
    ENUM = "enum", EXTEND = "extend", EXTERN = "extern", FALSE = "false",
    FN = "fn", FOR = "for", IF = "if", IMPORT = "import", IN = "in",
    INCLUDE = "include", LET = "let", LOOP = "loop", MATCH = "match",
    MOVE = "move", NOSUSPEND = "nosuspend", NULL = "null", PUB = "pub",
    RETURN = "return", SCOPE = "scope", SELF_VALUE = "self", SELF_TYPE = "Self",
    SPAWN = "spawn", STATIC = "static", STRUCT = "struct", SUPER = "super",
    TRAIT = "trait", TRUE = "true", TYPE = "type", UNSAFE = "unsafe",
    VAR = "var", WHERE = "where", WHILE = "while", WITH = "with",
    DYNAMIC = "dynamic", SYSTEM = "system", HOST = "host", PKG = "pkg",
    UNDERSCORE = "_",

    ASSERT_ELIDED = "assert_elided", AUTO = "auto", BENCH = "bench",
    BITFIELD = "bitfield", BITS = "bits",
    BLOCKING = "blocking", CPU_DISPATCH = "cpu_dispatch", DEFAULT_ATTR = "default",
    DEPRECATED = "deprecated", DERIVE = "derive", DISPLAY_ATTR = "display",
    DOC_HIDDEN = "doc_hidden", EXPORT_NAME = "export_name",
    GLOBAL_ALLOCATOR = "global_allocator", HOST_ASYNC = "host_async",
    INLINE = "inline", INTRINSIC = "intrinsic", LANG = "lang",
    LINK_NAME = "link_name", LITERAL_SUFFIX = "literal_suffix", META = "meta",
    MOVE_ONLY = "move_only", MUST_USE = "must_use", NO_DYN = "no_dyn",
    NO_PRELUDE = "no_prelude", OS_ERROR = "os_error", REALTIME = "realtime",
    REPR = "repr", SAFE = "safe", SINCE = "since", SYMVER = "symver",
    TEST = "test", THREAD_LOCAL = "thread_local", TRACK_CALLER = "track_caller",
    UNSTABLE = "unstable", VARIADIC = "variadic", WHEN = "when",
    ALLOW = "allow", WARN = "warn", DENY = "deny", FORBID = "forbid",

    NULL_TYPE = "Null", NEVER = "Never", BOOL = "Bool", INT = "Int",
    FLOAT = "Float", INT8 = "Int8", INT16 = "Int16", INT32 = "Int32",
    INT64 = "Int64", UINT8 = "UInt8", UINT16 = "UInt16", UINT32 = "UInt32",
    UINT64 = "UInt64", INT128 = "Int128", UINT128 = "UInt128",
    ISIZE = "ISize", USIZE = "USize", FLOAT32 = "Float32",
    FLOAT64 = "Float64", CHAR = "Char", STRING = "String",
    STR_SLICE = "StrSlice", OPTION = "Option", SOME = "Some", NONE = "None",
    RESULT = "Result", OK = "Ok", ERR = "Err", LIST = "List", MAP = "Map",
    SET = "Set", SLICE = "Slice", MUT_SLICE = "MutSlice", BOX = "Box",
    WEAK = "Weak", RANGE = "Range", RANGE_INCLUSIVE = "RangeInclusive",
    ORDERING = "Ordering", BYTES = "Bytes", ANY_ERROR = "AnyError",

    EQ = "Eq", ORD = "Ord", TOTAL_ORD = "TotalOrd", HASH = "Hash",
    CLONE = "Clone", DEFAULT = "Default", DEBUG = "Debug", DISPLAY = "Display",
    TO_STRING = "ToString", FROM = "From", INTO = "Into", TRY_FROM = "TryFrom",
    FROM_STR = "FromStr", ITER = "Iter", INTO_ITER = "IntoIter",
    ITER_EXT = "IterExt", FROM_ITER = "FromIter", EXTEND_TRAIT = "Extend",
    DROP_TRAIT = "Drop", CLOSE = "Close", SEND = "Send", COPYABLE = "Copyable",
    ERROR = "Error",

    PRINT = "print", PRINTLN = "println", EPRINT = "eprint",
    EPRINTLN = "eprintln", FAULT = "fault", ASSERT = "assert",
    ASSERT_EQ = "assert_eq", ASSERT_NE = "assert_ne",
    DEBUG_ASSERT = "debug_assert", UNREACHABLE = "unreachable", TODO = "todo",
    FAIL = "fail", MIN = "min", MAX = "max", CLAMP = "clamp", DROP = "drop",
    DBG = "dbg",
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn well_known_symbols_match_interning() {
        for (symbol, text) in sym::ALL.iter().zip(sym::TEXTS) {
            assert_eq!(intern(text), *symbol, "{text}");
            assert_eq!(symbol.as_str(), *text);
        }
    }

    #[test]
    fn threads_agree_on_symbols() {
        let work = || {
            (0..20_000)
                .map(|i| intern(&format!("name{i}")))
                .collect::<Vec<_>>()
        };
        let handles: Vec<_> = (0..16).map(|_| std::thread::spawn(work)).collect();
        let first = work();
        for handle in handles {
            assert_eq!(handle.join().unwrap(), first);
        }
        assert_eq!(first[137].as_str(), "name137");
        let stored = interner().next.load(Relaxed);
        work();
        assert_eq!(intern("name0"), first[0]);
        assert!(interner().next.load(Relaxed) <= stored + 100);
    }
}
