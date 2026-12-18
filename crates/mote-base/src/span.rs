//! Byte ranges in source files and the table of generated code.

use std::sync::Mutex;

use crate::intern::Symbol;
use crate::source::FileId;

/// Expansion a span comes from; `USER` is code as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExpnId(pub u32);

impl ExpnId {
    pub const USER: ExpnId = ExpnId(0);
}

/// Half-open byte range `[lo, hi)` of a file's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Span {
    pub file: FileId,
    lo: u32,
    hi: u32,
    pub expn: ExpnId,
}

/// The span of code with no source; no diagnostic points at it.
pub const DUMMY_SPAN: Span = Span {
    file: FileId::from_u32(u32::MAX),
    lo: 0,
    hi: 0,
    expn: ExpnId::USER,
};

impl Span {
    /// The range between two offsets, in either order.
    pub fn new(file: FileId, lo: u32, hi: u32) -> Span {
        Span {
            file,
            lo: lo.min(hi),
            hi: lo.max(hi),
            expn: ExpnId::USER,
        }
    }

    pub fn with_expn(self, expn: ExpnId) -> Span {
        Span { expn, ..self }
    }

    pub fn lo(self) -> u32 {
        self.lo
    }

    pub fn hi(self) -> u32 {
        self.hi
    }

    /// The smallest span covering both, if they share a file.
    pub fn to(self, other: Span) -> Option<Span> {
        (self.file == other.file).then(|| Span {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
            ..self
        })
    }

    pub fn shrink_to_start(self) -> Span {
        Span {
            hi: self.lo,
            ..self
        }
    }

    pub fn shrink_to_end(self) -> Span {
        Span {
            lo: self.hi,
            ..self
        }
    }

    /// Whether `other` lies inside, if both share a file.
    pub fn contains(self, other: Span) -> Option<bool> {
        (self.file == other.file).then_some(self.lo <= other.lo && other.hi <= self.hi)
    }

    /// Whether the two share a byte, if both share a file.
    pub fn overlaps(self, other: Span) -> Option<bool> {
        (self.file == other.file).then_some(self.lo < other.hi && other.lo < self.hi)
    }

    /// Whether this is an insertion point.
    pub fn is_empty(self) -> bool {
        self.lo == self.hi
    }
}

/// A value with its place in the source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Spanned<T> {
    pub value: T,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpansionKind {
    Derive,
    Comptime,
    Include,
}

/// Where a piece of generated code came from.
#[derive(Clone, Copy, Debug)]
pub struct Expansion {
    pub kind: ExpansionKind,
    pub call_site: Span,
    pub def_site: Span,
    pub name: Symbol,
}

/// Append-only, thread-safe list of expansions.
#[derive(Default)]
pub struct ExpansionTable {
    entries: Mutex<Vec<Expansion>>,
}

impl ExpansionTable {
    /// Adds an entry. Callers add in a fixed order to keep ids reproducible.
    pub fn add(&self, expansion: Expansion) -> ExpnId {
        let mut entries = self.entries.lock().unwrap_or_else(|e| e.into_inner());
        entries.push(expansion);
        ExpnId(entries.len() as u32)
    }

    pub fn get(&self, id: ExpnId) -> Option<Expansion> {
        let entries = self.entries.lock().unwrap_or_else(|e| e.into_inner());
        entries.get((id.0 as usize).checked_sub(1)?).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::sym;

    #[test]
    fn operations_stay_within_one_file() {
        let (a, b) = (FileId::from_u32(0), FileId::from_u32(1));
        let left = Span::new(a, 4, 2);
        let right = Span::new(a, 6, 9);
        assert_eq!(left.to(right), Some(Span::new(a, 2, 9)));
        assert_eq!(left.overlaps(right), Some(false));
        assert_eq!(left.to(Span::new(b, 0, 1)), None);
        assert!(left.shrink_to_end().is_empty());
    }

    #[test]
    fn expansion_ids_start_after_user_code() {
        let table = ExpansionTable::default();
        let span = Span::new(FileId::from_u32(0), 0, 0);
        let id = table.add(Expansion {
            kind: ExpansionKind::Derive,
            call_site: span,
            def_site: span,
            name: sym::DERIVE,
        });
        assert_eq!(id, ExpnId(1));
        assert!(table.get(ExpnId::USER).is_none());
        assert_eq!(table.get(id).map(|e| e.name), Some(sym::DERIVE));
    }
}
