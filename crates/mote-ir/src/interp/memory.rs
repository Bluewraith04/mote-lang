//! The bytes compile time code works on: blocks of bytes that remember which
//! of them hold pointers.

use std::collections::BTreeMap;

/// An allocation and a byte in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ptr {
    pub alloc: u64,
    pub offset: u64,
}

/// Bytes, with the pointers stored in them by the offset of their first byte.
#[derive(Clone, Debug, Default)]
pub struct Blob {
    pub bytes: Vec<u8>,
    pub ptrs: BTreeMap<u64, Ptr>,
    /// The widest pointer stored, in bytes.
    pub width: u64,
}

impl Blob {
    pub fn zeroed(size: u64) -> Blob {
        Blob {
            bytes: vec![0; size as usize],
            ptrs: BTreeMap::new(),
            width: 0,
        }
    }

    /// Whether `size` bytes at `offset` are inside.
    pub fn holds(&self, offset: u64, size: u64) -> bool {
        offset
            .checked_add(size)
            .is_some_and(|end| end <= self.bytes.len() as u64)
    }

    /// The little endian integer of `size` bytes at `offset`, which is inside.
    pub fn int(&self, offset: u64, size: u64) -> u128 {
        let mut word = [0; 16];
        let at = offset as usize;
        word[..size as usize].copy_from_slice(&self.bytes[at..at + size as usize]);
        u128::from_le_bytes(word)
    }

    pub fn set_int(&mut self, offset: u64, size: u64, value: u128) {
        self.forget(offset, size);
        let at = offset as usize;
        self.bytes[at..at + size as usize].copy_from_slice(&value.to_le_bytes()[..size as usize]);
    }

    /// Stores a pointer in a slot `size` bytes wide. The bytes themselves are
    /// not zero, so a test for null sees it.
    pub fn set_ptr(&mut self, offset: u64, size: u64, ptr: Ptr) {
        self.set_int(offset, size, u128::from(u32::MAX));
        self.ptrs.insert(offset, ptr);
        self.width = self.width.max(size);
    }

    /// Drops the pointers that overlap a range.
    fn forget(&mut self, offset: u64, size: u64) {
        let from = offset.saturating_sub(self.width.saturating_sub(1));
        let gone: Vec<u64> = self
            .ptrs
            .range(from..offset + size)
            .map(|(&at, _)| at)
            .collect();
        for at in gone {
            self.ptrs.remove(&at);
        }
    }

    /// A copy of `size` bytes at `offset`, which is inside.
    pub fn slice(&self, offset: u64, size: u64) -> Blob {
        let at = offset as usize;
        Blob {
            width: self.width,
            bytes: self.bytes[at..at + size as usize].to_vec(),
            ptrs: self
                .ptrs
                .range(offset..offset + size)
                .map(|(&p, &to)| (p - offset, to))
                .collect(),
        }
    }

    pub fn write(&mut self, offset: u64, from: &Blob) {
        let size = from.bytes.len() as u64;
        self.forget(offset, size);
        let at = offset as usize;
        self.bytes[at..at + from.bytes.len()].copy_from_slice(&from.bytes);
        self.width = self.width.max(from.width);
        for (&p, &to) in &from.ptrs {
            self.ptrs.insert(offset + p, to);
        }
    }
}
