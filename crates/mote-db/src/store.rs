//! A directory of results kept between runs, found by the fingerprint of
//! what they were made from.
//!
//! An entry is written to a temporary name and renamed, so a reader sees all
//! of it or none. Its header holds a checksum of its bytes: an entry that
//! fails the check is removed and read as missing.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use mote_base::{Fingerprint, StableHasher};

const MAGIC: &[u8; 8] = b"MOTESTOR";

/// The bytes before the payload: magic, length and checksum.
const HEADER: usize = 8 + 8 + 16;

/// What reading an entry found.
#[derive(Debug, PartialEq, Eq)]
pub enum Lookup {
    Hit(Vec<u8>),
    Missing,
    /// The entry was damaged and has been removed.
    Corrupt,
}

/// A directory of entries, grouped by kind.
#[derive(Clone, Debug)]
pub struct Store {
    root: PathBuf,
}

fn checksum(bytes: &[u8]) -> u128 {
    let mut hasher = StableHasher::new();
    hasher.write_bytes(bytes);
    hasher.finish().0
}

impl Store {
    pub fn open(root: impl Into<PathBuf>) -> Store {
        Store { root: root.into() }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn path(&self, kind: &str, key: Fingerprint) -> PathBuf {
        let name = format!("{:032x}", key.0);
        self.root.join(kind).join(&name[..2]).join(&name[2..])
    }

    pub fn get(&self, kind: &str, key: Fingerprint) -> Lookup {
        let path = self.path(kind, key);
        let bytes = match fs::read(&path) {
            Ok(bytes) => bytes,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Lookup::Missing,
            Err(_) => return Lookup::Corrupt,
        };
        let payload = bytes.get(HEADER..).filter(|payload| {
            bytes.starts_with(MAGIC)
                && bytes[8..16] == (payload.len() as u64).to_le_bytes()
                && bytes[16..HEADER] == checksum(payload).to_le_bytes()
        });
        match payload {
            Some(payload) => Lookup::Hit(payload.to_vec()),
            None => {
                let _ = fs::remove_file(&path);
                Lookup::Corrupt
            }
        }
    }

    /// Writes an entry, replacing one of the same key.
    pub fn put(&self, kind: &str, key: Fingerprint, payload: &[u8]) -> io::Result<()> {
        let path = self.path(kind, key);
        if let Some(folder) = path.parent() {
            fs::create_dir_all(folder)?;
        }
        let mut bytes = Vec::with_capacity(HEADER + payload.len());
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&checksum(payload).to_le_bytes());
        bytes.extend_from_slice(payload);
        let temporary = path.with_extension(format!("tmp{}", std::process::id()));
        fs::write(&temporary, &bytes)?;
        fs::rename(&temporary, &path).inspect_err(|_| {
            let _ = fs::remove_file(&temporary);
        })
    }

    /// Removes one entry.
    pub fn remove(&self, kind: &str, key: Fingerprint) -> io::Result<()> {
        match fs::remove_file(self.path(kind, key)) {
            Err(error) if error.kind() != io::ErrorKind::NotFound => Err(error),
            _ => Ok(()),
        }
    }

    /// Removes every entry.
    pub fn clear(&self) -> io::Result<()> {
        match fs::remove_dir_all(&self.root) {
            Err(error) if error.kind() != io::ErrorKind::NotFound => Err(error),
            _ => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder(name: &str) -> PathBuf {
        let folder = std::env::temp_dir().join(format!("mote-store-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&folder);
        folder
    }

    #[test]
    fn an_entry_reads_back_and_a_missing_one_is_missing() {
        let store = Store::open(folder("roundtrip"));
        let key = Fingerprint(7);
        assert_eq!(store.get("obj", key), Lookup::Missing);
        store.put("obj", key, b"bytes").unwrap();
        assert_eq!(store.get("obj", key), Lookup::Hit(b"bytes".to_vec()));
        assert_eq!(store.get("other", key), Lookup::Missing);
        store.clear().unwrap();
        assert_eq!(store.get("obj", key), Lookup::Missing);
    }

    #[test]
    fn a_damaged_entry_is_corrupt_once_and_then_missing() {
        let store = Store::open(folder("corrupt"));
        let key = Fingerprint(9);
        store.put("obj", key, b"payload").unwrap();
        let path = store.path("obj", key);
        let mut bytes = fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&path, bytes).unwrap();
        assert_eq!(store.get("obj", key), Lookup::Corrupt);
        assert_eq!(store.get("obj", key), Lookup::Missing);
        fs::write(&path, b"short").unwrap();
        assert_eq!(store.get("obj", key), Lookup::Corrupt);
        store.clear().unwrap();
    }

    #[test]
    fn equal_input_writes_equal_bytes() {
        let (a, b) = (Store::open(folder("a")), Store::open(folder("b")));
        a.put("obj", Fingerprint(1), b"same").unwrap();
        b.put("obj", Fingerprint(1), b"same").unwrap();
        let read = |s: &Store| fs::read(s.path("obj", Fingerprint(1))).unwrap();
        assert_eq!(read(&a), read(&b));
        a.clear().unwrap();
        b.clear().unwrap();
    }
}
