//! The cache of results kept between runs: the lowered module of a package
//! and the object of each function.
//!
//! A cache is a directory named after the compiler version and the format of
//! its entries. Removing it costs time and changes no result.

use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};

use mote_base::{Fingerprint, StableHasher};
use mote_db::store::{Lookup, Store};
use mote_types::DeriveStore;

/// Changes when what is stored changes meaning.
const FORMAT: u32 = 2;

/// A clone shares the entries and the notes.
#[derive(Clone)]
pub struct Cache {
    store: Store,
    notes: Arc<Mutex<Vec<String>>>,
}

/// `std` is part of every program, and is hashed once.
fn std_fingerprint() -> Fingerprint {
    static HASHED: OnceLock<Fingerprint> = OnceLock::new();
    *HASHED.get_or_init(|| {
        let mut hasher = StableHasher::new();
        for (_, text) in mote_types::STD_SOURCES {
            hasher.write_bytes(text.as_bytes());
        }
        hasher.finish()
    })
}

/// Builds the key of an entry from the parts it was made from.
pub struct KeyBuilder(StableHasher);

impl KeyBuilder {
    pub fn new(kind: &str) -> KeyBuilder {
        let mut hasher = StableHasher::new();
        hasher.write_bytes(kind.as_bytes());
        hasher.write_u32(FORMAT);
        hasher.write_bytes(env!("CARGO_PKG_VERSION").as_bytes());
        hasher.write_bytes(&std_fingerprint().0.to_le_bytes());
        KeyBuilder(hasher)
    }

    pub fn bytes(mut self, bytes: &[u8]) -> KeyBuilder {
        self.0.write_bytes(bytes);
        self
    }

    pub fn text(self, text: &str) -> KeyBuilder {
        self.bytes(text.as_bytes())
    }

    pub fn finish(self) -> Fingerprint {
        self.0.finish()
    }
}

impl Cache {
    /// The cache in `MOTE_CACHE_DIR`, or in `target/mote` of the current folder.
    pub fn open() -> Cache {
        let root = std::env::var_os("MOTE_CACHE_DIR")
            .map_or_else(|| PathBuf::from("target").join("mote"), PathBuf::from);
        let folder = format!("{}-{FORMAT}", env!("CARGO_PKG_VERSION"));
        Cache {
            store: Store::open(root.join(folder)),
            notes: Arc::default(),
        }
    }

    fn note(&self, text: String) {
        if let Ok(mut notes) = self.notes.lock() {
            notes.push(text);
        }
    }

    /// The entry of `kind` under `key`; a damaged entry is a note and a miss.
    pub fn get(&self, kind: &str, key: Fingerprint) -> Option<Vec<u8>> {
        match self.store.get(kind, key) {
            Lookup::Hit(bytes) => Some(bytes),
            Lookup::Missing => None,
            Lookup::Corrupt => {
                self.note(format!("a damaged {kind} entry was removed"));
                None
            }
        }
    }

    /// Writes an entry; a failed write is a note.
    pub fn put(&self, kind: &str, key: Fingerprint, bytes: &[u8]) {
        if let Err(error) = self.store.put(kind, key, bytes) {
            self.note(format!("a {kind} entry was not written: {error}"));
        }
    }

    /// An entry that decoded to nothing is as good as damaged.
    pub fn reject(&self, kind: &str, key: Fingerprint) {
        self.note(format!("a {kind} entry that does not decode was replaced"));
        let _ = self.store.remove(kind, key);
    }

    /// The notes since the last call, as the lines of warning W8020.
    pub fn take_notes(&self) -> Vec<String> {
        let notes = self
            .notes
            .lock()
            .map(|mut n| std::mem::take(&mut *n))
            .unwrap_or_default();
        notes
            .into_iter()
            .map(|note| format!("warning[W8020]: persisted cache entry ignored: {note}"))
            .collect()
    }
}

impl DeriveStore for Cache {
    fn load(&self, made_from: &[u8]) -> Option<Vec<u8>> {
        self.get(
            "derive",
            KeyBuilder::new("derive").bytes(made_from).finish(),
        )
    }

    fn save(&self, made_from: &[u8], output: &[u8]) {
        let key = KeyBuilder::new("derive").bytes(made_from).finish();
        self.put("derive", key, output);
    }

    fn discard(&self, made_from: &[u8]) {
        let key = KeyBuilder::new("derive").bytes(made_from).finish();
        self.reject("derive", key);
    }
}
