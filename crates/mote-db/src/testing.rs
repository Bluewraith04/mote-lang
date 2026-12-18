//! A database over in-memory files that tells which queries ran.

use std::sync::Arc;

use mote_base::{FileId, NormPath};

use crate::cx::Cx;
use crate::db::{Db, DbOptions};
use crate::events::EventKind;
use crate::query::Durability;

/// A database that records events and computes every green memo again.
pub struct TestDb {
    pub db: Db,
}

impl Default for TestDb {
    fn default() -> Self {
        Self::new()
    }
}

impl TestDb {
    pub fn new() -> TestDb {
        TestDb::with_options(DbOptions {
            verify_one_in: 1,
            record_events: true,
            ..DbOptions::default()
        })
    }

    pub fn with_options(options: DbOptions) -> TestDb {
        TestDb {
            db: Db::new(options),
        }
    }

    pub fn set_file(&mut self, path: &str, text: &str) -> FileId {
        self.db.write(|w| {
            let file = w.file_id(NormPath::new(path));
            w.set_file_text(file, Arc::from(text), Durability::Low);
            file
        })
    }

    /// Reads at the current revision.
    pub fn run<T>(&self, body: impl FnOnce(&Cx<'_>) -> T) -> T {
        self.db.run(body).expect("nothing cancels a test read")
    }

    /// The queries computed at the current revision, as `name(key)`.
    pub fn ran(&self) -> Vec<String> {
        let revision = self.db.revision();
        let events = self.db.events().into_iter();
        events
            .filter(|e| e.revision == revision)
            .filter(|e| matches!(e.kind, EventKind::Computed { .. }))
            .map(|e| format!("{}({})", e.query, e.key))
            .collect()
    }

    fn has_run(&self, name: &str) -> bool {
        self.ran().iter().any(|ran| {
            ran == name
                || ran
                    .strip_prefix(name)
                    .is_some_and(|rest| rest.starts_with('('))
        })
    }

    /// Each name is a query or a `query(key)`.
    #[track_caller]
    pub fn assert_ran(&self, names: &[&str]) {
        for name in names {
            assert!(self.has_run(name), "{name} did not run: {:?}", self.ran());
        }
    }

    #[track_caller]
    pub fn assert_not_ran(&self, names: &[&str]) {
        for name in names {
            assert!(!self.has_run(name), "{name} ran: {:?}", self.ran());
        }
    }
}
