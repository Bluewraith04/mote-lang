//! Checks a package held in memory.
#![allow(dead_code)] // Each test file uses a part.

use mote_base::{FileId, Level, LintLevels, SourceProvider};
use mote_db::testing::TestDb;
use mote_db::{DbOptions, Limits};
use mote_types::{PackageSources, set_package};

/// A diagnostic as the tests compare it: its file, line and code.
pub type Found = (String, u32, String);

/// Checks the files, the root being `main.mote`, with every lint on.
pub fn check(files: &[(String, String)]) -> Vec<Found> {
    check_with(files, Limits::default())
}

/// [`check`] under other limits.
pub fn check_with(files: &[(String, String)], limits: Limits) -> Vec<Found> {
    check_embedding(files, &[], limits)
}

/// [`check_with`] for a package that embeds these files.
pub fn check_embedding(
    files: &[(String, String)],
    embedded: &[(&str, &[u8])],
    limits: Limits,
) -> Vec<Found> {
    let mut db = TestDb::with_options(DbOptions {
        limits,
        ..DbOptions::default()
    });
    let ids: Vec<FileId> = files
        .iter()
        .map(|(path, text)| db.set_file(&format!("src/{path}"), text))
        .collect();
    let root = files
        .iter()
        .position(|(path, _)| path == "main.mote")
        .expect("a package has a main.mote");
    db.db.write(|writer| {
        set_package(
            writer,
            PackageSources {
                root: ids[root],
                files: ids.clone(),
                prelude: true,
            },
        );
        mote_types::comptime::set_engine(writer, mote_ir::interp::engine);
        for &(path, bytes) in embedded {
            mote_types::comptime::set_embedded_file(writer, path.to_string(), bytes.to_vec());
        }
    });
    let mut levels = LintLevels::default();
    levels
        .set_command_line("pedantic", Level::Warn)
        .expect("a lint group");
    db.run(|cx| {
        let report = mote_types::check(cx, levels.clone(), false);
        let sources = cx.sources();
        let mut found: Vec<Found> = report
            .diagnostics
            .iter()
            .map(|diag| {
                let span = diag.primary.span;
                let path = sources.path(span.file).as_str();
                let path = path.strip_prefix("src/").unwrap_or(path).to_string();
                let index = sources.line_index(span.file);
                let line = index.line_of(mote_base::BytePos(span.lo()));
                (path, line, diag.code.as_str().to_string())
            })
            .collect();
        found.sort();
        found
    })
}

/// The diagnostics that `//~ CODE` comments ask for.
pub fn expected(files: &[(String, String)]) -> Vec<Found> {
    let mut expected = Vec::new();
    for (path, text) in files {
        for (line, content) in text.lines().enumerate() {
            if let Some((_, codes)) = content.split_once("//~") {
                for code in codes.split_whitespace() {
                    expected.push((path.clone(), line as u32 + 1, code.to_string()));
                }
            }
        }
    }
    expected.sort();
    expected
}
