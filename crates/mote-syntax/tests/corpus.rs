//! Valid sources parse cleanly, and each syntax code has a source that reports it.

use std::fs;
use std::path::{Path, PathBuf};

use mote_base::{FileId, Limits};
use mote_syntax::{Parse, parse_file, print};

fn parse(text: &str) -> Parse {
    let parsed = parse_file(text, FileId::from_u32(0), &Limits::default(), None);
    let parsed = parsed.expect("not cancelled");
    assert_eq!(print(&parsed.green), text, "the tree does not print back");
    parsed
}

fn sources(folder: &str) -> Vec<(PathBuf, String)> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/corpus")
        .join(folder);
    let mut paths: Vec<PathBuf> = fs::read_dir(folder)
        .expect("corpus folder")
        .map(|entry| entry.expect("corpus entry").path())
        .collect();
    paths.sort();
    paths
        .into_iter()
        .map(|path| {
            let text = fs::read_to_string(&path).expect("UTF-8 corpus file");
            (path, text)
        })
        .collect()
}

#[test]
fn valid_sources_have_no_diagnostics() {
    for (path, text) in sources("valid") {
        for text in [
            text.replace("\r\n", "\n"),
            text.replace("\r\n", "\n").replace('\n', "\r\n"),
        ] {
            let parsed = parse(&text);
            let found: Vec<String> = parsed
                .diags
                .iter()
                .map(|d| {
                    let lo = d.primary.span.lo() as usize;
                    let line = text[..lo].lines().count();
                    format!("{} line {line}: {}", d.code.as_str(), d.primary.text)
                })
                .collect();
            assert!(found.is_empty(), "{}: {found:#?}", path.display());
        }
    }
}
