//! Formatting keeps the meaning of every source and settles in one step.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use mote_base::{FileId, Limits, Severity};
use mote_fmt::{Error, Options, format};
use mote_syntax::{SyntaxKind, parse_file};

const TOUR: &str = include_str!("../../mote-syntax/tests/corpus/valid/tour.mt");

/// Every source under the standard library and the test folders.
fn corpus() -> Vec<(PathBuf, String)> {
    fn walk(dir: &Path, out: &mut Vec<(PathBuf, String)>) {
        for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "mote" || e == "mt") {
                let text = std::fs::read_to_string(&path).expect("a readable source");
                out.push((path, text));
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = Vec::new();
    walk(&root.join("std"), &mut out);
    for entry in std::fs::read_dir(root.join("crates"))
        .expect("the crates")
        .flatten()
    {
        walk(&entry.path().join("tests"), &mut out);
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    assert!(out.len() > 50, "the corpus is missing");
    out
}

fn parses(text: &str) -> bool {
    parse_file(text, FileId::from_u32(0), &Limits::default(), None)
        .expect("nothing cancels the parse")
        .diags
        .iter()
        .all(|d| d.severity != Severity::Error)
}

/// The failures of one test, one example of each kind, the shortest first.
#[derive(Default)]
struct Failures(BTreeMap<String, String>);

impl Failures {
    /// Formats `text`, which may hold errors, and notes what goes wrong.
    fn check(&mut self, text: &str) {
        let force = !parses(text);
        let options = Options {
            force,
            ..Options::default()
        };
        let failure = match format(text, FileId::from_u32(0), &options) {
            Ok(once) if !force => match format(&once.text, FileId::from_u32(0), &options) {
                Ok(twice) if twice.text == once.text => return,
                Ok(_) => "the second format differs".to_string(),
                Err(error) => format!("the output is refused: {error:?}"),
            },
            Ok(_) => return,
            Err(Error::Parse(_)) => "a clean text is refused".to_string(),
            Err(Error::Check(failure)) => format!("{failure:?} force={force}"),
        };
        let shortest = self.0.entry(failure).or_insert_with(|| text.to_string());
        if text.len() < shortest.len() {
            *shortest = text.to_string();
        }
    }

    fn done(self) {
        let report: Vec<String> = self
            .0
            .iter()
            .map(|(failure, text)| format!("== {failure}\n{text}"))
            .collect();
        assert!(report.is_empty(), "{}", report.join("\n"));
    }
}

/// The places between the tokens of a text.
fn gaps(text: &str) -> Vec<usize> {
    let parsed = parse_file(text, FileId::from_u32(0), &Limits::default(), None)
        .expect("nothing cancels the parse");
    let mut out: Vec<usize> = parsed
        .syntax()
        .descendants()
        .flat_map(|n| n.children_with_tokens())
        .filter_map(|e| e.into_token())
        .filter(|t| t.kind() != SyntaxKind::MISSING)
        .map(|t| t.text_range().start as usize)
        .collect();
    out.push(text.len());
    out.sort_unstable();
    out.dedup();
    out
}

/// What is put between tokens.
const PLACED: &[&str] = &[
    " /* c */ ",
    " // c\n",
    "\n// c\n",
    "\n",
    "\n\n",
    " ",
    ";",
    ",",
    "\n/// d\n",
    "\n// fmt: off\n",
];

/// Small sources of the forms the tour leaves out.
const FORMS: &str = include_str!("forms.mote");

#[test]
fn every_source_of_the_corpus() {
    let mut failures = Failures::default();
    for (_, text) in corpus() {
        failures.check(&text);
    }
    failures.done();
}

#[test]
fn text_inserted_at_every_gap() {
    let mut failures = Failures::default();
    for source in [TOUR, FORMS] {
        let source = source.replace("\r\n", "\n");
        // Each gap takes one of the pieces, and each piece many gaps.
        for (i, at) in gaps(&source).into_iter().enumerate() {
            {
                let piece = PLACED[i % PLACED.len()];
                let mut text = source.clone();
                text.insert_str(at, piece);
                if parses(&text) {
                    failures.check(&text);
                }
            }
        }
    }
    failures.done();
}

/// Longer names move every break to another place.
#[test]
fn lines_of_every_length() {
    let mut failures = Failures::default();
    for source in [TOUR, FORMS] {
        let parsed = parse_file(source, FileId::from_u32(0), &Limits::default(), None)
            .expect("nothing cancels the parse");
        for length in [2, 5, 9, 14, 20, 27, 35, 48, 70, 101] {
            let text: String = parsed
                .syntax()
                .descendants()
                .flat_map(|n| n.children_with_tokens())
                .filter_map(|e| e.into_token())
                .fold(BTreeMap::new(), |mut all, t| {
                    let lengthen = t.kind() == SyntaxKind::IDENT && t.text().len() < 3;
                    let text = if lengthen {
                        format!("{}{}", t.text(), "q".repeat(length))
                    } else {
                        t.text().to_string()
                    };
                    all.insert(t.text_range().start, text);
                    all
                })
                .into_values()
                .collect();
            failures.check(&text);
        }
    }
    failures.done();
}

/// Pieces that edits insert.
const PIECES: &[&str] = &[
    "", "a", "B", " ", "\n", "0", "\"", "{", "}", "(", ")", "[", "]", "<", ">", "|", "+", "-", "*",
    "/", ".", "..", ",", ";", ":", "=", "=>", "->", "?", "!", "@", "@@", "#", "//", "///", "/*",
    "*/", "f\"", "\"\"\"", "\\", "\r\n", "é", "fn ", "let ", "var ", "if ", "else ", "match ",
    "for ", "in ", "pub ", "struct ", "where ", "as ", "move ", "self", "dyn ", "return ", "&&",
    "||", "??", "?.", "::", "_", "&", "==",
];

/// A repeatable sequence of numbers.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % limit.max(1) as u64) as usize
    }

    /// Removes a few bytes and inserts a piece.
    fn edit(&mut self, text: &mut String) {
        let mut start = self.below(text.len() + 1);
        while !text.is_char_boundary(start) {
            start -= 1;
        }
        let mut end = (start + [0, 0, 0, 1, 1, 2, 9, 40][self.below(8)]).min(text.len());
        while !text.is_char_boundary(end) {
            end += 1;
        }
        text.replace_range(start..end, PIECES[self.below(PIECES.len())]);
    }
}

#[test]
fn edited_sources() {
    let mut failures = Failures::default();
    let mut random = Random(0x9E37_79B9);
    let mut sources: Vec<String> = corpus().into_iter().map(|(_, text)| text).collect();
    sources.retain(|text| text.len() < 4000);
    sources.push(FORMS.to_string());
    for round in 0..600 {
        let source = match round % 3 {
            0 => TOUR,
            1 => FORMS,
            _ => &sources[random.below(sources.len())],
        };
        let mut text = source.to_string();
        for _ in 0..=random.below(4) {
            random.edit(&mut text);
        }
        failures.check(&text);
    }
    failures.done();
}
