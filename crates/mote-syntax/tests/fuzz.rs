//! Damaged sources print back, and re-parsing an edit equals parsing anew.

use std::collections::HashMap;

use mote_base::{FileId, Limits};
use mote_syntax::ast::AstNode;
use mote_syntax::{Edit, Parse, Strategy, parse_file, print, reparse};

const TOUR: &str = include_str!("corpus/valid/tour.mt");

/// Pieces that edits insert.
const PIECES: &[&str] = &[
    "", "a", "B", "x1", " ", "\n", "0", "7", "\"", "'", "`", "{", "}", "(", ")", "[", "]", "<",
    ">", "|", "+", "-", "*", "/", ".", "..", ",", ";", ":", "=", "=>", "->", "?", "!", "@", "@@",
    "#", "$", "//", "///", "//!", "/*", "*/", "f\"", "r#\"", "\\", "\r", "é", "\u{feff}", "fn ",
    "let ", "var ", "if ", "else", "match ", "for ", "in ", "pub ", "struct ", "type ", "extend ",
    "trait ", "import ", "include ", "where ", "as ", "move ", "self", "dyn ",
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

    fn boundary(&mut self, text: &str) -> usize {
        let mut at = self.below(text.len() + 1);
        while !text.is_char_boundary(at) {
            at -= 1;
        }
        at
    }

    /// An edit that removes a few bytes and inserts a piece.
    fn edit(&mut self, text: &str) -> (usize, usize, &'static str) {
        let start = self.boundary(text);
        let mut end = (start + [0, 0, 0, 1, 1, 2, 9][self.below(7)]).min(text.len());
        while !text.is_char_boundary(end) {
            end += 1;
        }
        (start, end, PIECES[self.below(PIECES.len())])
    }
}

fn parse(text: &str) -> Parse {
    let parsed = parse_file(text, FileId::from_u32(0), &Limits::default(), None).unwrap();
    assert_eq!(print(&parsed.green), text);
    parsed
}

/// A broken tree still has a root file and covers the whole text.
fn walk(parsed: &Parse) {
    let root = parsed.syntax();
    let file = mote_syntax::ast::SourceFile::cast_root(&root);
    assert_eq!(file.syntax(), &root);
    let mut at = 0;
    for node in root.descendants() {
        assert!(node.text_range().start <= node.text_range().end);
        at = at.max(node.text_range().end);
    }
    assert_eq!(at, parsed.text_len);
}

fn check(old: &Parse, start: usize, end: usize, insert: &str) -> (Parse, Strategy) {
    let text = print(&old.green);
    let new_text = format!("{}{insert}{}", &text[..start], &text[end..]);
    let edit = Edit {
        start: start as u32,
        end: end as u32,
        insert,
    };
    let (patched, strategy) = reparse(old, edit, FileId::from_u32(0), &Limits::default());
    let fresh = parse(&new_text);
    let context = || format!("{strategy:?} at {start}..{end} insert {insert:?} in\n{text}");
    assert_eq!(print(&patched.green), new_text, "{}", context());
    assert!(patched.green == fresh.green, "trees differ: {}", context());
    assert_eq!(patched.diags, fresh.diags, "{}", context());
    assert_eq!(patched.text_len, fresh.text_len);
    (patched, strategy)
}

#[test]
fn every_prefix_parses() {
    for (at, _) in TOUR.char_indices() {
        parse(&TOUR[..at]);
        parse(&TOUR[at..]);
    }
}

#[test]
fn damaged_sources_print_back() {
    let mut random = Random(0x9E37_79B9);
    for _ in 0..3000 {
        let mut text = TOUR.to_string();
        for _ in 0..=random.below(8) {
            let (start, end, piece) = random.edit(&text);
            text.replace_range(start..end, piece);
        }
        walk(&parse(&text));
    }
}

#[test]
fn random_bytes_print_back() {
    let mut random = Random(7);
    for _ in 0..3000 {
        let text: String = (0..random.below(60))
            .map(|_| PIECES[random.below(PIECES.len())])
            .collect();
        walk(&parse(&text));
    }
}

#[test]
fn reparse_equals_parse() {
    let mut random = Random(0x1234_5678);
    let mut used: HashMap<&str, usize> = HashMap::new();
    let valid = TOUR.replace("\r\n", "\n");
    for round in 0..2000 {
        // Mostly edits of a clean file, sometimes a chain of them.
        let mut parsed = parse(&valid);
        for _ in 0..if round % 4 == 0 { 6 } else { 1 } {
            let text = print(&parsed.green);
            let (start, end, piece) = random.edit(&text);
            let (next, strategy) = check(&parsed, start, end, piece);
            *used
                .entry(match strategy {
                    Strategy::Token => "token",
                    Strategy::Block => "block",
                    Strategy::Full => "full",
                })
                .or_default() += 1;
            parsed = next;
        }
    }
    assert!(used["token"] > 100 && used["block"] > 100, "{used:?}");
}
