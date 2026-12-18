//! Time taken on large inputs. Run with `--release -- --ignored --nocapture`.

use std::time::Instant;

use mote_base::{FileId, Limits};
use mote_syntax::{Edit, lex, parse_file, reparse};

const TOUR: &str = include_str!("corpus/valid/tour.mt");

#[test]
#[ignore = "a measurement"]
fn large_file() {
    // The file attributes and doc lines at the top appear once.
    let items = &TOUR[TOUR.find("\nimport").expect("an import")..];
    let text = items.repeat((1 << 20) / items.len() + 1);
    let limits = Limits::default();
    let file = FileId::from_u32(0);

    let start = Instant::now();
    let tokens = lex(&text).kinds.len();
    println!("lex     {:?} for {tokens} tokens", start.elapsed());

    let start = Instant::now();
    let parsed = parse_file(&text, file, &limits, None).expect("not cancelled");
    println!("parse   {:?} for {} bytes", start.elapsed(), text.len());
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags[0]);

    let at = (text.len() / 2 + text[text.len() / 2..].find("total").expect("a name")) as u32;
    let edit = Edit {
        start: at,
        end: at + 1,
        insert: "s",
    };
    let start = Instant::now();
    let (_, strategy) = reparse(&parsed, edit, file, &limits);
    println!("reparse {:?} by {strategy:?}", start.elapsed());
}
