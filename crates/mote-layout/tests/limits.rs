//! Types at and past the largest size of a target.

mod support;

use std::fs;
use std::path::Path;

use mote_base::Target;
use mote_layout::max_size;
use support::Package;

const NARROW: Target = Target::Wasm32Freestanding;
const WIDE: Target = Target::X86_64LinuxGnu;

/// `T0` of two bytes and `T1` to `Tn`, each holding two of the one before.
fn doubling(count: u32) -> String {
    let mut source = "struct T0(UInt8, UInt8)\n".to_string();
    for at in 1..=count {
        let before = at - 1;
        source.push_str(&format!("struct T{at}(T{before}, T{before})\n"));
    }
    source
}

#[test]
fn the_limit_is_half_the_address_space() {
    assert_eq!(max_size(NARROW.spec()), (1 << 31) - 1);
    assert_eq!(max_size(WIDE.spec()), (1 << 63) - 1);
}

#[test]
fn a_type_past_the_limit_is_reported_once() {
    let package = Package::new(&doubling(64));
    for (target, last) in [(NARROW, 29), (WIDE, 61)] {
        assert_eq!(
            package.layout(&format!("T{last}"), target).size,
            2u64 << last
        );
        // The first type too large, and one that holds it.
        for name in [last + 1, 64].map(|n| format!("T{n}")) {
            assert!(package.find(&name, target).is_none());
            let reports = package.layout_reports(&name, target);
            let expected = format!("`T{}` is too large for {}", last + 1, target.spec().triple);
            assert_eq!(reports, [("E7107".to_string(), expected)], "{name}");
        }
    }
}

#[test]
fn an_enum_counts_its_tag() {
    let source = format!(
        "{}enum Fits {{ One(T29), Two }}\n\
         struct Most(T29, T28, T27, T26, T25, T24, T23)\n\
         enum Over {{ One(Most, T22, T21, T20, T19, T18, T17, T16), Two(T29, T29) }}\n",
        doubling(29)
    );
    let package = Package::new(&source);
    assert_eq!(package.errors(), Vec::<String>::new());
    assert!(package.find("Fits", NARROW).is_some());
    assert!(package.find("Over", NARROW).is_none());
    assert!(package.find("Over", WIDE).is_some());
}

/// The sample of the explanation under `header`.
fn sample(header: &str) -> String {
    let page = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/errors/E7107.txt");
    let page = fs::read_to_string(page).expect("the explanation");
    page.lines()
        .skip_while(|line| *line != header)
        .skip(1)
        .take_while(|line| line.is_empty() || line.starts_with(' '))
        .map(|line| format!("{}\n", line.trim_start()))
        .collect()
}

/// The codes reported for the last struct of a sample on wasm32.
fn codes(header: &str, last: &str) -> Vec<String> {
    let package = Package::new(&sample(header));
    assert_eq!(package.errors(), Vec::<String>::new());
    let reports = package.layout_reports(last, NARROW);
    reports.into_iter().map(|(code, _)| code).collect()
}

#[test]
fn the_explanation_behaves_as_it_says() {
    assert_eq!(codes("WRONG", "G"), ["E7107"]);
    assert_eq!(codes("RIGHT", "B"), Vec::<String>::new());
}
