//! Cases that are generated: limits, and file names one disk cannot hold.

mod support;

use mote_db::Limits;

fn codes(files: &[(String, String)], limits: Limits) -> Vec<String> {
    let found = support::check_with(files, limits);
    found.into_iter().map(|(_, _, code)| code).collect()
}

fn main_file(text: String) -> Vec<(String, String)> {
    vec![("main.mote".to_string(), text)]
}

/// A chain of operators is parsed without recursion and checked with it.
fn sum(terms: usize) -> Vec<(String, String)> {
    let sum = vec!["1"; terms].join(" + ");
    main_file(format!("fn main() {{\n    let total = {sum}\n}}\n"))
}

#[test]
fn deep_expressions_are_an_error() {
    assert_eq!(codes(&sum(400), Limits::default()), [""; 0]);
    assert_eq!(codes(&sum(600), Limits::default()), ["E2551"]);
}

#[test]
fn large_pattern_matrices_are_an_error() {
    let text =
        "fn main() {\n    match 1 {\n        1 => {}\n        2 => {}\n        _ => {}\n    }\n}\n";
    let small = Limits {
        pattern_cells: 8,
        ..Limits::default()
    };
    assert_eq!(
        codes(&main_file(text.to_string()), Limits::default()),
        [""; 0]
    );
    assert_eq!(codes(&main_file(text.to_string()), small), ["E2553"]);
}

#[test]
fn module_names_differ_by_more_than_case() {
    let files: Vec<(String, String)> = ["main", "shape", "Shape"]
        .iter()
        .map(|name| (format!("{name}.mote"), String::new()))
        .collect();
    let found = codes(&files, Limits::default());
    assert!(found.contains(&"E1012".to_string()), "{found:?}");
}

#[test]
fn bodies_with_too_many_variables_are_an_error() {
    let text = "fn main() {\n    let a = 1\n    let b = 2\n    let c = 3\n}\n";
    let small = Limits {
        inference_vars: 2,
        ..Limits::default()
    };
    assert_eq!(
        codes(&main_file(text.to_string()), Limits::default()),
        [""; 0]
    );
    assert_eq!(codes(&main_file(text.to_string()), small), ["E2552"]);
}

fn embedding(written: &str, bytes: &[u8], limits: Limits) -> Vec<String> {
    let files = main_file(format!("fn main() {{\n    let found = {written}\n}}\n"));
    let found = support::check_embedding(&files, &[("data.bin", bytes)], limits);
    found.into_iter().map(|(_, _, code)| code).collect()
}

#[test]
fn an_embedded_text_is_utf_8() {
    let text = "@embed_str(\"data.bin\")";
    assert_eq!(embedding(text, b"hello", Limits::default()), [""; 0]);
    assert_eq!(embedding(text, &[0xff, 0xfe], Limits::default()), ["E6072"]);
}

#[test]
fn an_embedded_file_is_bounded() {
    let small = Limits {
        comptime_memory: 1 << 12,
        ..Limits::default()
    };
    let text = "@embed_str(\"data.bin\")";
    assert_eq!(embedding(text, &[b'a'; 1 << 13], small), ["E6006"]);
}

#[test]
fn a_generator_that_does_not_finish_is_an_error() {
    let text = "@derive(Debug)\nstruct Point {\n    x: Int,\n}\n\nfn main() {}\n";
    let small = Limits {
        comptime_steps: 10,
        ..Limits::default()
    };
    assert_eq!(
        codes(&main_file(text.to_string()), Limits::default()),
        [""; 0]
    );
    assert_eq!(codes(&main_file(text.to_string()), small), ["E6090"]);
}
