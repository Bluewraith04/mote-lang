//! Every syntax code has a source that reports it, and only it.

use mote_base::{FileId, Limits};
use mote_syntax::{parse_file, print};

const CASES: &[(&str, &str)] = &[
    ("E0002", "fn f() {}\n\u{feff}"),
    ("E0003", "fn f() {}\r"),
    ("E0004", "fn f() {}\u{1}"),
    ("E0005", "fn cafe\u{301}() {}"),
    ("E0010", "fn f() {} /* open"),
    ("E0011", "fn f() {\n    /// nothing\n    g()\n}"),
    ("E0021", "import a.type"),
    ("E0031", "const X: f32 = 1f32"),
    ("E0040", "const X: Char = 'ab'"),
    ("E0041", r#"const X: String = "\q""#),
    ("E0042", "const X: String = \"\"\"\n  a\n    \"\"\""),
    ("E0043", "const X: Bytes = b\"é\""),
    ("E0045", "const X: String = \"open\n"),
    ("E0046", r#"const X: String = f"{a:{b:2}}""#),
    ("E0100", "fn f() {}\nfn g( $ ) {}"),
    ("E0100", "nosuspend fn f() {}"),
    ("E0100", "trait T { nosuspend fn f() }"),
    ("E0101", "1 + 2"),
    ("E0102", "fn f() { g(a }"),
    ("E0103", "fn f() { g(a b) }"),
    ("E0104", "fn f() { g(a] }"),
    ("E0110", "fn f(a: 1) {}"),
    ("E0111", "fn f() { let = 1 }"),
    ("E0112", "fn f() { let a = }"),
    ("E0120", "import std.*"),
    ("E0130", "fn f() { if x == Point { x: 1 } {} }"),
    ("E0131", "fn f() { if a { b: 1 } }"),
    ("E0200", "fn f() { a b }"),
    ("E0210", "fn f() { a < b < c }"),
    ("E0220", "fn f() { g(|.A | .B| 1) }"),
    ("E0230", "fn f() { let a = 1 + var b }"),
    ("E0240", "fn f(a: ()) {}"),
    ("E0250", "fn f() {}\n@@late"),
    ("E0252", "trait T { pub fn f() }"),
    ("E0253", "unsafe unsafe fn f() {}"),
    ("E0254", "fn f(a: Int, self) {}"),
    ("E0255", "fn f()"),
    ("E0260", "fn f() { t.0u8 }"),
    ("E0261", "fn f() { @likely x = 1 }"),
    ("E0262", "fn f() { a..b..c }"),
    ("E0263", "enum E { small }"),
    ("E0270", "fn f() { if a || let b = c {} }"),
    ("E0271", "fn f() { g(a: 1, 2) }"),
    ("W0020", "fn p\u{430}y() {}"),
    ("W0021", "const X: Int = 007"),
    ("W0030", "fn f() { a < b > (c) }"),
    ("W0040", "fn f() {\n    a\n    -b\n}"),
];

fn codes(text: &str) -> Vec<&'static str> {
    let parsed = parse_file(text, FileId::from_u32(0), &Limits::default(), None).unwrap();
    assert_eq!(print(&parsed.green), text);
    parsed.diags.iter().map(|d| d.code.as_str()).collect()
}

#[test]
fn each_code_has_a_source() {
    let wrong: Vec<String> = CASES
        .iter()
        .filter_map(|&(code, text)| {
            let found = codes(text);
            (found != [code]).then(|| format!("{code}: {text:?} reported {found:?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn f_strings_nest_sixteen_deep() {
    let nest = |depth| {
        format!(
            "const X: String = {}f\"\"{}",
            "f\"{".repeat(depth),
            "}\"".repeat(depth)
        )
    };
    assert!(codes(&nest(15)).is_empty());
    assert_eq!(codes(&nest(16)), ["E0044"]);
}

#[test]
fn deep_nesting_is_one_error() {
    for (open, close) in [("(", ")"), ("[", "]"), ("{", "}"), ("-", "")] {
        let text = format!(
            "fn f() {{ {}1{} }}",
            open.repeat(100_000),
            close.repeat(100_000)
        );
        assert_eq!(codes(&text), ["E9010"], "{open}");
    }
}

#[test]
fn a_missing_brace_does_not_swallow_the_next_item() {
    let text = "fn f() {\n    g()\n\nfn h() {}\n";
    let parsed = parse_file(text, FileId::from_u32(0), &Limits::default(), None).unwrap();
    let items = mote_syntax::ast::SourceFile::cast_root(&parsed.syntax()).items();
    assert_eq!(items.count(), 2);
    assert_eq!(codes(text), ["E0102"]);
}
