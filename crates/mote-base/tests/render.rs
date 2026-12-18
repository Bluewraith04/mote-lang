//! Exact output of both renderers.

use mote_base::{
    Code, ColorChoice, Diag, DiagSink, NormPath, RenderOptions, Report, SourceMap, Span,
    render_human, render_json_line, render_json_summary,
};

const TEXT: &str = "fn main() {\n\n\n    let n: Int = 0\n    n = \"five\"\n}\n";

fn mismatch() -> (SourceMap, Report) {
    let mut src = SourceMap::new();
    let file = src
        .add_file(NormPath::new("src/main.mote"), TEXT.to_string())
        .unwrap();
    let at = |needle: &str| {
        let lo = TEXT.find(needle).unwrap() as u32;
        Span::new(file, lo, lo + needle.len() as u32)
    };
    let value = at("\"five\"");
    let mut sink = DiagSink::new();
    let _ = Diag::error(Code::E2001, "mismatched types")
        .primary(value, "expected Int, found String")
        .secondary(at("Int"), "expected because of this annotation")
        .rule("an assignment's value must have the target's type")
        .help("convert the text to a number")
        .suggest_machine(
            value.shrink_to_end(),
            "convert with parse",
            ".parse<Int>()?",
        )
        .emit(&mut sink);
    let report = sink.finish(&src, 100, false);
    (src, report)
}

#[test]
fn human_form() {
    let (src, report) = mismatch();
    let expected = r#"error[E2001]: mismatched types
  --> src/main.mote:5:9
   |
 4 |     let n: Int = 0
   |            --- expected because of this annotation
 5 |     n = "five"
   |         ^^^^^^ expected Int, found String
   |
   = note: rule: an assignment's value must have the target's type
   = help: convert the text to a number
   |
 5 |     n = "five".parse<Int>()?
   |               ++++++++++++++
   = explain: mote explain E2001

error: aborting due to 1 error
"#;
    let shown = render_human(&report, &src, RenderOptions::default());
    assert_eq!(shown, expected);
}

#[test]
fn unicode_form_keeps_the_columns() {
    let (src, report) = mismatch();
    let ascii = render_human(&report, &src, RenderOptions::default());
    let options = RenderOptions {
        unicode: true,
        ..RenderOptions::default()
    };
    let unicode = render_human(&report, &src, options);
    let mapped = unicode
        .replace('│', "|")
        .replace("──▶", "-->")
        .replace('━', "^")
        .replace('─', "-");
    assert_eq!(mapped, ascii);
}

#[test]
fn colour_only_adds_escapes() {
    let (src, report) = mismatch();
    let options = RenderOptions {
        color: ColorChoice::Always,
        ..RenderOptions::default()
    };
    let painted = render_human(&report, &src, options);
    let mut plain = painted.clone();
    for code in ["0", "1", "31", "32", "34"] {
        plain = plain.replace(&format!("\x1b[{code}m"), "");
    }
    assert!(painted.contains("\x1b[31m"));
    assert_eq!(plain, render_human(&report, &src, RenderOptions::default()));
}

#[test]
fn json_form() {
    let (src, report) = mismatch();
    let expected = concat!(
        r#"{"schema":"mote-diagnostic/1","kind":"diagnostic","code":"E2001","#,
        r#""severity":"error","lint":null,"promoted":false,"message":"mismatched types","#,
        r#""primary":{"file":"src/main.mote","lo":41,"hi":47,"line":5,"col":9,"#,
        r#""end_line":5,"end_col":15,"label":"expected Int, found String"},"#,
        r#""secondary":[{"file":"src/main.mote","lo":25,"hi":28,"line":4,"col":12,"#,
        r#""end_line":4,"end_col":15,"label":"expected because of this annotation"}],"#,
        r#""notes":[{"kind":"rule","#,
        r#""text":"an assignment's value must have the target's type"}],"#,
        r#""help":["convert the text to a number"],"#,
        r#""suggestions":[{"message":"convert with parse","#,
        r#""applicability":"machine-applicable","#,
        r#""edits":[{"file":"src/main.mote","lo":47,"hi":47,"#,
        r#""replacement":".parse<Int>()?"}]}],"#,
        r#""chain":[],"explain":"mote explain E2001"}"#,
    );
    assert_eq!(render_json_line(&report.diagnostics[0], &src), expected);
    assert_eq!(
        render_json_summary(&report),
        r#"{"schema":"mote-diagnostic/1","kind":"summary","errors":1,"warnings":0,"suppressed":0}"#
    );
}

#[test]
fn awkward_spans_still_render() {
    let mut src = SourceMap::new();
    let text = "\tlet 漢 = (\n  1,\n  2,\n  3,\n  4,\n  5\n)\n";
    let file = src
        .add_file(NormPath::new("a.mote"), text.to_string())
        .unwrap();
    let open = text.find('(').unwrap() as u32;
    let mut sink = DiagSink::new();
    let _ = Diag::error(Code::E2001, "bad \u{1}")
        .primary(Span::new(file, open, text.len() as u32), "whole tuple")
        .secondary(Span::new(file, 5, 6), "inside a character")
        .secondary(Span::new(file, 0, 900), "past the end")
        .rule("r")
        .help("h")
        .emit(&mut sink);
    let report = sink.finish(&src, 0, false);
    let shown = render_human(&report, &src, RenderOptions::default());
    assert!(shown.contains(" 1 | /     let 漢 = (\n"), "{shown}");
    assert!(shown.contains(" ...\n"), "{shown}");
    assert!(shown.contains("(span adjusted)"), "{shown}");
    assert!(render_json_line(&report.diagnostics[0], &src).contains(r#"bad \u0001"#));
}
