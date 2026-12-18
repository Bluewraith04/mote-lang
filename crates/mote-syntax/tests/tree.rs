//! Line breaks, trivia placement and the typed view.

use mote_base::{FileId, Limits};
use mote_syntax::ast::{AstNode, Expr, HasDocComments, HasName, Item, SourceFile, Stmt, TupleExpr};
use mote_syntax::{Parse, SyntaxKind, parse_file};

fn parse(text: &str) -> Parse {
    parse_file(text, FileId::from_u32(0), &Limits::default(), None).unwrap()
}

/// The statements of the body of the one function in `text`.
fn statements(text: &str) -> Vec<Stmt> {
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{text}: {:?}", parsed.diags);
    let file = SourceFile::cast_root(&parsed.syntax());
    let Some(Item::FnItem(function)) = file.items().next() else {
        panic!("a function");
    };
    let block = function
        .syntax()
        .children()
        .find_map(mote_syntax::ast::Block::cast);
    block.expect("a body").statements().collect()
}

#[test]
fn line_breaks_end_statements_only_where_a_statement_can_end() {
    let cases = [
        ("a\n-b", 2),
        ("a -\nb", 1),
        ("a\n(b)", 2),
        ("a\n[0]", 2),
        ("a\n.b()", 1),
        ("a\n.Red", 2),
        ("a\n?.b", 1),
        ("a\n?? b", 1),
        ("a\n&& b", 1),
        ("a +\nb", 1),
        ("a =\nb", 1),
        ("f(a\n)", 1),
        ("a; b", 2),
        ("x as List<Int>\ny", 2),
    ];
    for (body, count) in cases {
        let text = format!("fn f() {{\n{body}\n}}");
        let parsed = parse(&text);
        let file = SourceFile::cast_root(&parsed.syntax());
        let found = file
            .syntax()
            .descendants()
            .find_map(mote_syntax::ast::Block::cast)
            .expect("a body")
            .statements()
            .count();
        assert_eq!(found, count, "{body:?}");
    }
}

#[test]
fn trivia_stays_with_what_it_describes() {
    let text = "/// Doc.\nfn f() {\n    a // trailing\n    // leading\n    b\n}\n";
    let found: Vec<String> = statements(text)
        .iter()
        .map(|s| s.syntax().text().trim_start().to_string())
        .collect();
    assert_eq!(found, ["a // trailing", "// leading\n    b"]);
    let parsed = parse(text);
    let file = SourceFile::cast_root(&parsed.syntax());
    let Some(Item::FnItem(function)) = file.items().next() else {
        panic!("a function");
    };
    assert_eq!(function.doc_comments().count(), 1);
    assert_eq!(function.name_or_missing(), "f");
}

#[test]
fn accessors_find_their_parts() {
    let text = "fn f() {\n    let v: Int = {1} else { return }\n    (a..b, ..c, d..)\n    x[0]\n}";
    let parsed = parse(text);
    let root = parsed.syntax();
    let let_stmt = root
        .descendants()
        .find_map(mote_syntax::ast::LetStmt::cast)
        .expect("a binding");
    assert_eq!(
        let_stmt.init().expect("a value").syntax().text().trim(),
        "{1}"
    );
    assert_eq!(
        let_stmt
            .else_branch()
            .expect("a branch")
            .syntax()
            .text()
            .trim(),
        "{ return }"
    );
    let tuple = root
        .descendants()
        .find_map(TupleExpr::cast)
        .expect("a tuple");
    let ends: Vec<(bool, bool)> = tuple
        .elements()
        .map(|e| match e {
            Expr::RangeExpr(range) => (range.start().is_some(), range.end().is_some()),
            _ => panic!("a range"),
        })
        .collect();
    assert_eq!(ends, [(true, true), (false, true), (true, false)]);
    let index = root
        .descendants()
        .find_map(mote_syntax::ast::IndexExpr::cast)
        .expect("an index");
    assert_eq!(
        index.index().expect("inside").syntax().kind(),
        SyntaxKind::LITERAL
    );
}
