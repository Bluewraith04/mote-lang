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

#[test]
fn an_include_member_with_a_body_is_a_function() {
    let parsed = parse(
        "include system \"c\" as c {\n\
         fn getpid() -> Int32\n\
         const ZERO: Int = 0\n\
         type Pid = Int32\n\
         pub fn id() -> Pid { unsafe { getpid() } }\n\
         }",
    );
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let file = SourceFile::cast_root(&parsed.syntax());
    let Some(Item::IncludeItem(include)) = file.items().next() else {
        panic!("an include block");
    };
    assert_eq!(include.members().count(), 1);
    assert_eq!(include.constants().count(), 1);
    assert_eq!(include.types().count(), 1);
    let function = include.functions().next().expect("a function");
    assert_eq!(
        function
            .name()
            .and_then(|n| n.ident())
            .expect("a name")
            .text(),
        "id"
    );
}

#[test]
fn an_include_block_reports_what_it_does_not_hold() {
    let cases = [
        "struct S {}",
        "class C {}",
        "enum E { A }",
        "trait T {}",
        "unsafe trait T {}",
        "extend S {}",
        "unsafe extend S: T {}",
        "import std.io",
        "include system \"m\" as m {}",
        "extern \"C\" fn f()",
        "extern \"C\" fn f() {}",
    ];
    for member in cases {
        let parsed = parse(&format!(
            "include system \"c\" as c {{\n    {member}\n    fn after()\n}}"
        ));
        let codes: Vec<&str> = parsed.diags.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, ["E0101"], "{member}");
    }
}

#[test]
fn var_starts_a_declaration_and_marks_only_an_argument() {
    let cases = [
        ("var list.push(3)", "E0111"),
        ("var self.items.push(3)", "E0111"),
        ("var items[0].push(3)", "E0111"),
        ("var point.x = 3", "E0111"),
        ("let x = var stack.pop()", "E0230"),
        ("for x in var list {}", "E0230"),
        ("move file.finish()", "E0230"),
    ];
    for (body, code) in cases {
        let parsed = parse(&format!("fn f() {{\n{body}\n}}"));
        let codes: Vec<&str> = parsed.diags.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, [code], "{body}");
    }
    statements("fn f() { var Option.Some(x) = a else { return }\n var xs = []\n g(var xs) }");
}
