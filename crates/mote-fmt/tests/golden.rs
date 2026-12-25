//! The canonical form of each construct.

use mote_base::{Code, FileId};
use mote_fmt::{Error, Formatted, Options, apply, format, format_range};

fn formatted(text: &str, options: &Options) -> Formatted {
    match format(text, FileId::from_u32(0), options) {
        Ok(out) => out,
        Err(error) => panic!("{error:?} in\n{text}"),
    }
}

/// `input` formats to `output`, which formats to itself.
#[track_caller]
fn gives(input: &str, output: &str) {
    assert_eq!(formatted(input, &Options::default()).text, output);
    assert_eq!(formatted(output, &Options::default()).text, output);
}

#[test]
fn spacing_separators_and_trailing_commas() {
    gives(
        "fn add(a:Int,b : Int)->Int{return a+b;}\nconst P:Point=Point{x:1,y:2}\nconst XS:L=[1,2,3,]\n",
        "fn add(a: Int, b: Int) -> Int {\n    return a + b\n}\n\nconst P: Point = Point { x: 1, y: 2 }\nconst XS: L = [1, 2, 3]\n",
    );
}

#[test]
fn a_long_call_has_one_argument_to_a_line() {
    gives(
        "fn f() {\n    let result = compute_something_long(first_argument_value, second_argument_value, the_third_argument)\n}\n",
        "fn f() {\n    let result = compute_something_long(\n        first_argument_value,\n        second_argument_value,\n        the_third_argument,\n    )\n}\n",
    );
}

#[test]
fn a_long_chain_has_one_call_to_a_line() {
    gives(
        "fn f() {\n    let names = users.filter(|u| u.active && u.age >= 18)\n        .map(|u| u.name.clone()).collect<List<String>>()\n}\n",
        "fn f() {\n    let names = users\n        .filter(|u| u.active && u.age >= 18)\n        .map(|u| u.name.clone())\n        .collect<List<String>>()\n}\n",
    );
}

#[test]
fn a_block_as_the_last_argument_hugs_the_call() {
    gives(
        "fn f() {\n    items.for_each(|x| { work(x); more(x) })\n    spawn_all(a, b, scope { go() })\n}\n",
        "fn f() {\n    items.for_each(|x| {\n        work(x)\n        more(x)\n    })\n    spawn_all(a, b, scope {\n        go()\n    })\n}\n",
    );
}

#[test]
fn a_where_clause_of_two_bounds_takes_lines_of_its_own() {
    gives(
        "fn largest<T>(xs: Slice<T>) -> T? where T: Ord + Copyable { xs }\n",
        "fn largest<T>(xs: Slice<T>) -> T? where T: Ord + Copyable {\n    xs\n}\n",
    );
    gives(
        "fn largest<T, U>(xs: Slice<T>, ys: Slice<U>) -> T? where T: Ord + Copyable, U: Hash { xs }\n",
        "fn largest<T, U>(xs: Slice<T>, ys: Slice<U>) -> T?\nwhere\n    T: Ord + Copyable,\n    U: Hash,\n{\n    xs\n}\n",
    );
}

#[test]
fn a_line_comment_breaks_the_list_that_holds_it() {
    gives(
        "fn f() {\n    let x = foo(a, // first\n                b)\n}\n",
        "fn f() {\n    let x = foo(\n        a, // first\n        b,\n    )\n}\n",
    );
}

#[test]
fn a_comment_at_the_end_of_a_statement_breaks_nothing() {
    gives(
        "fn f() {\n    let a = 1 + 1 //one\n    g(a) // two\n}\n",
        "fn f() {\n    let a = 1 + 1 // one\n    g(a) // two\n}\n",
    );
}

#[test]
fn a_multi_line_string_moves_with_its_statement() {
    gives(
        "fn f() {\n    if cond { let t = \"\"\"\n  hello\n  \"\"\" }\n}\n",
        "fn f() {\n    if cond {\n        let t = \"\"\"\n      hello\n      \"\"\"\n    }\n}\n",
    );
}

#[test]
fn imports_are_grouped_and_sorted() {
    gives(
        "import pkg.util\nimport greet\nimport std.io\nimport std.fs\nimport a.{ c, b as d, a }\n",
        "import std.fs\nimport std.io\n\nimport a.{ a, b as d, c }\nimport greet\n\nimport pkg.util\n",
    );
}

#[test]
fn match_arms_end_in_a_comma_unless_they_are_blocks() {
    gives(
        "fn f() {\n    match x {\n        .A => 1\n        .B { c, .. } => {\n            c\n        },\n        _ => 2\n    }\n}\n",
        "fn f() {\n    match x {\n        .A => 1,\n        .B { c, .. } => { c }\n        _ => 2,\n    }\n}\n",
    );
}

#[test]
fn declarations_take_a_line_for_each_field() {
    gives(
        "struct P { x: Int, y: Int = 0 }\nstruct E {}\nenum S {\n    Circle(Float),\n    Empty,\n}\n",
        "struct P {\n    x: Int\n    y: Int = 0\n}\n\nstruct E {}\nenum S { Circle(Float), Empty }\n",
    );
}

#[test]
fn numbers_fill_their_lines() {
    let numbers: Vec<String> = (100..130).map(|n| n.to_string()).collect();
    let out = formatted(
        &format!("const N: A = [{}]\n", numbers.join(",")),
        &Options::default(),
    );
    assert_eq!(out.text.lines().count(), 4, "{}", out.text);
    assert!(out.text.lines().nth(1).is_some_and(|l| l.len() > 90));
}

#[test]
fn a_region_that_is_off_is_copied() {
    gives(
        "// fmt: off\nfn  a ( ) {   }\n// fmt: on\nfn  b ( ) {   }\n",
        "// fmt: off\nfn  a ( ) {   }\n// fmt: on\nfn b() {}\n",
    );
}

#[test]
fn an_end_without_a_start_is_warned_of() {
    let out = formatted("// fmt: on\nfn a() {}\n", &Options::default());
    let codes: Vec<Code> = out.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(codes, [Code::W0311]);
}

#[test]
fn a_duplicate_import_goes_only_when_asked() {
    let text = "import std.io\nimport std.io\n";
    assert_eq!(formatted(text, &Options::default()).text, text);
    let fix = Options {
        fix_imports: true,
        ..Options::default()
    };
    let out = formatted(text, &fix);
    assert_eq!(out.text, "import std.io\n");
    assert_eq!(out.diagnostics.len(), 1);
}

#[test]
fn line_ends_mark_and_shebang_stay() {
    gives("fn a(){}\r\nfn b(){}\r\n", "fn a() {}\r\nfn b() {}\r\n");
    gives("\u{feff}fn a(){}\n", "\u{feff}fn a() {}\n");
    gives(
        "#!/usr/bin/env mote\nfn a(){}\n",
        "#!/usr/bin/env mote\nfn a() {}\n",
    );
}

#[test]
fn files_without_items() {
    gives("", "");
    gives("\n\n", "");
    gives("//a\n\n\n//b\n\n", "// a\n\n// b\n");
}

#[test]
fn tabs_and_wide_characters() {
    gives("fn a() {\n\tb()\n}\n", "fn a() {\n    b()\n}\n");
    let wide = "界".repeat(30);
    let out = formatted(
        &format!("fn f() {{\n    g(\"{wide}\", \"{wide}\")\n}}\n"),
        &Options::default(),
    );
    assert_eq!(out.text.lines().count(), 6, "{}", out.text);
}

#[test]
fn deep_nesting_does_not_overflow() {
    let text = format!(
        "fn f() {{\n    {}1{}\n}}\n",
        "g(".repeat(200),
        ")".repeat(200)
    );
    formatted(&text, &Options::default());
}

#[test]
fn a_text_with_errors_is_refused_unless_forced() {
    let text = "fn  a ( ) {}\nfn b( {\n";
    assert!(matches!(
        format(text, FileId::from_u32(0), &Options::default()),
        Err(Error::Parse(_))
    ));
    let force = Options {
        force: true,
        ..Options::default()
    };
    assert_eq!(formatted(text, &force).text, "fn a() {}\nfn b( {\n");
}

/// The text with the edits of a range applied.
fn ranged(text: &str, at: &str) -> String {
    let start = text.find(at).expect("the place is in the text");
    let edits = format_range(text, start..start + at.len()).expect("a clean range");
    apply(text, &edits)
}

#[test]
fn a_range_formats_the_entries_that_cover_it() {
    let text = "fn a( ){ b( ) }\nfn c() {\n        d( 1 )\n    e( 2 )\n}\n";
    assert_eq!(
        ranged(text, "1 "),
        "fn a( ){ b( ) }\nfn c() {\n        d(1)\n    e( 2 )\n}\n"
    );
    assert_eq!(
        ranged(text, "a( )"),
        "fn a() {\n    b()\n}\nfn c() {\n        d( 1 )\n    e( 2 )\n}\n"
    );
}

#[test]
fn a_range_is_formatted_beside_an_error() {
    let text = "fn a( ){}\nfn b( {\n";
    assert_eq!(ranged(text, "a("), "fn a() {}\nfn b( {\n");
}
