//! Which uses of a closure leave it borrowing what it captures, and which make
//! it own a copy.

mod support;

/// What the uses of a closure can name.
const ITEMS: &str = "\
struct Held { call: fn() -> Int }
struct Kept<F> { call: F }

fn read<F: fn() -> Int>(f: F) {
    println(f())
}

fn changed<F: var fn() -> Int>(var f: F) {
    println(f())
}

fn taken<F: fn() -> Int>(move f: F) {
    println(f())
}

fn plain(f: fn() -> Int) {
    println(f())
}

fn boxed(f: dyn fn() -> Int) {
    println(f())
}
";

/// The codes of a body that uses a closure over `x`, writes `x` and then
/// reaches the closure again.
fn codes(body: &str) -> Vec<String> {
    let text = format!("{ITEMS}\nfn main() {{\n    var x = 1\n{body}\n}}\n");
    let files = [("main.mote".to_string(), text)];
    support::check(&files)
        .into_iter()
        .map(|(_, _, code)| code)
        .filter(|code| code.starts_with('E'))
        .collect()
}

/// The write is refused: the closure holds a loan of `x`.
#[track_caller]
fn borrows(body: &str) {
    assert_eq!(codes(body), ["E4003"], "{body}");
}

/// The write is accepted: the closure has its own `x`.
#[track_caller]
fn owns(body: &str) {
    assert_eq!(codes(body), Vec::<String>::new(), "{body}");
}

#[test]
fn a_direct_call_borrows() {
    borrows("let f = || x\n    x = 2\n    println(f())");
}

#[test]
fn a_copy_into_another_local_borrows() {
    borrows("let f = || x\n    let g = f\n    x = 2\n    println(g())");
}

#[test]
fn a_read_or_var_parameter_with_a_callable_bound_borrows() {
    borrows("let f = || x\n    x = 2\n    read(f)");
    borrows("var f = || x\n    x = 2\n    changed(var f)");
}

#[test]
fn a_move_parameter_owns() {
    owns("let f = || x\n    taken(f)\n    x = 2");
}

#[test]
fn a_fn_or_dyn_parameter_owns() {
    owns("let f = || x\n    x = 2\n    plain(f)");
    owns("let f = || x\n    x = 2\n    boxed(f as dyn fn() -> Int)");
}

#[test]
fn a_coercion_owns() {
    owns("let f: fn() -> Int = || x\n    x = 2\n    println(f())");
    owns("let f = (|| x) as dyn fn() -> Int\n    x = 2\n    println(f())");
}

#[test]
fn a_field_or_element_owns() {
    owns("let h = Held { call: || x }\n    x = 2\n    println((h.call)())");
    owns("let k = Kept { call: || x }\n    x = 2\n    println((k.call)())");
    owns("let all: [fn() -> Int; 1] = [|| x]\n    x = 2\n    println((all[0])())");
}

#[test]
fn a_capture_by_an_owning_closure_owns() {
    owns("let f = || x\n    let g: fn() -> Int = || f()\n    x = 2\n    println(g())");
}

#[test]
fn a_closure_that_changes_a_capture_holds_it_alone() {
    assert_eq!(
        codes("var f = || { x += 1\n x }\n    println(x)\n    println(f())"),
        ["E4002"]
    );
}

#[test]
fn a_closure_that_moves_a_capture_out_is_only_called_once() {
    let moved = |bound: &str| {
        let text = format!(
            "@move_only\nstruct Token {{ id: Int }}\n\n\
             fn use_it<F: {bound} -> Token>(move f: F) {{\n    println(f().id)\n}}\n\n\
             fn main() {{\n    let token = Token {{ id: 1 }}\n    use_it(|| token)\n}}\n"
        );
        let files = [("main.mote".to_string(), text)];
        let found = support::check(&files).into_iter();
        found.map(|(_, _, code)| code).collect::<Vec<_>>()
    };
    assert_eq!(moved("move fn()"), Vec::<String>::new());
    assert_eq!(moved("fn()"), ["E3090"]);
    assert_eq!(moved("var fn()"), ["E3090"]);
}

#[test]
fn a_returned_closure_owns() {
    owns(
        "let f = make(x)\n    x = 2\n    println(f())\n}\n\nfn make(x: Int) -> fn() -> Int {\n    || x",
    );
}
