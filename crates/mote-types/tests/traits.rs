//! What types aliases, inherent associated types and unknown receivers are
//! given.

mod support;

use support::check;

/// The line and code of each report on a program of one file.
fn reports(program: &str) -> Vec<(u32, String)> {
    let files = [("main.mote".to_string(), program.to_string())];
    let found = check(&files).into_iter();
    found.map(|(_, line, code)| (line, code)).collect()
}

fn one(line: u32, code: &str) -> Vec<(u32, String)> {
    vec![(line, code.to_string())]
}

#[test]
fn a_type_alias_checks_its_bounds_where_it_is_written() {
    let program = "trait Show {}
struct Holder<T> { value: T }
type Shown<T: Show> = Holder<T>
fn take(x: Shown<Bool>) {}
fn main() {}
";
    assert_eq!(reports(program), one(4, "E3010"));
}

#[test]
fn a_block_gives_its_associated_type_to_its_own_arguments() {
    let program = "struct Holder<T> { value: T }
extend Holder<Int> {
    type Inner = Int
}
fn take(x: Holder<Bool>.Inner) {}
fn main() {}
";
    assert_eq!(reports(program), one(5, "E1001"));
}

#[test]
fn a_struct_may_default_to_an_associated_type() {
    let program = "trait Source {
    type Item
}
struct Numbers {}
extend Numbers: Source {
    type Item = Int
}
struct Holder<S: Source, T = S.Item> { source: S, value: T }
fn value(h: Holder<Numbers>) -> Int { h.value }
fn main() {
    let a: Holder<Numbers> = Holder { source: Numbers {}, value: true }
}
";
    assert_eq!(reports(program), one(11, "E2001"));
}

#[test]
fn a_default_that_needs_itself_is_refused() {
    let program = "trait Source {
    type Item
}
struct Loop<S: Source, T = (Loop<S> as Source).Item> { value: T }
fn main() {}
";
    assert_eq!(reports(program), one(4, "E2085"));
}

#[test]
fn a_number_without_a_type_takes_its_default_to_be_called() {
    let program = "trait Show {
    fn show(self) -> Int
}
extend Int: Show {
    fn show(self) -> Int { self }
}
extend Float: Show {
    fn show(self) -> Int { 0 }
}
fn main() {
    let a = 3.show()
    let b = 1.5.show()
    let c = 4
    let d = c.show()
}
";
    assert_eq!(reports(program), []);
}

#[test]
fn the_argument_says_what_a_parameter_is_before_a_conformance_does() {
    let program = "trait Show {}
extend Int: Show {}
struct Plain { x: Int }
fn shown<T: Show>(value: T) {}
fn main() {
    shown(Plain { x: 1 })
}
";
    assert_eq!(reports(program), one(6, "E3010"));
}
