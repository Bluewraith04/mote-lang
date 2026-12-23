//! Which pairs of conformances overlap, and which conformances the orphan
//! rule refuses.

mod support;

use support::check;

/// The codes of a program of one file.
fn codes(program: &str) -> Vec<String> {
    let files = [("main.mote".to_string(), program.to_string())];
    check(&files).into_iter().map(|(_, _, code)| code).collect()
}

const DECLARATIONS: &str = "
trait Plain {}
trait Of<A> {}
trait Mark {}
trait Other {}
struct Point { x: Int }
struct Holder<T> { value: T }
struct Pair<A, B> { first: A, second: B }
fn main() {}
";

/// The codes of two conformance blocks, `{}` standing for the trait.
fn pair(trait_: &str, first: &str, second: &str) -> Vec<String> {
    let block = |header: &str| header.replace("{}", trait_) + " {}\n";
    codes(&format!("{DECLARATIONS}{}{}", block(first), block(second)))
}

#[test]
fn headers_that_share_a_type_overlap() {
    let cases = [
        ("extend Int: {}", "extend Int: {}"),
        ("extend Point: {}", "extend Point: {}"),
        ("extend<T> T: {}", "extend Point: {}"),
        ("extend<T> T: {}", "extend<T> Holder<T>: {}"),
        ("extend<T> Holder<T>: {}", "extend Holder<Int>: {}"),
        ("extend<T> Holder<T>: {}", "extend<U> Holder<Holder<U>>: {}"),
        ("extend<T> Pair<T, Int>: {}", "extend<U> Pair<Bool, U>: {}"),
        ("extend<T> Pair<T, T>: {}", "extend Pair<Int, Int>: {}"),
        // Bounds do not tell two blocks apart.
        ("extend<T: Mark> T: {}", "extend<U: Other> U: {}"),
    ];
    for (first, second) in cases {
        assert_eq!(
            pair("Plain", first, second),
            ["E3051"],
            "{first} / {second}"
        );
    }
}

#[test]
fn headers_that_share_no_type_do_not_overlap() {
    let cases = [
        ("extend Int: {}", "extend Bool: {}"),
        ("extend Int: {}", "extend Int8: {}"),
        ("extend Point: {}", "extend Int: {}"),
        ("extend Holder<Int>: {}", "extend Holder<Bool>: {}"),
        ("extend Pair<Int, Bool>: {}", "extend<T> Pair<T, Int>: {}"),
        ("extend<T> Pair<T, T>: {}", "extend Pair<Int, Bool>: {}"),
        ("extend<T> Holder<Holder<T>>: {}", "extend Holder<Int>: {}"),
    ];
    for (first, second) in cases {
        assert!(
            pair("Plain", first, second).is_empty(),
            "{first} / {second}"
        );
    }
}

#[test]
fn the_arguments_of_a_trait_are_part_of_the_header() {
    let apart = [
        ("extend Point: {}<Int>", "extend Point: {}<Bool>"),
        ("extend<T> Holder<T>: {}<T>", "extend Holder<Int>: {}<Bool>"),
        ("extend<T> T: {}<Int>", "extend<T> T: {}<Bool>"),
    ];
    for (first, second) in apart {
        assert!(pair("Of", first, second).is_empty(), "{first} / {second}");
    }
    let together = [
        ("extend Point: {}<Int>", "extend Point: {}<Int>"),
        ("extend<T> Point: {}<T>", "extend Point: {}<Bool>"),
        ("extend<T> Holder<T>: {}<T>", "extend Holder<Int>: {}<Int>"),
        ("extend<T> T: {}<Int>", "extend Point: {}<Int>"),
    ];
    for (first, second) in together {
        assert_eq!(pair("Of", first, second), ["E3051"], "{first} / {second}");
    }
}

#[test]
fn a_trait_of_this_package_is_given_to_any_type() {
    let targets = ["Int", "String", "Bool", "Point", "Holder<Int>"];
    for target in targets {
        let program = format!("{DECLARATIONS}extend {target}: Plain {{}}\n");
        assert!(codes(&program).is_empty(), "{target}");
    }
}

#[test]
fn a_trait_of_std_is_given_only_to_a_type_of_this_package() {
    let cases = [
        ("extend Int: Display", "E3050"),
        ("extend<T> T: Display", "E3050"),
        ("extend Point: Display", "E3041"),
        ("extend Point: Copyable", "E3052"),
        ("extend Int: Send", "E3052"),
    ];
    for (header, code) in cases {
        let program = format!("{DECLARATIONS}{header} {{}}\n");
        assert_eq!(codes(&program), [code], "{header}");
    }
}
