//! The time a rebuild takes after a one line edit.

mod support;

use std::fs;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use support::{build, copy_program, edit, scratch};

/// Held by each test here, so that none slows the build another is timing.
fn alone() -> MutexGuard<'static, ()> {
    static ALONE: Mutex<()> = Mutex::new(());
    ALONE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A program of `count` functions, each calling the one before.
fn large_program(count: usize) -> String {
    let mut source = String::from("import std.sys\n\nfn f0(n: Int) -> Int {\n    n + 1\n}\n\n");
    for i in 1..count {
        let p = i - 1;
        source.push_str(&format!(
            "fn f{i}(n: Int) -> Int {{\n    var total = f{p}(n)\n    for k in 0..4 {{\n        \
             total += k * {i}\n    }}\n    if total > 1000000 {{\n        total - 1\n    }} \
             else {{\n        total + 1\n    }}\n}}\n\n"
        ));
    }
    source.push_str(&format!(
        "fn main() {{\n    let r = f{}(1)\n    sys.exit(r - r)\n}}\n",
        count - 1
    ));
    source
}

/// The bound of a rebuild that only an optimized compiler meets in a second.
const OPTIMIZED_BOUND: Duration = if cfg!(debug_assertions) {
    Duration::from_secs(10)
} else {
    Duration::from_secs(1)
};

/// Appends a function to each program and times the rebuild.
#[track_caller]
fn rebuild_each(names: &[&str], bound: Duration) {
    let _alone = alone();
    let mut report = String::new();
    for name in names {
        let folder = scratch(&format!("cache-time-{name}"));
        let cache = folder.join("cache");
        let main = copy_program(name, &folder);
        let output = folder.join("out.exe");
        let cold = build(&main, &output, &cache, &[]);
        let source = fs::read_to_string(&main).unwrap();
        fs::write(&main, source + "\nfn edited() -> Int {\n    7\n}\n").unwrap();
        let warm = build(&main, &output, &cache, &[]);
        report.push_str(&format!("{name}: cold {cold:?}, one-line edit {warm:?}\n"));
        assert!(warm < bound, "{name} rebuilt in {warm:?}\n{report}");
    }
    println!("{report}");
}

#[test]
fn a_one_line_edit_of_the_corpus_rebuilds_in_under_a_second() {
    let names = [
        "hello",
        "structs",
        "enums",
        "arithmetic",
        "control",
        "numbers",
        "generics",
        "traits",
    ];
    rebuild_each(&names, Duration::from_secs(1));
}

#[test]
fn a_one_line_edit_of_traits_closures_and_derives_rebuilds_quickly() {
    let names = [
        "operators",
        "printing",
        "iteration",
        "patterns",
        "closures",
        "comptime",
        "derive",
        "reflect",
    ];
    rebuild_each(&names, OPTIMIZED_BOUND);
}

/// A program of `count` types with derived conformances, each with a function
/// that uses them through a generic function and a closure.
fn large_derived_program(count: usize) -> String {
    let mut source = String::from(
        "import std.sys\n\nfn same<T: Eq>(a: T, b: T) -> Bool {\n    a == b\n}\n\n\
         fn apply<F: fn(Int) -> Int>(f: F, n: Int) -> Int {\n    f(n)\n}\n\n",
    );
    for i in 0..count {
        source.push_str(&format!(
            "@derive(Eq, Hash, Debug)\nstruct S{i} {{\n    a: Int\n    b: Bool\n}}\n\n\
             fn g{i}(n: Int) -> Int {{\n    let x = S{i} {{ a: n, b: true }}\n    \
             if same(x, S{i} {{ a: {i}, b: true }}) {{\n        println(S{i}Shown {{ value: x }})\n    \
             }}\n    apply(|v| v + n, {i})\n}}\n\n\
             struct S{i}Shown {{\n    value: S{i}\n}}\n\n\
             extend S{i}Shown: Display {{\n    \
             fn fmt(self, var f: Formatter) -> Result<Null, FmtError> {{\n        \
             self.value.fmt(var f)\n    }}\n}}\n\n"
        ));
    }
    source.push_str("fn main() {\n    var total = 0\n");
    for i in 0..count {
        source.push_str(&format!("    total += g{i}(1)\n"));
    }
    source.push_str("    sys.exit(total - total)\n}\n");
    source
}

/// Times the rebuild of `source` after `from` is replaced by `to`. The second
/// is the bound of an optimized compiler.
#[track_caller]
fn timed_edit(test: &str, source: &str, from: &str, to: &str) {
    let _alone = alone();
    let folder = scratch(test);
    let cache = folder.join("cache");
    let main = folder.join("main.mote");
    fs::write(&main, source).unwrap();
    let output = folder.join("out.exe");
    let cold = build(&main, &output, &cache, &[]);
    edit(&main, from, to);
    let warm = build(&main, &output, &cache, &[]);
    let lines = source.lines().count();
    println!("{test}, {lines} lines: cold {cold:?}, one-line edit {warm:?}");
    assert!(warm < OPTIMIZED_BOUND, "rebuilt in {warm:?}");
}

#[test]
fn a_one_line_edit_of_a_large_program_rebuilds_quickly() {
    timed_edit(
        "cache-time-large",
        &large_program(200),
        "total += k * 100",
        "total += k * 101",
    );
}

#[test]
fn a_one_line_edit_of_a_large_program_with_derives_rebuilds_quickly() {
    timed_edit(
        "cache-time-derived",
        &large_derived_program(100),
        "apply(|v| v + n, 50)",
        "apply(|v| v - n, 50)",
    );
}
