//! The object cache, the stored lowered program and the cost of a rebuild.

mod support;

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use support::{mote, program, scratch, text};

/// Every file under `folder`.
fn files(folder: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let Ok(entries) = fs::read_dir(folder) else {
        return found;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            found.extend(files(&path));
        } else {
            found.push(path);
        }
    }
    found
}

/// The files of one kind of entry in a cache folder.
fn entries(cache: &Path, kind: &str) -> Vec<PathBuf> {
    files(cache)
        .into_iter()
        .filter(|p| p.components().any(|c| c.as_os_str() == kind))
        .collect()
}

/// Copies a program of the corpus into `folder` and gives its main file.
fn copy_program(name: &str, folder: &Path) -> PathBuf {
    let written = program(name);
    let source = written.parent().expect("a program folder");
    for file in files(source) {
        let below = file.strip_prefix(source).expect("below the program");
        fs::copy(&file, folder.join(below)).expect("the program is copied");
    }
    folder.join("main.mote")
}

/// Builds `main` to `output`, which must succeed, and gives the time it took.
#[track_caller]
fn build(main: &Path, output: &Path, cache: &Path, extra: &[&str]) -> Duration {
    let output_flag = format!("--output={}", text(output));
    let mut args = vec!["build", text(main), output_flag.as_str()];
    args.extend_from_slice(extra);
    let start = Instant::now();
    let ran = mote(&args, cache);
    let elapsed = start.elapsed();
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    elapsed
}

/// Replaces the first `from` of a file by `to`.
fn edit(main: &Path, from: &str, to: &str) {
    let source = fs::read_to_string(main).expect("the file reads");
    assert!(source.contains(from), "{from:?} is in the file");
    fs::write(main, source.replacen(from, to, 1)).expect("the file is written");
}

#[test]
fn a_build_fills_the_cache_and_the_next_build_gives_the_same_file() {
    let folder = scratch("cache-fill");
    let cache = folder.join("cache");
    let main = copy_program("structs", &folder);
    let first = folder.join("first.exe");
    let second = folder.join("second.exe");
    build(&main, &first, &cache, &[]);
    let stored = entries(&cache, "function").len();
    assert!(stored > 0, "functions are stored");
    assert!(!entries(&cache, "runtime").is_empty());
    assert!(!entries(&cache, "data").is_empty());
    build(&main, &second, &cache, &[]);
    assert_eq!(entries(&cache, "function").len(), stored);
    assert_eq!(fs::read(&first).unwrap(), fs::read(&second).unwrap());
}

#[test]
fn a_cached_build_gives_the_file_of_an_uncached_build() {
    let folder = scratch("cache-same");
    let cache = folder.join("cache");
    let main = copy_program("control", &folder);
    let cold = folder.join("cold.exe");
    let warm = folder.join("warm.exe");
    let off = folder.join("off.exe");
    build(&main, &cold, &cache, &[]);
    build(&main, &warm, &cache, &[]);
    build(&main, &off, &cache, &["--no-object-cache"]);
    assert_eq!(fs::read(&cold).unwrap(), fs::read(&warm).unwrap());
    assert_eq!(fs::read(&cold).unwrap(), fs::read(&off).unwrap());
}

#[test]
fn no_object_cache_stores_no_object() {
    let folder = scratch("cache-off");
    let cache = folder.join("cache");
    let main = copy_program("hello", &folder);
    build(
        &main,
        &folder.join("out.exe"),
        &cache,
        &["--no-object-cache"],
    );
    assert!(entries(&cache, "function").is_empty());
    assert!(entries(&cache, "runtime").is_empty());
}

#[test]
fn no_db_cache_stores_no_lowered_program() {
    let folder = scratch("cache-db-off");
    let cache = folder.join("cache");
    let main = copy_program("hello", &folder);
    build(&main, &folder.join("a.exe"), &cache, &["--no-db-cache"]);
    assert!(
        files(&cache)
            .iter()
            .all(|p| !p.to_string_lossy().contains("lowered"))
    );
    let stored_without = files(&cache).len();
    build(&main, &folder.join("b.exe"), &cache, &[]);
    assert!(
        files(&cache).len() > stored_without,
        "the lowered program is stored"
    );
}

#[test]
fn a_one_line_edit_stores_only_the_changed_function() {
    let folder = scratch("cache-edit");
    let cache = folder.join("cache");
    let main = copy_program("control", &folder);
    build(&main, &folder.join("a.exe"), &cache, &[]);
    let before = entries(&cache, "function");
    edit(&main, "steps += 1", "steps += 2");
    build(&main, &folder.join("b.exe"), &cache, &[]);
    let after = entries(&cache, "function");
    assert_eq!(after.len(), before.len() + 1, "one function object is new");
}

#[test]
fn an_edit_of_a_generic_body_stores_only_its_instances() {
    let folder = scratch("cache-edit-generic");
    let cache = folder.join("cache");
    let main = folder.join("main.mote");
    let source = "fn pick<T>(move a: T, move b: T, left: Int) -> T {\n    \
                  if left > 0 { a } else { b }\n}\n\n\
                  fn main() {\n    let n = pick(1, 2, 0)\n    let b = pick(true, false, n)\n    \
                  if b {}\n}\n";
    fs::write(&main, source).expect("the file is written");
    build(&main, &folder.join("a.exe"), &cache, &[]);
    let before = entries(&cache, "function");
    edit(&main, "left > 0", "left > 1");
    build(&main, &folder.join("b.exe"), &cache, &[]);
    let after = entries(&cache, "function");
    assert_eq!(
        after.len(),
        before.len() + 2,
        "one object for each instance"
    );
}

#[test]
fn a_damaged_entry_is_replaced_and_noted_with_verbose() {
    let folder = scratch("cache-damaged");
    let cache = folder.join("cache");
    let main = copy_program("hello", &folder);
    let first = folder.join("a.exe");
    build(&main, &first, &cache, &[]);
    for path in files(&cache) {
        fs::write(&path, b"damaged").expect("the entry is damaged");
    }
    let output = folder.join("b.exe");
    let flag = format!("--output={}", text(&output));
    let ran = mote(&["build", text(&main), &flag, "-v"], &cache);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stderr.contains("warning[W8020]"), "{}", ran.stderr);
    assert_eq!(fs::read(&first).unwrap(), fs::read(&output).unwrap());
    let again = mote(&["build", text(&main), &flag, "-v"], &cache);
    assert!(!again.stderr.contains("W8020"), "{}", again.stderr);
}

#[test]
fn the_lowered_program_is_read_back_with_verbose() {
    let folder = scratch("cache-db-hit");
    let cache = folder.join("cache");
    let main = copy_program("enums", &folder);
    let a = mote(&["check", text(&main), "-v"], &cache);
    assert_eq!(a.status, Some(0), "{}", a.stderr);
    assert!(!a.stderr.contains("read from the cache"));
    let b = mote(&["check", text(&main), "-v"], &cache);
    assert_eq!(b.status, Some(0), "{}", b.stderr);
    assert!(b.stderr.contains("read from the cache"), "{}", b.stderr);
}

#[test]
fn a_program_with_a_warning_is_not_stored() {
    let folder = scratch("cache-warning");
    let cache = folder.join("cache");
    let main = copy_program("warning_unused", &folder);
    mote(&["check", text(&main), "-v"], &cache);
    let again = mote(&["check", text(&main), "-v"], &cache);
    assert!(
        !again.stderr.contains("read from the cache"),
        "{}",
        again.stderr
    );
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
