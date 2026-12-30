//! The object cache and the stored lowered program.

mod support;

use std::fs;
use std::path::{Path, PathBuf};

use support::{build, copy_program, edit, files, mote, scratch, text};

/// The files of one kind of entry in a cache folder.
fn entries(cache: &Path, kind: &str) -> Vec<PathBuf> {
    files(cache)
        .into_iter()
        .filter(|p| p.components().any(|c| c.as_os_str() == kind))
        .collect()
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

#[test]
fn an_edit_that_leaves_the_derived_types_reads_what_the_generators_wrote() {
    let folder = scratch("cache-derive");
    let cache = folder.join("cache");
    let main = copy_program("derive", &folder);
    let flag = |name: &str| format!("--output={}", text(&folder.join(name)));
    build(&main, &folder.join("a.exe"), &cache, &[]);
    let stored = entries(&cache, "derive");
    assert!(!stored.is_empty(), "output is stored");

    // Every line of the file moves.
    let source = fs::read_to_string(&main).unwrap();
    fs::write(&main, format!("\n\n{source}")).unwrap();
    build(&main, &folder.join("b.exe"), &cache, &[]);
    assert_eq!(entries(&cache, "derive"), stored);

    for path in &stored {
        fs::write(path, b"damaged").expect("the entry is damaged");
    }
    fs::write(&main, format!("\n{source}")).unwrap();
    let ran = mote(&["build", text(&main), &flag("c.exe"), "-v"], &cache);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stderr.contains("W8020"), "{}", ran.stderr);
    assert_eq!(entries(&cache, "derive"), stored);
}

#[test]
fn no_db_cache_stores_no_derive_output() {
    let folder = scratch("cache-derive-off");
    let cache = folder.join("cache");
    let main = copy_program("derive", &folder);
    build(&main, &folder.join("a.exe"), &cache, &["--no-db-cache"]);
    assert!(entries(&cache, "derive").is_empty());
}
