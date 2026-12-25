//! Each case of `tests/corpus` reports exactly what its comments say.
//!
//! A case is `pass/<code>` or `fail/<code>`: one `.mote` file, or a folder
//! holding a package. `//~ CODE` marks the line a diagnostic points at.

mod support;

use std::fs;
use std::path::{Path, PathBuf};

fn entries(folder: &Path) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = fs::read_dir(folder)
        .expect("a corpus folder")
        .map(|entry| entry.expect("a corpus entry").path())
        .collect();
    paths.sort();
    paths
}

fn collect(root: &Path, folder: &Path, files: &mut Vec<(String, String)>) {
    for path in entries(folder) {
        if path.is_dir() {
            collect(root, &path, files);
        } else {
            let name = path.strip_prefix(root).expect("below the case");
            let name = name.to_string_lossy().replace('\\', "/");
            let text = fs::read_to_string(&path).expect("UTF-8");
            files.push((name, text.replace("\r\n", "\n")));
        }
    }
}

/// The files of a case.
fn case(path: &Path) -> Vec<(String, String)> {
    let mut files = Vec::new();
    if path.is_dir() {
        collect(path, path, &mut files);
    } else {
        let text = fs::read_to_string(path).expect("UTF-8");
        files.push(("main.mote".to_string(), text.replace("\r\n", "\n")));
    }
    files
}

fn run(kind: &str) {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/corpus")
        .join(kind);
    let mut failures = Vec::new();
    for path in entries(&folder) {
        let files = case(&path);
        let expected = support::expected(&files);
        let name = path.file_stem().expect("a name").to_string_lossy();
        if kind == "pass" {
            assert!(expected.is_empty(), "{name}: a pass case expects nothing");
        } else {
            assert!(
                expected.iter().any(|(_, _, code)| *code == *name),
                "{name}: the case does not expect its code"
            );
        }
        let found = std::panic::catch_unwind(|| support::check(&files));
        match found {
            Ok(found) if found == expected => {}
            Ok(found) => failures.push(format!(
                "{kind}/{name}\n  expected {expected:?}\n  found    {found:?}"
            )),
            Err(_) => failures.push(format!("{kind}/{name}: panicked")),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn passing_cases_report_nothing() {
    run("pass");
}

#[test]
fn failing_cases_report_what_they_mark() {
    run("fail");
}

/// The codes named in the sources of this crate.
fn codes_used(folder: &Path, codes: &mut Vec<String>) {
    for path in entries(folder) {
        if path.is_dir() {
            codes_used(&path, codes);
            continue;
        }
        let text = fs::read_to_string(&path).expect("UTF-8");
        for (at, _) in text.match_indices("Code::") {
            let code: String = text[at + 6..].chars().take(5).collect();
            if code.len() == 5 && code[1..].chars().all(|c| c.is_ascii_digit()) {
                codes.push(code);
            }
        }
    }
}

#[test]
fn every_code_has_a_case_of_each_kind() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut codes = Vec::new();
    codes_used(&manifest.join("src"), &mut codes);
    codes.sort();
    codes.dedup();
    // Those that need a limit or a file system set up are in `limits.rs`.
    // E6020 points into the function of `std` that reaches the running program.
    let generated = [
        "E1012", "E2551", "E2552", "E2553", "E6006", "E6020", "E6072", "E6090",
    ];
    let missing: Vec<String> = codes
        .iter()
        .filter(|code| !generated.contains(&code.as_str()))
        .flat_map(|code| {
            ["pass", "fail"].into_iter().filter_map(move |kind| {
                let folder = manifest.join("tests/corpus").join(kind);
                let found =
                    folder.join(code).is_dir() || folder.join(format!("{code}.mote")).exists();
                (!found).then(|| format!("{kind}/{code}"))
            })
        })
        .collect();
    assert!(missing.is_empty(), "missing cases: {missing:?}");
}
