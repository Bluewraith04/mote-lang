//! Repository checks: `cargo run -p xtask -- check`.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs, io};

fn main() -> ExitCode {
    if env::args().nth(1).as_deref() != Some("check") {
        eprintln!("usage: cargo run -p xtask -- check");
        return ExitCode::from(3);
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    match check(&root) {
        Ok(problems) if problems.is_empty() => ExitCode::SUCCESS,
        Ok(problems) => {
            for problem in problems {
                eprintln!("{problem}");
            }
            ExitCode::FAILURE
        }
        Err(error) => {
            eprintln!("cannot read the repository: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Every broken repository rule, one line each.
fn check(root: &Path) -> io::Result<Vec<String>> {
    let mut problems = Vec::new();
    let manifest = fs::read_to_string(root.join("crates/mote-base/Cargo.toml"))?;
    let found = internal_dependencies(&manifest);
    if !found.is_empty() {
        problems.push(format!("mote-base must not depend on {}", found.join(", ")));
    }
    let mut used = BTreeSet::new();
    for member in fs::read_dir(root.join("crates"))? {
        collect_codes(&member?.path().join("src"), &mut used)?;
    }
    for code in used {
        if !root.join(format!("docs/errors/{code}.txt")).exists() {
            problems.push(format!(
                "{code} is used but docs/errors/{code}.txt is missing"
            ));
        }
    }
    Ok(problems)
}

/// Adds the codes used by the Rust files under `directory`.
fn collect_codes(directory: &Path, used: &mut BTreeSet<String>) -> io::Result<()> {
    for entry in fs::read_dir(directory)? {
        let path = entry?.path();
        if path.is_dir() {
            collect_codes(&path, used)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            used.extend(codes(&fs::read_to_string(&path)?));
        }
    }
    Ok(())
}

/// Codes written as `Code::X0000` outside comments and the test module, which
/// ends a file.
fn codes(source: &str) -> Vec<String> {
    source
        .lines()
        .map(str::trim)
        .take_while(|line| *line != "#[cfg(test)]")
        .filter(|line| !line.starts_with("//"))
        .flat_map(|line| line.split("Code::").skip(1))
        .filter_map(|rest| {
            let code = rest.get(..5)?;
            let (letter, digits) = code.split_at_checked(1)?;
            let known = matches!(letter, "E" | "W") && digits.bytes().all(|b| b.is_ascii_digit());
            known.then(|| code.to_string())
        })
        .collect()
}

/// Names of the mote-* crates that any dependency table of a manifest names.
fn internal_dependencies(manifest: &str) -> Vec<String> {
    let mut in_table = false;
    let mut found = Vec::new();
    for line in manifest.lines().map(str::trim) {
        if let Some(header) = line.strip_prefix('[') {
            let header = header.trim_end_matches(']');
            in_table = header.ends_with("dependencies");
            // The `[dependencies.mote-x]` form names the crate in the header.
            if let Some((table, name)) = header.rsplit_once('.')
                && table.ends_with("dependencies")
                && name.starts_with("mote-")
            {
                found.push(name.to_string());
            }
        } else if in_table && line.starts_with("mote-") {
            let name = line.split(['=', '.', ' ']).next().unwrap_or(line);
            found.push(name.to_string());
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::{codes, internal_dependencies};

    #[test]
    fn finds_used_codes() {
        let source = "// Code::E0001\nx(Code::E8011, Code::W0001, Code::new);\n\
                      #[cfg(test)]\nCode::E2001\n";
        assert_eq!(codes(source), ["E8011", "W0001"]);
    }

    #[test]
    fn finds_every_dependency_form() {
        let manifest = "[package]\nname = \"mote-base\"\n[dependencies]\nmote-db = \"1\"\n\
                        mote-ir.workspace = true\n[dev-dependencies.mote-ld]\npath = \"x\"\n";
        assert_eq!(
            internal_dependencies(manifest),
            ["mote-db", "mote-ir", "mote-ld"]
        );
    }
}
