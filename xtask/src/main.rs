//! Repository checks: `cargo run -p xtask -- check`.

use std::path::Path;
use std::process::ExitCode;
use std::{env, fs, io};

fn main() -> ExitCode {
    if env::args().nth(1).as_deref() != Some("check") {
        eprintln!("usage: cargo run -p xtask -- check");
        return ExitCode::from(3);
    }
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../crates/mote-base/Cargo.toml");
    match read_internal_dependencies(&manifest) {
        Ok(found) if found.is_empty() => ExitCode::SUCCESS,
        Ok(found) => {
            eprintln!("mote-base must not depend on {}", found.join(", "));
            ExitCode::FAILURE
        }
        Err(error) => {
            eprintln!("cannot read {}: {error}", manifest.display());
            ExitCode::FAILURE
        }
    }
}

fn read_internal_dependencies(manifest: &Path) -> io::Result<Vec<String>> {
    Ok(internal_dependencies(&fs::read_to_string(manifest)?))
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
    use super::internal_dependencies;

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
