//! Generates the code table from `docs/errors`.

use std::fmt::Write;
use std::path::PathBuf;
use std::{env, fs};

#[path = "build/parse.rs"]
mod parse;

fn main() {
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("set by cargo"));
    let errors = manifest.join("../../docs/errors");
    println!("cargo::rerun-if-changed={}", errors.display());
    println!("cargo::rerun-if-changed=build/parse.rs");
    let registry = errors.join("REGISTRY.txt");
    let text = fs::read_to_string(&registry)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", registry.display()));
    let rows =
        parse::parse(&text).unwrap_or_else(|error| panic!("{}: {error}", registry.display()));

    let mut out = String::new();
    out.push_str("/// A diagnostic code.\n");
    out.push_str("#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]\n");
    out.push_str("pub enum Code {\n");
    for row in &rows {
        writeln!(out, "    {},", row.code).unwrap();
    }
    out.push_str("}\n\n/// Every registered code, in the order of `Code`.\n");
    writeln!(out, "pub static REGISTRY: [CodeInfo; {}] = [", rows.len()).unwrap();
    for row in &rows {
        let severity = if row.severity == "error" {
            "Error"
        } else {
            "Warning"
        };
        let status = match row.status {
            "active" => "Active",
            "deprecated" => "Deprecated",
            _ => "Retired",
        };
        let lint = match row.lint {
            None => "None".to_string(),
            Some([name, group, level]) => format!(
                "Some(LintInfo {{ name: {name:?}, group: LintGroup::{}, level: Level::{} }})",
                capitalize(group),
                capitalize(level),
            ),
        };
        writeln!(
            out,
            "    CodeInfo {{ code: Code::{}, name: {:?}, severity: Severity::{severity}, \
             area: {:?}, title: {:?}, status: Status::{status}, since: {:?}, lint: {lint} }},",
            row.code, row.code, row.area, row.title, row.since,
        )
        .unwrap();
    }
    out.push_str("];\n\n/// Explain texts of the codes that have one, in code order.\n");
    out.push_str("pub static EXPLAIN: &[(Code, &str)] = &[\n");
    for row in &rows {
        let file = errors.join(format!("{}.txt", row.code));
        if file.exists() {
            let path = file.display().to_string();
            writeln!(out, "    (Code::{}, include_str!({path:?})),", row.code).unwrap();
        }
    }
    out.push_str("];\n");

    let target = PathBuf::from(env::var("OUT_DIR").expect("set by cargo")).join("registry.rs");
    fs::write(&target, out)
        .unwrap_or_else(|error| panic!("cannot write {}: {error}", target.display()));
}

fn capitalize(word: &str) -> String {
    let mut chars = word.chars();
    chars
        .next()
        .map(|first| first.to_ascii_uppercase())
        .into_iter()
        .chain(chars)
        .collect()
}
