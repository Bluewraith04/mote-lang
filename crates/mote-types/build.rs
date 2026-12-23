//! Writes the tuple module of `std`: a struct for each arity and the
//! conformances of the small ones.

use std::fmt::Write;
use std::path::PathBuf;
use std::{env, fs};

/// The longest tuple.
const LONGEST: usize = 64;
/// The longest tuple with conformances.
const CONFORMING: usize = 12;

fn list(arity: usize, part: impl Fn(usize) -> String) -> String {
    (0..arity).map(part).collect::<Vec<_>>().join(", ")
}

fn extend(out: &mut String, arity: usize, name: &str, methods: &str) {
    let bounded = list(arity, |i| format!("A{i}: {name}"));
    let params = list(arity, |i| format!("A{i}"));
    let this = format!("Tuple{arity}<{params}>");
    writeln!(out, "\nextend<{bounded}> {this}: {name} {{\n{methods}}}").unwrap();
}

/// The comparison of the elements from the first that is not equal.
fn ordered(arity: usize, method: &str, equal: &str) -> String {
    let mut out = format!("self.{0}.{method}(other.{0})", arity - 1);
    for i in (0..arity - 1).rev() {
        out = format!(
            "match self.{i}.{method}(other.{i}) {{\n{equal} => {out},\nresult => result,\n}}"
        );
    }
    out
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let mut out = String::from("//! Tuples.\n");
    for arity in 1..=LONGEST {
        let params = list(arity, |i| format!("A{i}"));
        let fields = list(arity, |i| format!("pub A{i}"));
        writeln!(out, "\nstruct Tuple{arity}<{params}>({fields})").unwrap();
    }
    for arity in 2..=CONFORMING {
        let equal = (0..arity)
            .map(|i| format!("self.{i} == other.{i}"))
            .collect::<Vec<_>>()
            .join(" && ");
        extend(
            &mut out,
            arity,
            "Eq",
            &format!("fn eq(self, other: Self) -> Bool {{\n{equal}\n}}\n"),
        );
        let compare = ordered(arity, "compare", "Some(Ordering.Equal)");
        extend(
            &mut out,
            arity,
            "Ord",
            &format!("fn compare(self, other: Self) -> Ordering? {{\n{compare}\n}}\n"),
        );
        let cmp = ordered(arity, "cmp", "Ordering.Equal");
        extend(
            &mut out,
            arity,
            "TotalOrd",
            &format!("fn cmp(self, other: Self) -> Ordering {{\n{cmp}\n}}\n"),
        );
        let clones = list(arity, |i| format!("self.{i}.clone()"));
        extend(
            &mut out,
            arity,
            "Clone",
            &format!("fn clone(self) -> Self {{\nTuple{arity}({clones})\n}}\n"),
        );
        let defaults = list(arity, |i| format!("A{i}.default()"));
        extend(
            &mut out,
            arity,
            "Default",
            &format!("fn default() -> Self {{\nTuple{arity}({defaults})\n}}\n"),
        );
        let fields = (0..arity)
            .map(|i| format!("self.{i}.fmt(var f)?\n"))
            .collect::<Vec<_>>()
            .join("f.write(\", \")?\n");
        extend(
            &mut out,
            arity,
            "Debug",
            &format!(
                "fn fmt(self, var f: Formatter) -> Result<Null, FmtError> {{\n\
                 f.write(\"(\")?\n{fields}f.write(\")\")\n}}\n"
            ),
        );
        let hashes: String = (0..arity)
            .map(|i| format!("self.{i}.hash(var h)\n"))
            .collect();
        extend(
            &mut out,
            arity,
            "Hash",
            &format!("fn hash<H: Hasher>(self, var h: H) {{\n{hashes}}}\n"),
        );
    }
    let folder = PathBuf::from(env::var("OUT_DIR").expect("set by cargo"));
    fs::write(folder.join("tuple.mote"), out).expect("the output folder is writable");
}
