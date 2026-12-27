//! Writes the generated modules of `std`: tuples, a struct for each arity with
//! the conformances of the small ones, and the methods of the integer types.

use std::fmt::Write;
use std::path::PathBuf;
use std::{env, fs};

/// The longest tuple.
const LONGEST: usize = 64;
/// The longest tuple with conformances.
const CONFORMING: usize = 12;

/// Every integer type, with whether it is signed and its width; the width of a
/// pointer sized type depends on the target.
const INTEGERS: [(&str, bool, Option<u32>); 12] = [
    ("Int8", true, Some(8)),
    ("Int16", true, Some(16)),
    ("Int32", true, Some(32)),
    ("Int64", true, Some(64)),
    ("Int128", true, Some(128)),
    ("ISize", true, None),
    ("UInt8", false, Some(8)),
    ("UInt16", false, Some(16)),
    ("UInt32", false, Some(32)),
    ("UInt64", false, Some(64)),
    ("UInt128", false, Some(128)),
    ("USize", false, None),
];

/// A method of an integer type.
fn method(out: &mut String, head: &str, body: &str) {
    write!(out, "pub fn {head} {{\n{body}\n}}\n").expect("writing to a string");
}

/// The methods of one integer type.
fn integer(out: &mut String, name: &str, signed: bool, width: Option<u32>) {
    write!(out, "struct Owner{name} {{}}\nextend {name} {{\n").expect("writing to a string");
    // The least and largest values, as expressions of the type.
    let (least, largest) = match width {
        Some(bits) if signed => {
            let largest = i128::MAX >> (128 - bits);
            ((-largest - 1).to_string(), largest.to_string())
        }
        Some(bits) => ("0".to_string(), (u128::MAX >> (128 - bits)).to_string()),
        None if signed => (
            "0 - (WrappingSub.wrapping(0 as USize, 1) >> 1) as ISize - 1".to_string(),
            "(WrappingSub.wrapping(0 as USize, 1) >> 1) as ISize".to_string(),
        ),
        None => (
            "0".to_string(),
            "WrappingSub.wrapping(0 as USize, 1)".to_string(),
        ),
    };
    let bits = width.map_or_else(
        || "(@size_of<USize>() * 8) as Int".to_string(),
        |bits| bits.to_string(),
    );
    write!(
        out,
        "pub const MIN: {name} = {least}\npub const MAX: {name} = {largest}\n\
         pub const BITS: Int = {bits}\n"
    )
    .expect("writing to a string");
    let pair = |op: &str| format!("{op}(self, other: {name}) -> {name}");
    method(out, &pair("min"), "if other < self { other } else { self }");
    method(out, &pair("max"), "if other > self { other } else { self }");
    method(
        out,
        &format!("clamp(self, low: {name}, high: {name}) -> {name}"),
        "if low > high { sys.contract_violated() }\n\
         if self < low { low } else if self > high { high } else { self }",
    );
    for (op, lang) in [("add", "Add"), ("sub", "Sub"), ("mul", "Mul")] {
        method(
            out,
            &pair(&format!("wrapping_{op}")),
            &format!("Wrapping{lang}.wrapping(self, other)"),
        );
    }
    if signed {
        // The one quotient that does not fit wraps to the dividend negated.
        method(
            out,
            &pair("wrapping_div"),
            "if other == -1 { WrappingSub.wrapping(0, self) } else { self / other }",
        );
        method(
            out,
            &format!("abs(self) -> {name}"),
            "if self < 0 { 0 - self } else { self }",
        );
        method(
            out,
            &format!("signum(self) -> {name}"),
            "if self > 0 { 1 } else if self < 0 { -1 } else { 0 }",
        );
    } else {
        method(out, &pair("wrapping_div"), "self / other");
    }
    let checked = |op: &str| format!("checked_{op}(self, other: {name}) -> {name}?");
    let bounds = format!("let least: {name} = {least}\nlet largest: {name} = {largest}\n");
    let upper = format!("let largest: {name} = {largest}\n");
    let none = String::new();
    let cases = if signed {
        [
            (
                "add",
                &bounds,
                "(other > 0 && self > largest - other) || (other < 0 && self < least - other)",
                "self + other",
            ),
            (
                "sub",
                &bounds,
                "(other < 0 && self > largest + other) || (other > 0 && self < least + other)",
                "self - other",
            ),
            (
                "mul",
                &bounds,
                "if self > 0 {\n\
                 if other > 0 { self > largest / other } else { other < least / self }\n\
                 } else {\n\
                 if other > 0 { self < least / other }\n\
                 else { self != 0 && other < largest / self }\n\
                 }",
                "self * other",
            ),
        ]
    } else {
        [
            ("add", &upper, "self > largest - other", "self + other"),
            ("sub", &none, "self < other", "self - other"),
            (
                "mul",
                &upper,
                "other != 0 && self > largest / other",
                "self * other",
            ),
        ]
    };
    for (op, lets, overflows, value) in cases {
        method(
            out,
            &checked(op),
            &format!(
                "{lets}let overflows = {overflows}\nif overflows {{ null }} else {{ {value} }}"
            ),
        );
    }
    let overflows = if signed {
        format!(
            "let least: {name} = {least}\nlet overflows = other == 0 || (other == -1 && self == least)"
        )
    } else {
        "let overflows = other == 0".to_string()
    };
    method(
        out,
        &checked("div"),
        &format!("{overflows}\nif overflows {{ null }} else {{ self / other }}"),
    );
    out.push_str("}\n");
}

/// The layout markers of one integer type.
fn markers(out: &mut String, name: &str, width: Option<u32>) {
    let byte = (width == Some(8)).then_some("Unaligned");
    for marker in ["FromBytes", "IntoBytes", "TryFromBytes"]
        .into_iter()
        .chain(byte)
    {
        writeln!(out, "unsafe extend {name}: {marker} {{}}").expect("writing to a string");
    }
}

/// The module of the methods of the integer types.
fn num() -> String {
    let mut out = String::from(
        "//! The methods of the integer types.\n\
         import pkg.sys\n\
         import pkg.mem.FromBytes\n\
         import pkg.mem.IntoBytes\n\
         import pkg.mem.TryFromBytes\n\
         import pkg.mem.Unaligned\n",
    );
    for op in ["Add", "Sub", "Mul"] {
        write!(
            out,
            "trait Wrapping{op} {{\nfn wrapping(self, other: Self) -> Self\n}}\n"
        )
        .expect("writing to a string");
    }
    for (name, signed, width) in INTEGERS {
        integer(&mut out, name, signed, width);
        markers(&mut out, name, width);
    }
    out
}

fn list(arity: usize, part: impl Fn(usize) -> String) -> String {
    (0..arity).map(part).collect::<Vec<_>>().join(", ")
}

fn extend(out: &mut String, arity: usize, name: &str, methods: &str) {
    let bounded = list(arity, |i| format!("A{i}: {name}"));
    let params = list(arity, |i| format!("A{i}"));
    let this = format!("Tuple{arity}<{params}>");
    writeln!(out, "\nextend<{bounded}> {this}: {name} {{\n{methods}}}").unwrap();
}

/// The block that gives a tuple the marker its elements have.
fn marker_block(out: &mut String, arity: usize, name: &str) {
    let bounded = list(arity, |i| format!("A{i}: {name}"));
    let params = list(arity, |i| format!("A{i}"));
    writeln!(
        out,
        "unsafe extend<{bounded}> Tuple{arity}<{params}>: {name} {{}}"
    )
    .expect("writing to a string");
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
    let mut out = String::from(
        "//! Tuples.\n\
         import pkg.mem.FromBytes\n\
         import pkg.mem.IntoBytes\n\
         import pkg.mem.TryFromBytes\n\
         import pkg.mem.Unaligned\n",
    );
    for arity in 1..=CONFORMING {
        for marker in ["FromBytes", "IntoBytes", "TryFromBytes", "Unaligned"] {
            marker_block(&mut out, arity, marker);
        }
    }
    for arity in 1..=LONGEST {
        let fields = list(arity, |i| format!("pub A{i}"));
        let moved = list(arity, |i| format!("A{i}: ?Copyable"));
        writeln!(out, "\nstruct Tuple{arity}<{moved}>({fields})").unwrap();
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
    fs::write(folder.join("num.mote"), num()).expect("the output folder is writable");
}
