//! Layouts agree with what a C compiler makes of the same shapes.
//!
//! Each type is written as a C type with its members in memory order, followed
//! by assertions of its size, alignment and offsets. A tagged enum is a union
//! of structs that start with the tag. The C file only has to compile.
//!
//! The compilers are `zig cc`, which must be on the path, for every target,
//! and MSVC for Windows on Windows.

mod support;

#[path = "support/generate.rs"]
mod generate;

use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use generate::Case;
use mote_base::Target;
use mote_layout::{Fields, Layout, Variants};
use support::Package;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Compiler {
    Clang,
    #[cfg_attr(not(windows), allow(dead_code))]
    Msvc,
}

/// The C spelling of a primitive, if it takes any space.
fn primitive(name: &str, compiler: Compiler) -> Option<&'static str> {
    let msvc = compiler == Compiler::Msvc;
    Some(match name {
        "Null" | "Never" => return None,
        "Bool" => "_Bool",
        "Char" | "UInt32" => "unsigned int",
        "Int8" => "signed char",
        "Int16" => "short",
        "Int32" => "int",
        "Int64" | "Int" => "long long",
        "UInt8" => "unsigned char",
        "UInt16" => "unsigned short",
        "UInt64" => "unsigned long long",
        "Int128" => "__int128",
        "UInt128" => "unsigned __int128",
        // The MSVC tested here targets 64 bits.
        "ISize" if msvc => "__int64",
        "USize" if msvc => "unsigned __int64",
        "ISize" => "__INTPTR_TYPE__",
        "USize" => "__UINTPTR_TYPE__",
        "Float32" => "float",
        "Float" | "Float64" => "double",
        "String" => "void *",
        other => panic!("no C type for {other}"),
    })
}

struct Writer<'a> {
    package: &'a Package,
    target: Target,
    compiler: Compiler,
    cases: BTreeMap<&'a str, &'a Case>,
    text: String,
}

impl Writer<'_> {
    fn layout(&self, name: &str) -> std::sync::Arc<Layout> {
        self.package.layout(name, self.target)
    }

    /// The C type of a field, if it takes any space.
    fn spelling(&self, name: &str) -> Option<String> {
        if self.cases.contains_key(name) {
            (self.layout(name).size > 0).then(|| name.to_string())
        } else {
            primitive(name, self.compiler).map(str::to_string)
        }
    }

    fn assert(&mut self, condition: String) {
        let line = format!(
            "_Static_assert({condition}, \"{}\");",
            condition.replace('"', "")
        );
        writeln!(self.text, "{line}").expect("a string");
    }

    fn measure(&mut self, ty: &str, size: u64, align: u64) {
        let align_of = match self.compiler {
            Compiler::Clang => "_Alignof",
            Compiler::Msvc => "__alignof",
        };
        self.assert(format!("sizeof({ty}) == {size}"));
        self.assert(format!("{align_of}({ty}) == {align}"));
    }

    fn offset(&mut self, ty: &str, member: usize, expected: u64) {
        let offset = match self.compiler {
            Compiler::Clang => format!("__builtin_offsetof({ty}, f{member})"),
            Compiler::Msvc => format!("(unsigned __int64)&((({ty} *)0)->f{member})"),
        };
        self.assert(format!("{offset} == {expected}"));
    }

    /// The members of a struct, in memory order.
    fn members<'f>(&self, fields: &'f Fields, types: &'f [String]) -> Vec<(usize, String)> {
        let mut order: Vec<usize> = (0..types.len()).collect();
        order.sort_by_key(|&at| fields.memory_index[at]);
        order
            .into_iter()
            .filter_map(|at| Some((at, self.spelling(&types[at])?)))
            .collect()
    }

    /// Declares `name` with leading members written out, then the fields, and
    /// asserts their offsets. Returns whether C has such a struct.
    fn structure(&mut self, name: &str, lead: &str, fields: &Fields, types: &[String]) -> bool {
        let members = self.members(fields, types);
        if lead.is_empty() && members.is_empty() {
            return false;
        }
        let body: String = members
            .iter()
            .map(|(at, ty)| format!(" {ty} f{at};"))
            .collect();
        writeln!(self.text, "typedef struct {{{lead}{body} }} {name};").expect("a string");
        for (at, _) in members {
            self.offset(name, at, fields.offsets[at]);
        }
        true
    }

    fn case(&mut self, case: &Case) {
        let layout = self.layout(&case.name);
        if layout.size == 0 {
            return;
        }
        let name = case.name.as_str();
        match &layout.variants {
            Variants::Single => {
                self.structure(name, "", &layout.fields, &case.variants[0]);
            }
            Variants::Tagged { .. } if case.is_c_like() => {
                let values: Vec<String> = (0..case.variants.len())
                    .map(|at| match case.discriminants.get(at) {
                        Some(value) => format!(" {name}_V{at} = {value}"),
                        None => format!(" {name}_V{at}"),
                    })
                    .collect();
                writeln!(self.text, "typedef enum {{{} }} {name};", values.join(","))
                    .expect("a string");
            }
            Variants::Tagged { tag, variants } => {
                let tag = match tag.bits {
                    8 => " unsigned char tag;",
                    16 => " unsigned short tag;",
                    _ => " unsigned int tag;",
                };
                let mut members = format!(" struct {{{tag} }} tag;");
                for (at, (variant, types)) in variants.iter().zip(&case.variants).enumerate() {
                    let inner = format!("{name}_V{at}");
                    self.structure(&inner, tag, &variant.fields, types);
                    write!(members, " {inner} v{at};").expect("a string");
                }
                writeln!(self.text, "typedef union {{{members} }} {name};").expect("a string");
            }
            Variants::Niche { variants, .. } => {
                let mut members = String::new();
                for (at, (variant, types)) in variants.iter().zip(&case.variants).enumerate() {
                    let inner = format!("{name}_V{at}");
                    // Where the variant starts beside the niche.
                    let start = self
                        .members(&variant.fields, types)
                        .first()
                        .map_or(0, |&(at, _)| variant.fields.offsets[at]);
                    let lead = match start {
                        0 => String::new(),
                        _ => format!(" unsigned char lead[{start}];"),
                    };
                    let takes_space = !self.members(&variant.fields, types).is_empty();
                    if takes_space && self.structure(&inner, &lead, &variant.fields, types) {
                        write!(members, " {inner} v{at};").expect("a string");
                    }
                }
                writeln!(self.text, "typedef union {{{members} }} {name};").expect("a string");
            }
        }
        self.measure(name, layout.size, layout.align);
    }
}

fn c_source(package: &Package, target: Target, compiler: Compiler, cases: &[Case]) -> String {
    let mut writer = Writer {
        package,
        target,
        compiler,
        cases: cases.iter().map(|c| (c.name.as_str(), c)).collect(),
        text: String::new(),
    };
    for name in [
        "Bool", "Char", "Int8", "Int16", "Int32", "Int64", "ISize", "USize", "Float32", "Float",
        "String",
    ] {
        let spelling = primitive(name, compiler).expect("a sized type");
        let layout = writer.layout(name);
        writer.measure(spelling, layout.size, layout.align);
    }
    if compiler == Compiler::Clang {
        let layout = writer.layout("Int128");
        writer.measure("__int128", layout.size, layout.align);
    }
    let view = writer.layout("StrSlice");
    writeln!(
        writer.text,
        "typedef struct {{ long long f0; void *f1; }} View;"
    )
    .expect("a string");
    writer.measure("View", view.size, view.align);
    for case in cases {
        writer.case(case);
    }
    writer.text
}

fn scratch() -> PathBuf {
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(&folder).expect("a scratch folder");
    folder
}

/// Runs a compiler and returns the start of what it printed on failure.
fn compile(mut command: Command) -> Result<(), String> {
    let output = command
        .current_dir(scratch())
        .output()
        .map_err(|e| format!("cannot run {:?}: {e}", command.get_program()))?;
    if output.status.success() {
        return Ok(());
    }
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    Err(text.lines().take(20).collect::<Vec<_>>().join("\n"))
}

/// The name `zig` gives a target.
fn zig_target(target: Target) -> &'static str {
    match target {
        // C layout does not depend on the host of a wasm module.
        Target::Wasm32Browser | Target::Wasm32BrowserThreads => "wasm32-freestanding",
        other => other.spec().triple,
    }
}

#[test]
fn layouts_agree_with_zig_cc() {
    let cases = generate::cases(3, 500, true);
    let package = Package::new(&generate::source(&cases));
    assert_eq!(package.errors(), Vec::<String>::new());
    let mut failures = Vec::new();
    for target in Target::ALL {
        let triple = target.spec().triple;
        let file = format!("zig-{triple}.c");
        let text = c_source(&package, target, Compiler::Clang, &cases);
        fs::write(scratch().join(&file), text).expect("a C file");
        let mut command = Command::new("zig");
        command
            .args([
                "cc",
                "-target",
                zig_target(target),
                "-nostdlib",
                "-std=c11",
                "-c",
            ])
            .arg(&file)
            .args(["-o", &format!("zig-{triple}.o")])
            .env("ZIG_LOCAL_CACHE_DIR", scratch().join("zig-cache"));
        if let Err(error) = compile(command) {
            failures.push(format!("{triple}:\n{error}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The newest `cl.exe` of the Visual Studio installation.
#[cfg(windows)]
fn msvc() -> PathBuf {
    let programs = std::env::var_os("ProgramFiles(x86)").expect("a program folder");
    let vswhere = PathBuf::from(programs).join("Microsoft Visual Studio/Installer/vswhere.exe");
    let output = Command::new(&vswhere)
        .args(["-latest", "-products", "*", "-find"])
        .arg(r"VC\Tools\MSVC\**\bin\Hostx64\x64\cl.exe")
        .output()
        .expect("vswhere runs");
    let found = String::from_utf8_lossy(&output.stdout);
    let newest = found.lines().last().expect("Visual Studio has cl.exe");
    PathBuf::from(newest)
}

#[cfg(windows)]
#[test]
fn layouts_agree_with_msvc() {
    // MSVC has no 128 bit integers.
    let cases = generate::cases(4, 500, false);
    let package = Package::new(&generate::source(&cases));
    assert_eq!(package.errors(), Vec::<String>::new());
    let text = c_source(&package, Target::X86_64WindowsMsvc, Compiler::Msvc, &cases);
    fs::write(scratch().join("msvc.c"), text).expect("a C file");
    let mut command = Command::new(msvc());
    command.args(["/nologo", "/std:c11", "/c", "msvc.c", "/Fomsvc.obj"]);
    compile(command).unwrap_or_else(|error| panic!("{error}"));
}
