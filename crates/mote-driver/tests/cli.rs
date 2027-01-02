//! The command line: the flags, the usage errors and the output formats.

mod support;

use support::{Ran, mote, mote_in, program, scratch, text};

/// `mote` with the arguments in a cache folder of its own.
fn run(test: &str, args: &[&str]) -> Ran {
    let folder = scratch(test);
    mote(args, &folder.join("cache"))
}

/// The refusal of a command line: status 3 and the code on the error stream.
#[track_caller]
fn refused(test: &str, args: &[&str], code: &str) -> Ran {
    let ran = run(test, args);
    assert_eq!(ran.status, Some(3), "{args:?}: {}", ran.stderr);
    assert!(
        ran.stderr.contains(&format!("error[{code}]")),
        "{args:?}: {}",
        ran.stderr
    );
    ran
}

#[test]
fn help_lists_the_commands() {
    let ran = run("cli-help", &["help"]);
    assert_eq!(ran.status, Some(0));
    for word in ["check", "build", "run"] {
        assert!(ran.stdout.contains(word), "{}", ran.stdout);
    }
}

#[test]
fn help_of_a_command_lists_its_flags() {
    let ran = run("cli-help-build", &["help", "build"]);
    assert_eq!(ran.status, Some(0));
    for flag in [
        "--output",
        "--opt",
        "--release",
        "--no-object-cache",
        "--target",
    ] {
        assert!(ran.stdout.contains(flag), "{flag}: {}", ran.stdout);
    }
    let check = run("cli-help-check", &["help", "check"]);
    assert!(!check.stdout.contains("--output"));
}

#[test]
fn the_version_is_printed() {
    let ran = run("cli-version", &["-V"]);
    assert_eq!(ran.status, Some(0));
    assert!(
        ran.stdout.contains(env!("CARGO_PKG_VERSION")),
        "{}",
        ran.stdout
    );
}

#[test]
fn an_unknown_command_is_refused() {
    refused("cli-command", &["frob"], "E8480");
}

#[test]
fn an_unknown_flag_is_refused_with_the_nearest_flag() {
    let ran = refused("cli-flag", &["build", "--relase"], "E8770");
    assert!(ran.stderr.contains("`--release`"), "{}", ran.stderr);
}

#[test]
fn a_flag_with_a_bad_value_is_refused() {
    refused("cli-value", &["build", "--opt=fast", "x"], "E8770");
}

#[test]
fn flags_that_disagree_are_refused() {
    refused(
        "cli-disagree",
        &["build", "--release", "--opt=size", "x"],
        "E8771",
    );
    refused("cli-quiet", &["check", "-q", "-v", "x"], "E8771");
}

#[test]
fn arguments_for_the_program_are_refused() {
    refused("cli-args", &["run", "x", "--", "a"], "E8775");
}

#[test]
fn an_unknown_target_is_refused() {
    refused(
        "cli-target",
        &["check", "--target=nowhere", text(&program("hello"))],
        "E7001",
    );
}

#[test]
fn a_run_for_another_machine_is_refused() {
    refused(
        "cli-other",
        &["run", "--target=aarch64-linux-gnu", text(&program("hello"))],
        "E7005",
    );
}

#[test]
fn check_accepts_a_target_it_cannot_build_for() {
    let ran = run(
        "cli-check-target",
        &[
            "check",
            "--target=aarch64-linux-gnu",
            text(&program("hello")),
        ],
    );
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
}

#[test]
fn check_reports_errors_with_status_one() {
    let ran = run("cli-check-error", &["check", text(&program("error_type"))]);
    assert_eq!(ran.status, Some(1));
    assert!(ran.stderr.contains("error["), "{}", ran.stderr);
}

#[test]
fn an_instance_that_a_dependent_branch_refuses_is_reported() {
    let ran = run(
        "cli-check-instance",
        &["check", text(&program("error_instance"))],
    );
    assert_eq!(ran.status, Some(1));
    assert!(ran.stderr.contains("error[E6060]: wide"), "{}", ran.stderr);
    assert!(
        ran.stderr
            .contains("= note: instantiated here with `T = Int64` at "),
        "{}",
        ran.stderr
    );
}

#[test]
fn the_instantiation_sites_of_an_error_are_listed_outermost_first() {
    let folder = scratch("cli-instantiations");
    let main = folder.join("main.mote");
    let source = "fn narrow<T>() -> Int {\n    comptime if @size_of<T>() == 1 {\n        1\n    \
                  } else {\n        @compile_error(\"wide\")\n    }\n}\n\n\
                  fn outer<U>(value: U) -> Int {\n    narrow<U>()\n}\n\n\
                  fn main() {\n    let a = outer(true)\n    let b = outer(1)\n}\n";
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    let notes: Vec<&str> = ran
        .stderr
        .lines()
        .filter_map(|line| line.trim().strip_prefix("= note: instantiated here with "))
        .collect();
    assert_eq!(notes.len(), 2, "{}", ran.stderr);
    assert!(
        notes[0].starts_with("`U = Int64` at ") && notes[0].ends_with("main.mote:15:13"),
        "{}",
        ran.stderr
    );
    assert!(
        notes[1].starts_with("`T = Int64` at ") && notes[1].ends_with("main.mote:10:5"),
        "{}",
        ran.stderr
    );
    assert!(
        !ran.stderr.contains("in the instance with"),
        "{}",
        ran.stderr
    );
}

#[test]
fn an_error_in_an_instance_that_only_a_constant_reaches_lists_its_calls() {
    let folder = scratch("cli-constant-instantiations");
    let main = folder.join("main.mote");
    let source = "fn narrow<T>() -> Int {\n    comptime if @size_of<T>() == 1 {\n        1\n    \
                  } else {\n        @compile_error(\"wide\")\n    }\n}\n\n\
                  fn outer<U>() -> Int {\n    narrow<U>()\n}\n\n\
                  const N: Int = outer<Int>()\n\nfn main() {\n    let a = N\n}\n";
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    for note in [
        "instantiated here with `U = Int64` at ",
        "instantiated here with `T = Int64` at ",
    ] {
        assert!(ran.stderr.contains(note), "{}", ran.stderr);
    }
}

#[test]
fn a_length_that_an_instance_cannot_compute_is_reported() {
    let ran = run(
        "cli-check-length",
        &["check", text(&program("error_length"))],
    );
    assert_eq!(ran.status, Some(1));
    assert!(ran.stderr.contains("error[E2054]"), "{}", ran.stderr);
}

#[test]
fn a_conflict_with_a_derived_conformance_points_at_the_derive() {
    let folder = scratch("cli-expansion");
    let main = folder.join("main.mote");
    let source = "@derive(Eq)\nstruct P {\n    x: Int\n}\n\nextend P: Eq {\n    \
                  fn eq(self, other: Self) -> Bool {\n        true\n    }\n}\n\nfn main() {}\n";
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    assert!(ran.stderr.contains("error[E3051]"), "{}", ran.stderr);
    assert!(ran.stderr.contains("main.mote:1:9"), "{}", ran.stderr);
}

#[test]
fn a_field_read_by_variant_field_is_not_moved_or_changed() {
    let folder = scratch("cli-variant-field");
    let main = folder.join("main.mote");
    let source = r#"@move_only
struct Handle {
    id: Int
}

extend Handle {
    fn renumber(var self) {
        self.id = 2
    }
}

enum Holder {
    Empty
    Full(Handle)
    Maybe(Handle?)
}

fn keep(move handle: Handle) {}

fn given(move holder: Holder) {
    keep(@variant_field(holder, "Full", 0))
}

fn matched() {
    var holder = Holder.Maybe(Handle { id: 1 })
    let taken = match @variant_field(holder, "Maybe", 0) {
        .Some(found) => found,
        null => Handle { id: 0 },
    }
}

fn changed() {
    let holder = Holder.Full(Handle { id: 1 })
    @variant_field(holder, "Full", 0).renumber()
}

fn written() {
    var holder = Holder.Full(Handle { id: 1 })
    @variant_field(holder, "Full", 0).id = 2
}

fn make() -> Holder {
    .Empty
}

fn temporary() {
    println(@variant_field(make(), "Full", 0).id)
}

fn main() {}
"#;
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    assert!(ran.stderr.contains("error[E6051]"), "{}", ran.stderr);
    for line in [21, 27, 34, 39, 47] {
        let at = format!("main.mote:{line}:");
        assert!(ran.stderr.contains(&at), "{at} {}", ran.stderr);
    }
}

#[test]
fn a_derive_of_bodies_says_what_keeps_it_from_deriving() {
    let folder = scratch("cli-derivable");
    let main = folder.join("main.mote");
    let source = r#"trait Size {
    @derivable
    fn size(self) -> Int {
        var total = 0
        comptime for f in @fields<Self>() {
            total += @field(self, f.name).size()
        }
        total
    }
}

trait Open {
    fn open(self) -> Int
}

struct Hand {
    a: Int
}

extend Hand: Size {}

@derive(Open)
struct A {}

struct Opaque {}

@derive(Size)
struct C {
    inner: Opaque
}

@derivable
fn loose() {}

fn main() {}
"#;
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    for code in ["E3041", "E3110", "E3111", "E2019"] {
        let found = format!("error[{code}]");
        assert!(ran.stderr.contains(&found), "{code} {}", ran.stderr);
    }
}

#[test]
fn a_derive_of_bodies_reads_the_parameters_of_the_trait_and_the_type() {
    let folder = scratch("cli-derivable-parameters");
    let main = folder.join("main.mote");
    // A trait of the program named as one of `std`, a defaulted parameter and
    // a const parameter.
    let source = r#"trait Eq<R = Int> {
    @derivable
    fn same(self) -> Int {
        5
    }
}

extend Bool: Eq {
    fn same(self) -> Int {
        1
    }
}

extend<T, const N: USize> [T; N]: Eq {
    fn same(self) -> Int {
        2
    }
}

@derive(Eq)
struct A<const N: USize> {
    x: Bool
    data: [Int; N]
}

fn main() {
    let a = A { x: true, data: [1, 2] }
    println(a.same())
}
"#;
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["run", text(&main)], &folder.join("cache"));
    assert_eq!(ran.stdout, "5\n", "{}", ran.stderr);

    let source = r#"trait Conv<T> {
    @derivable
    fn conv(self) -> Int {
        1
    }
}

@derive(Conv)
struct A {}

fn main() {}
"#;
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert!(ran.stderr.contains("error[E3110]"), "{}", ran.stderr);
}

#[test]
fn a_derive_extend_sees_the_fields_its_own_module_sees() {
    let folder = scratch("cli-derivable-visibility");
    let write = |name: &str, source: &str| {
        std::fs::write(folder.join(name), source).expect("the file is written");
    };
    let main = folder.join("main.mote");
    write(
        "tr.mote",
        r#"pub trait Peek<R = Int> {
    @derivable
    fn peek(self) -> Int {
        var seen = 0
        comptime for f in @fields<Self>() {
            seen += 1
        }
        seen
    }
}
"#,
    );
    write(
        "a.mote",
        r#"import pkg.tr.Peek

pub struct Account {
    secret: Int
}

extend Account {
    pub fn open() -> Account {
        Account { secret: 7 }
    }
}

@derive
extend Account: Peek<Int> {}
"#,
    );
    write(
        "main.mote",
        r#"import pkg.a.Account
import pkg.tr.Peek

fn count<T: Peek<Int>>(value: T) -> Int {
    value.peek()
}

fn main() {
    println(count(Account.open()))
}
"#,
    );
    let ran = mote(&["run", text(&main)], &folder.join("cache"));
    assert_eq!(ran.stdout, "1\n", "{}", ran.stderr);

    write(
        "main.mote",
        r#"import pkg.a.Account
import pkg.tr.Peek

@derive
extend Account: Peek<Bool> {}

fn main() {}
"#,
    );
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert!(ran.stderr.contains("error[E3110]"), "{}", ran.stderr);
}

#[test]
fn an_adapter_over_a_generic_closure_calls_it_directly() {
    let folder = scratch("cli-adapter");
    let main = folder.join("main.mote");
    let source = "fn twice<F: fn(Int) -> Int>(f: F, n: Int) -> Int {\n    f(f(n))\n}\n\n\
                  fn main() {\n    let k = 3\n    println(twice(|v| v + k, 1))\n}\n";
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(
        &["check", "--emit=ir=l2", text(&main)],
        &folder.join("cache"),
    );
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stdout.contains("call @pkg.main.cl0("), "{}", ran.stdout);
    // The program's own functions come before those of `std`.
    let own = ran.stdout.split("func @std.").next().unwrap_or_default();
    assert!(!own.contains("call_indirect"), "{}", ran.stdout);
}

#[test]
fn a_step_limit_that_is_too_low_is_reported() {
    let file = text(&program("comptime")).to_string();
    let ran = run("cli-steps", &["check", "--comptime-steps=10", &file]);
    assert_eq!(ran.status, Some(1));
    assert!(ran.stderr.contains("error[E6002]"), "{}", ran.stderr);
}

#[test]
fn every_target_reports_what_it_finds_once() {
    let file = text(&program("error_type")).to_string();
    let ran = run("cli-all-targets", &["check", "--all-targets", &file]);
    assert_eq!(ran.status, Some(1));
    assert_eq!(
        ran.stderr.matches("for the target").count(),
        1,
        "{}",
        ran.stderr
    );
    refused(
        "cli-both-targets",
        &["check", "--all-targets", "--target=host", &file],
        "E8771",
    );
}

#[test]
fn check_of_a_clean_program_prints_nothing() {
    let ran = run("cli-check-clean", &["check", text(&program("hello"))]);
    assert_eq!(ran.status, Some(0));
    assert_eq!(ran.stdout, "");
}

#[test]
fn a_warning_does_not_fail_check_unless_denied() {
    let file = text(&program("warning_unused")).to_string();
    let plain = run("cli-warn", &["check", &file]);
    assert_eq!(plain.status, Some(0));
    assert!(plain.stderr.contains("warning[W1002]"), "{}", plain.stderr);
    let denied = run("cli-deny-all", &["check", "--deny-warnings", &file]);
    assert_eq!(denied.status, Some(1), "{}", denied.stderr);
    let lint = run("cli-deny-lint", &["check", "--deny=unused-import", &file]);
    assert_eq!(lint.status, Some(1), "{}", lint.stderr);
    let allowed = run("cli-allow", &["check", "--allow=unused-import", &file]);
    assert_eq!(allowed.status, Some(0));
    assert!(!allowed.stderr.contains("W1002"), "{}", allowed.stderr);
}

#[test]
fn a_syntax_lint_is_set_by_its_name_and_by_its_group() {
    let file = text(&program("warning_operand")).to_string();
    let warned = run("cli-operand", &["check", &file]);
    assert_eq!(warned.status, Some(0), "{}", warned.stderr);
    assert!(warned.stderr.contains("W0040"), "{}", warned.stderr);
    for (index, lint) in ["dangling-operand", "suspicious"].iter().enumerate() {
        let allow = format!("--allow={lint}");
        let allowed = run(
            &format!("cli-operand-allow-{index}"),
            &["check", &allow, &file],
        );
        assert!(!allowed.stderr.contains("W0040"), "{}", allowed.stderr);
        let deny = format!("--deny={lint}");
        let denied = run(
            &format!("cli-operand-deny-{index}"),
            &["check", &deny, &file],
        );
        assert_eq!(denied.status, Some(1), "{}", denied.stderr);
    }
}

#[test]
fn quiet_hides_the_warnings() {
    let file = text(&program("warning_unused")).to_string();
    let ran = run("cli-quiet-warn", &["check", "-q", &file]);
    assert_eq!(ran.status, Some(0));
    assert_eq!(ran.stderr, "");
}

#[test]
fn json_output_is_lines_of_records() {
    let file = text(&program("warning_unused")).to_string();
    let ran = run("cli-json", &["check", "--format=json", &file]);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stdout.contains("mote-diagnostic/1"), "{}", ran.stdout);
    for line in ran.stdout.lines() {
        assert!(line.starts_with('{') && line.ends_with('}'), "{line}");
    }
}

#[test]
fn a_json_build_prints_the_artifact_record() {
    let folder = scratch("cli-json-build");
    let output = folder.join("out.wasm");
    let flag = format!("--output={}", text(&output));
    let ran = mote(
        &[
            "build",
            "--format=json",
            "--target=wasm32-wasi",
            &flag,
            text(&program("hello")),
        ],
        &folder.join("cache"),
    );
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stdout.contains("mote-build/1"), "{}", ran.stdout);
    assert!(ran.stdout.contains("wasm32-wasi"), "{}", ran.stdout);
}

#[test]
fn the_error_limit_cuts_the_report() {
    let file = text(&program("error_type")).to_string();
    let ran = run("cli-limit", &["check", "--error-limit=1", &file]);
    assert_eq!(ran.status, Some(1));
    assert_eq!(ran.stderr.matches("error[").count(), 1, "{}", ran.stderr);
}

#[test]
fn emit_ir_prints_the_program() {
    let ran = run(
        "cli-emit",
        &["check", "--emit=ir=l2", text(&program("hello"))],
    );
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert!(ran.stdout.contains("main"), "{}", ran.stdout);
}

#[test]
fn jobs_are_taken() {
    let ran = run("cli-jobs", &["check", "-j", "2", text(&program("hello"))]);
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
}

#[test]
fn a_bare_file_name_is_read_from_the_current_folder() {
    let folder = scratch("cli-bare-name");
    std::fs::copy(program("hello"), folder.join("main.mote")).expect("the program is copied");
    for command in ["check", "run"] {
        let bare = mote_in(
            &[command, "main.mote"],
            &folder.join("cache"),
            Some(&folder),
        );
        assert_eq!(bare.status, Some(0), "{command}: {}", bare.stderr);
        assert_eq!(bare.stderr, "", "{command}");
    }
}

#[test]
fn a_missing_file_is_an_error() {
    let ran = run("cli-missing", &["check", "no/such/file.mote"]);
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    assert!(ran.stderr.contains("error["), "{}", ran.stderr);
}

#[test]
fn a_flag_set_takes_only_a_fieldless_enum() {
    let folder = scratch("cli-flag-set");
    let main = folder.join("main.mote");
    let source = "import std.flags.FlagSet\n\nfn main() {\n    \
                  let set: FlagSet<Int> = Default.default()\n    println(set.bits())\n}\n";
    std::fs::write(&main, source).expect("the file is written");
    let ran = mote(&["check", text(&main)], &folder.join("cache"));
    assert_eq!(ran.status, Some(1), "{}", ran.stderr);
    assert!(ran.stderr.contains("takes an enum"), "{}", ran.stderr);
}
