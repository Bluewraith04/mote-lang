//! Compile time evaluation: faults, limits, staged code, `@when` and the
//! built-ins.

mod support;

use mote_db::Limits;

fn codes(text: &str, limits: Limits) -> Vec<String> {
    let files = vec![("main.mote".to_string(), text.to_string())];
    let found = support::check_with(&files, limits);
    found.into_iter().map(|(_, _, code)| code).collect()
}

/// The codes of a package with this text, under the default limits.
fn check(text: &str) -> Vec<String> {
    codes(text, Limits::default())
}

#[track_caller]
fn passes(text: &str) {
    let found = check(text);
    assert!(found.is_empty(), "{found:?}\n{text}");
}

#[test]
fn every_checked_operator_faults_while_compiling() {
    for expression in [
        "9223372036854775807 + 1",
        "-9223372036854775807 - 2",
        "4611686018427387904 * 2",
        "1 / 0",
        "1 % 0",
        "1 << 64",
        "1 >> 64",
        "-(-9223372036854775807 - 1)",
        "(-9223372036854775807 - 1) / -1",
    ] {
        let text = format!("const VALUE: Int = {expression}\nfn main() {{}}\n");
        assert_eq!(check(&text), ["E6001"], "{expression}");
    }
}

#[test]
fn an_operand_that_is_not_evaluated_does_not_fault() {
    passes(
        "const A: Bool = false && 1 / 0 == 0\nconst B: Bool = true || 1 % 0 == 0\nfn main() {}\n",
    );
}

#[test]
fn a_constant_that_needs_itself_is_a_cycle() {
    assert_eq!(check("const A: Int = A + 1\nfn main() {}\n"), ["E6010"]);
}

#[test]
fn an_evaluation_stops_at_its_step_limit() {
    let text = "fn spin() -> Int {\n    var i = 0\n    while i < 1000 {\n        i += 1\n    }\n    i\n}\n\
                const VALUE: Int = spin()\nfn main() {}\n";
    passes(text);
    let limits = Limits {
        comptime_steps: 100,
        ..Limits::default()
    };
    assert_eq!(codes(text, limits), ["E6002"]);
}

#[test]
fn an_evaluation_stops_at_its_memory_limit() {
    let text = "fn size() -> Int {\n    let buffer: [UInt8; 4096] = [0; 4096]\n    buffer[0] as Int\n}\n\
                const VALUE: Int = size()\nfn main() {}\n";
    passes(text);
    let limits = Limits {
        comptime_memory: 1024,
        ..Limits::default()
    };
    assert_eq!(codes(text, limits), ["E6003"]);
}

#[test]
fn an_evaluation_stops_at_its_depth_limit() {
    let text = "fn down(n: Int) -> Int {\n    if n == 0 { 0 } else { down(n - 1) }\n}\n\
                const VALUE: Int = down(100)\nfn main() {}\n";
    passes(text);
    let limits = Limits {
        comptime_depth: 10,
        ..Limits::default()
    };
    assert_eq!(codes(text, limits), ["E6004"]);
}

#[test]
fn a_loop_is_unrolled_at_most_as_often_as_the_limit_says() {
    let text =
        "fn main() {\n    var sum = 0\n    comptime for k in 0..20 {\n        sum += k\n    }\n}\n";
    passes(text);
    let limits = Limits {
        comptime_unroll: 10,
        ..Limits::default()
    };
    assert_eq!(codes(text, limits), ["E6005"]);
}

#[test]
fn a_branch_that_is_not_selected_is_only_parsed() {
    passes(
        "fn main() {\n    let found: Int = comptime if 1 == 1 { 1 } else { nothing.here() }\n}\n",
    );
}

#[test]
fn a_dependent_branch_is_not_checked_without_an_instance_that_selects_it() {
    let define = "fn pick<T>() -> Int {\n    comptime if @size_of<T>() == 1 {\n        1\n    } else {\n        \
                  @compile_error(\"wide\")\n    }\n}\n";
    passes(&format!(
        "{define}fn main() {{\n    let a = pick<Int8>()\n}}\n"
    ));
}

#[test]
fn every_key_of_a_condition_is_known() {
    passes(
        "@when(os = \"linux\", arch = \"x86_64\", abi = \"gnu\", pointer_width = 64)\n\
         fn a() {}\n\
         @when(endian = \"little\", cpu = \"x86-64-v2\", profile = \"debug\")\n\
         fn b() {}\n\
         @when(@any(os = \"linux\", os = \"macos\"), @not(os = \"browser\"), @all(os = \"windows\"))\n\
         fn c() {}\n\
         @when(target = \"x86_64-linux-gnu\")\n\
         fn d() {}\n\
         fn main() {}\n",
    );
}

#[test]
fn a_part_that_a_condition_removes_is_not_resolved() {
    passes(
        "@when(@not(@any(os = \"linux\", os = \"windows\", os = \"macos\")))\n\
         fn gone() -> Missing {}\n\
         fn main() {\n    let found = 1\n}\n",
    );
}

#[test]
fn the_layout_built_ins_agree_with_the_layout_of_the_type() {
    passes(
        "struct Padded {\n    a: UInt8\n    b: UInt64\n}\n\
         struct Plain {\n    a: UInt32\n    b: UInt32\n}\n\
         enum Choice {\n    One\n    Two\n}\n\
         const CHECKS: Bool = checks()\n\
         fn checks() -> Bool {\n\
         @compile_assert(@size_of<Int>() == 8, \"held\")\n\
         @compile_assert(@align_of<Int32>() == 4, \"held\")\n\
         @compile_assert(@size_of<Padded>() == 16, \"held\")\n\
         @compile_assert(@has_padding<Padded>(), \"held\")\n\
         @compile_assert(!@has_padding<Plain>(), \"held\")\n\
         @compile_assert(!@has_indirections<Plain>(), \"held\")\n\
         @compile_assert(!@has_indirections<[UInt16; 3]>(), \"held\")\n\
         @compile_assert(@has_indirections<String>(), \"held\")\n\
         @compile_assert(@offset_of<Plain>(\"b\") == 4, \"held\")\n\
         @compile_assert(@size_of<[UInt16; 3]>() == 6, \"held\")\n\
         @compile_assert(@size_of<Choice>() == 4, \"held\")\n\
         @compile_assert(@size_of<(Int8, Int8)>() == 2, \"held\")\n\
         @compile_assert(@implements<Int, Ord>(), \"held\")\n\
         @compile_assert(!@implements<Plain, Ord>(), \"held\")\n\
         true\n}\n\
         fn main() {}\n",
    );
}

#[test]
fn a_condition_on_const_parameters_outside_a_function_is_refused() {
    for item in [
        "struct S<const N: USize> where { N > 1 } {}",
        "struct S {}\nextend S where { 1 > 0 } {}",
    ] {
        assert_eq!(
            check(&format!("{item}\nfn main() {{}}\n")),
            ["E8775"],
            "{item}"
        );
    }
}

#[test]
fn a_condition_that_is_not_arithmetic_is_computed_in_a_length() {
    passes(
        "const SIDE: Int = 3\nfn main() {\n    let a: [Int; if SIDE > 2 { 2 } else { 1 }] = [1, 2]\n}\n",
    );
}

#[test]
fn a_length_without_a_value_is_reported() {
    let define = "struct S<const N: USize> {\n    a: [Int; N - 1]\n}\n";
    assert_eq!(
        check(&format!("{define}fn f(s: S<0>) {{}}\nfn main() {{}}\n")),
        ["E2054"]
    );
}

#[test]
fn a_type_that_needs_its_own_size_is_a_cycle() {
    for text in [
        "struct S {\n    a: [Int; @size_of<S>()]\n}\n",
        "const SIZE: USize = @size_of<S>()\nstruct S {\n    a: [Int; SIZE]\n}\n",
        "fn size() -> [Int; size()] {\n    []\n}\n",
    ] {
        let found = check(&format!("{text}fn main() {{}}\n"));
        assert!(
            found.iter().any(|c| c == "E6010" || c == "E6011"),
            "{found:?}\n{text}"
        );
    }
}

#[test]
fn a_constant_argument_has_the_type_of_its_parameter() {
    let define = "struct S<const N: USize> {}\nstruct I<const N: Int8> {}\nfn flag() -> Bool {\n    true\n}\n\
                  const SIGNED: Int = 4\n";
    let with = |ty: &str| check(&format!("{define}fn f(x: {ty}) {{}}\nfn main() {{}}\n"));
    for (ty, code) in [
        ("S<true>", "E2001"),
        ("S<{ flag() }>", "E2001"),
        ("S<SIGNED>", "E2001"),
        ("S<-1>", "E2054"),
        ("I<128>", "E2054"),
    ] {
        assert_eq!(with(ty), [code], "{ty}");
    }
    for ty in ["S<3>", "S<{ 1 + 2 }>", "I<-1>", "I<{ 1 - 2 }>"] {
        assert!(with(ty).is_empty(), "{ty}: {:?}", with(ty));
    }
    passes(&format!(
        "{define}fn same(x: I<-1>) -> I<{{ 1 - 2 }}> {{\n    x\n}}\nfn main() {{}}\n"
    ));
}

/// A constant that runs `body`, which uses raw memory.
fn raw_memory(body: &str) -> String {
    format!(
        "import std.mem\n\
         import std.mem.Layout\n\
         import std.mem.MaybeUninit\n\
         import std.mem.UnsafeMutablePointer\n\n\
         fn value() -> Int {{\n// SAFETY: the case says what is wrong.\nunsafe {{\n{body}\n}}\n}}\n\n\
         const VALUE: Int = value()\nfn main() {{}}\n"
    )
}

#[test]
fn raw_memory_that_is_used_rightly_runs_while_compiling() {
    let found = check(&raw_memory(
        "let p = UnsafeMutablePointer<Int>.alloc(2)\np.initialize(1)\np.add(1).initialize(2)\n\
         let sum = p.read() + p.add(1).read()\np.free(2)\nsum",
    ));
    assert!(found.iter().all(|code| code.starts_with('W')), "{found:?}");
}

#[test]
fn every_wrong_use_of_memory_is_reported_while_compiling() {
    for body in [
        // A use after free.
        "let p = UnsafeMutablePointer<Int>.alloc(1)\np.initialize(1)\np.free(1)\np.read()",
        // An access outside the allocation.
        "let p = UnsafeMutablePointer<Int>.alloc(1)\np.add(1).read()",
        // A pointer past the end of the allocation.
        "let p = UnsafeMutablePointer<Int>.alloc(1)\nlet _ = p.add(100000)\n0",
        // A read of bytes that were never written.
        "let p = UnsafeMutablePointer<Int>.alloc(1)\np.read()",
        "let slot: MaybeUninit<[Int; 2]> = MaybeUninit.uninit()\nslot.assume_init()[0]",
        // A misaligned access.
        "let p = mem.alloc(Layout { size: 16, align: 16 })\np.add(1).bind_memory<Int>().read()",
        // A second free.
        "let p = UnsafeMutablePointer<Int>.alloc(1)\np.free(1)\np.free(1)\n0",
        // A write to the bytes of a literal.
        "let text = \"abc\"\nlet p = text.as_ptr() as UnsafeMutablePointer<UInt8>\np.write(1)\n0",
        // A free with another layout.
        "let p = UnsafeMutablePointer<Int>.alloc(1)\np.free(100000)\n0",
    ] {
        let mut found = check(&raw_memory(body));
        found.retain(|code| !code.starts_with('W'));
        assert_eq!(found, ["E6021"], "{body}");
    }
}
