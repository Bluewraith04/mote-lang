//! The same program on the JIT, as a built executable and as a Wasm module
//! gives the same output, error output and exit status.

mod support;

use std::fs;

use support::{
    Ran, build_native, build_wasm, jit, mote, mote_in, program, run_file, run_wasm, scratch, text,
};

/// Programs that start and end.
const PROGRAMS: [&str; 67] = [
    "branch_values",
    "class_traits",
    "classes",
    "weak_references",
    "unmanaged_references",
    "arenas",
    "arena_lists",
    "move_only_lists",
    "move_only_maps",
    "map_hasher",
    "wide_return",
    "wide",
    "wide_call",
    "wide_ops",
    "heap",
    "unsafe_memory",
    "slices",
    "fault_slice",
    "fault_boundary",
    "comptime",
    "derive",
    "derive_shapes",
    "reflect",
    "construct",
    "variant_field",
    "derivable",
    "hello",
    "structs",
    "enums",
    "arithmetic",
    "control",
    "numbers",
    "exit_code",
    "fault_overflow",
    "fault_divide",
    "fault_shift",
    "fault_multiply",
    "fault_unsigned",
    "fault_negate",
    "fault_remainder",
    "fault_min_divide",
    "generics",
    "traits",
    "operators",
    "optionals",
    "fault_unwrap_null",
    "tuples",
    "arrays",
    "iteration",
    "printing",
    "indexing",
    "builtin_methods",
    "main_result",
    "fault_index",
    "patterns",
    "declarations",
    "local_items",
    "closures",
    "closure_methods",
    "closure_owning",
    "drop_order",
    "fn_constants",
    "dyn_values",
    "dyn_functions",
    "dyn_downcast",
    "dyn_generics",
    "asserts",
];

/// Runs `name` on all three back ends.
#[track_caller]
fn on_all(name: &str) -> (Ran, Ran, Ran) {
    on_all_in(name, "targets")
}

/// Runs `name` on all three back ends in a folder of its own under `prefix`.
#[track_caller]
fn on_all_in(name: &str, prefix: &str) -> (Ran, Ran, Ran) {
    let folder = scratch(&format!("{prefix}-{name}"));
    let cache = folder.join("cache");
    let jit = jit(name, &cache);
    let native = run_file(&build_native(name, &folder, &cache));
    let wasm = run_wasm(&build_wasm(name, &folder, &cache));
    (jit, native, wasm)
}

#[test]
fn slices_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("slices");
    assert_eq!(
        jit.stdout, "hello\nworld\nne\nslices ok\n",
        "{}",
        jit.stderr
    );
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn raw_memory_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("unsafe_memory");
    assert_eq!(jit.stdout, "first\nsecond\nunsafe ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn the_heap_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("heap");
    assert_eq!(jit.stdout, "heap ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

/// Runs `name` on all three back ends with unsafe code checked.
#[track_caller]
fn on_all_checked(name: &str) -> (Ran, Ran, Ran) {
    let folder = scratch(&format!("checked-{name}"));
    let cache = folder.join("cache");
    let source = program(name);
    let build = |file: &str, target: &[&str]| {
        let output = folder.join(file);
        let written = format!("--output={}", text(&output));
        let mut args = vec!["build", text(&source), "--check-unsafe", &written];
        args.extend(target);
        let built = mote(&args, &cache);
        assert_eq!(built.status, Some(0), "{}", built.stderr);
        output
    };
    let native = build(&format!("{name}{}", std::env::consts::EXE_SUFFIX), &[]);
    let wasm = build(&format!("{name}.wasm"), &["--target=wasm32-wasi"]);
    (jit(name, &cache), run_file(&native), run_wasm(&wasm))
}

#[test]
fn checked_unsafe_code_faults_the_same_on_the_three_back_ends() {
    for (name, message) in [
        ("fault_double_free", "fault: double free\n"),
        ("fault_invalid_free", "fault: invalid free\n"),
        ("fault_heap_corruption", "heap corruption after the block"),
        ("fault_misaligned", "fault: misaligned pointer access"),
        (
            "fault_pointer_arithmetic",
            "pointer arithmetic out of its allocation",
        ),
    ] {
        let (jit, native, wasm) = on_all_checked(name);
        assert_eq!(jit.status, Some(101), "{}", jit.stderr);
        assert_eq!(jit.stdout, "");
        assert!(jit.stderr.contains(message), "{}", jit.stderr);
        assert_eq!(jit, native);
        assert_eq!(jit, wasm);
    }
}

#[test]
fn a_checked_program_reports_the_blocks_it_does_not_free() {
    let (jit, native, wasm) = on_all_checked("leak_report");
    assert_eq!(jit.status, Some(0), "{}", jit.stderr);
    assert_eq!(jit.stderr, "leak: 2 raw blocks, 48 bytes\n");
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
    let folder = scratch("unchecked-leak");
    let cache = folder.join("cache");
    let source = program("leak_report");
    let release = mote(&["run", text(&source), "--release"], &cache);
    assert_eq!(release.stderr, "");
    for name in ["heap", "unsafe_memory"] {
        let (jit, native, wasm) = on_all_checked(name);
        assert_eq!(jit.stderr, "", "{name}");
        assert_eq!(jit, native);
        assert_eq!(jit, wasm);
    }
}

#[test]
fn a_bad_slice_faults_the_same_on_the_jit_the_executable_and_wasm() {
    for (name, message) in [
        ("fault_slice", "range 2..5 out of bounds for length 3"),
        ("fault_boundary", "byte index 1 is not a char boundary"),
    ] {
        let (jit, native, wasm) = on_all(name);
        assert_eq!(jit.stdout, "before\n");
        assert!(jit.stderr.contains(message), "{}", jit.stderr);
        assert_eq!(jit, native);
        assert_eq!(jit, wasm);
    }
}

#[test]
fn hello_world_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("hello");
    assert_eq!(jit.stdout, "hello\n");
    assert_eq!(jit.status, Some(0));
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn structs_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("structs");
    assert_eq!(jit.stdout, "structs ok\n");
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn enums_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("enums");
    assert_eq!(jit.stdout, "enums ok\n");
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn arithmetic_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("arithmetic");
    assert_eq!(jit.stdout, "arithmetic ok\n");
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn generics_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("generics");
    assert_eq!(jit.stdout, "generics ok\n");
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn traits_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("traits");
    assert_eq!(jit.stdout, "traits ok\n");
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn operators_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("operators");
    assert_eq!(jit.stdout, "operators ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn drops_run_in_the_same_order_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("drop_order");
    let expected = "-- scopes, drop 3, end, drop 2, drop 1, \
        -- moves, eat 5, drop 5, look 4, drop 4, \
        -- moves, look 4, drop 5, drop 4, \
        -- temporaries, look 6, drop 6, drop 7, drop 8, end, \
        -- parameters, drop 11, drop 10, drop 9, \
        -- assigned, drop 12, end, drop 13, \
        -- early, drop 15, drop 14, drop 14, \
        -- loops, turn, drop 16, drop 16, drop 16, \
        -- aggregates, end, drop 20, drop 21, drop whole, drop 19, drop 17, drop 18, \
        -- partly, eat 22, drop 22, end, drop 23, \
        -- matched, look 24, drop 24, after, eat 25, drop 25, end, drop 26, \
        -- replaced, drop 27, end, drop 28, \
        -- with, inside, close 2, close 1, \
        -- either, eat 29, drop 29, eat 30, drop 30, \
        -- leftovers, eat 31, drop 31, drop 32, drop 33, \
        eat 34, drop 34, end, drop 35, eat 37, drop 37, end, drop 36, \
        eat 42, drop 42, drop 41, drop 43, eat 45, drop 45, drop 44, drop 46";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(", "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn closures_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("closures");
    let expected = "101 42 7 3001 2 10 12 102 103 200 8 25 12 5 5 9 3 7 70 14 102 12";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn owning_closures_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("closure_owning");
    let expected = "6 8 7 101 12 1 2 3 3 10 41 9 hello 5 10 20 dropped \
                    before the end dropped 7 2 3 given drop given kept drop unused \
                    7 14 drop counted";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn fn_constants_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("fn_constants");
    let expected = "8 30 6 101 42 6 4 14 24 18 12 49";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn dyn_functions_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("dyn_functions");
    let expected = "8 5 104 203 1 2 3 3 4 drop 7 called 105 2 4 34 55 end";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn dyn_downcasts_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("dyn_downcast");
    let expected = "true false true false true 4 4 0 9 true 5 drop drop none end";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn a_frame_larger_than_a_page_runs_on_the_three_back_ends() {
    let (jit, native, wasm) = on_all("large_frame");
    assert_eq!(jit.stdout, "4097\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn a_failed_assertion_faults_where_it_is_written() {
    let (jit, native, wasm) = on_all("asserts");
    assert_eq!(jit.stdout, "passed\n", "{}", jit.stderr);
    let report = "fault: assertion failed: x + 1 == 4: the sum\n";
    assert!(jit.stderr.starts_with(report), "{}", jit.stderr);
    assert!(jit.stderr.contains("main.mote:12:5"), "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn dyn_of_generic_types_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("dyn_generics");
    let expected = "6 15 7 abc abc 14 14 42 end";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn dyn_values_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("dyn_values");
    let expected = "2 drop 5 50 end drop 2 2600 square 4 squaresquare circle 3 circlecircle \
                    16 9 27 27 3 ownedowned 16 9";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn closure_methods_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("closure_methods");
    let expected = "8 null 8 -1 2 9 4 null 3 5 4 true 10 -5 true 2 3";
    let lines: Vec<&str> = jit.stdout.lines().collect();
    assert_eq!(lines.join(" "), expected, "{}", jit.stderr);
    assert!(
        jit.stderr
            .starts_with("fault: expect failed: wanted an error: 8\n"),
        "{}",
        jit.stderr
    );
    assert_eq!(jit.status, Some(101));
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn optionals_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("optionals");
    assert_eq!(jit.stdout, "optionals ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn tuples_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("tuples");
    assert_eq!(jit.stdout, "tuples ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn arrays_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("arrays");
    assert_eq!(jit.stdout, "barrays ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn an_index_out_of_bounds_faults_the_same_on_the_three_back_ends() {
    let (jit, native, wasm) = on_all("fault_index");
    assert!(
        jit.stderr
            .contains("fault: index out of bounds: index -1 out of bounds for length 3"),
        "{}",
        jit.stderr
    );
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn iteration_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("iteration");
    assert_eq!(jit.stdout, "iteration ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn printing_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("printing");
    let expected = [
        "0",
        "-12345",
        "-128",
        "255",
        "-9223372036854775808",
        "18446744073709551615",
        "true",
        "é",
        "€",
        "😀",
        "text",
        "(1, -2)",
        "42",
        "'\\n'",
        "5",
        "null",
        "Ok(1)",
        "Err(false)",
        "(1, true)",
        "(1, 'a', 3)",
        "[1, 2, 3]",
        "[]",
        "[(1, false), (2, true)]",
        "true",
        "false",
        "true",
        "missing",
        "true",
    ];
    assert_eq!(
        jit.stdout.lines().collect::<Vec<_>>(),
        expected,
        "{}",
        jit.stderr
    );
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn indexing_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("indexing");
    let expected = [
        "2", "20", "33", "60", "1", "7", "6", "4", "9", "3", "1", "2", "1", "101",
    ];
    assert_eq!(
        jit.stdout.lines().collect::<Vec<_>>(),
        expected,
        "{}",
        jit.stderr
    );
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn methods_of_built_in_types_give_the_same_on_the_three_back_ends() {
    let (jit, native, wasm) = on_all("builtin_methods");
    let expected = "5 -1 -128 127 8 18446744073709551615 -9223372036854775808 3 7 5 12 \
                    null 126 null null null -128 127 -2 -128 null null 200 44 255 \
                    null 9 3 12 true false true false true true 6 false true true";
    assert_eq!(
        jit.stdout.split_whitespace().collect::<Vec<_>>(),
        expected.split_whitespace().collect::<Vec<_>>(),
        "{}",
        jit.stderr
    );
    assert!(jit.stderr.contains("contract violated"), "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn an_error_from_main_is_reported_the_same_on_the_three_back_ends() {
    let (jit, native, wasm) = on_all("main_result");
    assert_eq!(jit.stdout, "10\n20\n");
    assert_eq!(jit.stderr, "error: nothing at 7\n");
    assert_eq!(jit.status, Some(1));
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn unwrapping_null_faults_the_same_on_the_three_back_ends() {
    let (jit, native, wasm) = on_all("fault_unwrap_null");
    assert!(
        jit.stderr.contains("fault: unwrapped null"),
        "{}",
        jit.stderr
    );
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn the_number_of_threads_does_not_change_the_built_file() {
    let folder = scratch("threads");
    let built = ["1", "8"].map(|jobs| {
        let output = folder.join(format!("out-{jobs}.exe"));
        let ran = mote(
            &[
                "build",
                text(&program("traits")),
                &format!("--jobs={jobs}"),
                "--no-object-cache",
                &format!("--output={}", text(&output)),
            ],
            &folder.join(format!("cache-{jobs}")),
        );
        assert_eq!(ran.status, Some(0), "{}", ran.stderr);
        std::fs::read(output).expect("the built file")
    });
    assert!(built[0] == built[1], "the files differ");
}

#[test]
fn integer_and_float_operations_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("numbers");
    assert_eq!(jit.stdout, "numbers ok\n");
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn every_program_gives_the_same_on_the_jit_the_executable_and_wasm() {
    for name in PROGRAMS {
        let (jit, native, wasm) = on_all_in(name, "targets-every");
        assert_eq!(jit, native, "{name}: the executable");
        assert_eq!(jit, wasm, "{name}: wasm");
    }
}

/// The program compares what it evaluates while compiling with what it
/// computes while running.
#[test]
fn compile_time_and_run_time_give_the_same_results_on_the_three_back_ends() {
    let (jit, native, wasm) = on_all("comptime");
    assert_eq!(jit.stdout, "comptime ok\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn a_fault_ends_a_wasm_module_with_status_101_and_the_report_of_the_jit() {
    let folder = scratch("targets-fault-report");
    let wasm = run_wasm(&build_wasm("fault_shift", &folder, &folder.join("cache")));
    assert_eq!(wasm.status, Some(101));
    assert!(
        wasm.stderr
            .starts_with("fault: shift out of range: shift amount 40 out of range\n"),
        "{}",
        wasm.stderr
    );
    assert!(wasm.stderr.contains("main.mote:2:5"), "{}", wasm.stderr);
    assert!(wasm.stderr.contains("= in: pkg.shift"), "{}", wasm.stderr);
}

#[test]
fn exit_ends_a_wasm_module_with_its_status() {
    let folder = scratch("targets-exit");
    let wasm = run_wasm(&build_wasm("exit_code", &folder, &folder.join("cache")));
    assert_eq!(wasm.status, Some(7));
    assert_eq!(wasm.stdout, "");
}

#[test]
fn run_with_the_wasm_target_gives_what_the_jit_gives() {
    for name in ["hello", "structs", "exit_code", "fault_divide"] {
        let cache = scratch(&format!("targets-run-{name}"));
        let wasm = mote(
            &["run", text(&program(name)), "--target=wasm32-wasi"],
            &cache,
        );
        assert_eq!(wasm, jit(name, &cache), "{name}");
    }
}

#[test]
fn a_wasm_module_is_a_valid_module_with_the_wasi_imports_and_exports() {
    let folder = scratch("targets-valid");
    let bytes = fs::read(build_wasm("structs", &folder, &folder.join("cache"))).unwrap();
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0");
    let mut imports = Vec::new();
    let mut exports = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(&bytes) {
        match payload.expect("a module that parses") {
            wasmparser::Payload::ImportSection(section) => {
                for import in section.into_imports() {
                    let import = import.unwrap();
                    imports.push(format!("{}.{}", import.module, import.name));
                }
            }
            wasmparser::Payload::ExportSection(section) => {
                for export in section {
                    exports.push(export.unwrap().name.to_string());
                }
            }
            _ => {}
        }
    }
    assert_eq!(
        imports,
        [
            "wasi_snapshot_preview1.fd_write",
            "wasi_snapshot_preview1.proc_exit"
        ]
    );
    assert_eq!(exports, ["memory", "_start"]);
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
}

#[test]
fn equal_input_gives_a_wasm_module_of_equal_bytes() {
    let a = scratch("targets-determinism-a");
    let b = scratch("targets-determinism-b");
    let first = fs::read(build_wasm("enums", &a, &a.join("cache"))).unwrap();
    let second = fs::read(build_wasm("enums", &b, &b.join("cache"))).unwrap();
    assert_eq!(first, second);
}

#[test]
fn a_program_that_cannot_be_built_stops_the_wasm_build_with_the_message_of_run() {
    for (name, code) in [
        ("error_type", "E2001"),
        ("error_unsupported", "E8775"),
        ("error_no_main", "E5101"),
    ] {
        let folder = scratch(&format!("targets-refused-{name}"));
        let output = folder.join("program.wasm");
        let built = mote(
            &[
                "build",
                text(&program(name)),
                "--target=wasm32-wasi",
                &format!("--output={}", text(&output)),
            ],
            &folder.join("cache"),
        );
        assert_eq!(built.status, Some(1), "{name}");
        assert!(
            built.stderr.starts_with(&format!("error[{code}]")),
            "{name}: {}",
            built.stderr
        );
        assert!(!output.exists(), "{name}: a file was made");
    }
}

/// A type, an operator, operands within the limit and operands past it.
type Limit = (&'static str, &'static str, [&'static str; 4]);

const MAX: &str = "170141183460469231731687303715884105727";
const MIN: &str = "-170141183460469231731687303715884105727 - 1";
const UMAX: &str = "340282366920938463463374607431768211455";
const TWO_63: &str = "9223372036854775808";
const TWO_64: &str = "18446744073709551616";

#[test]
fn a_128_bit_fault_is_the_same_on_the_jit_and_wasm() {
    let limits: [Limit; 13] = [
        ("Int128", "+", ["0", MAX, MAX, "1"]),
        ("Int128", "+", ["0", MIN, MIN, "-1"]),
        ("Int128", "-", [MIN, "-1", MIN, "1"]),
        ("Int128", "-", ["-1", MAX, "-2", MAX]),
        (
            "Int128",
            "*",
            [TWO_63, "-18446744073709551616", TWO_63, TWO_64],
        ),
        ("Int128", "*", [MAX, "-1", MIN, "-1"]),
        ("UInt128", "+", [UMAX, "0", UMAX, "1"]),
        ("UInt128", "-", ["1", "1", "0", "1"]),
        ("UInt128", "*", [TWO_64, TWO_63, TWO_64, TWO_64]),
        ("Int128", "/", [MIN, "1", MIN, "-1"]),
        ("Int128", "%", [MIN, "1", "1", "0"]),
        ("UInt128", "/", ["1", "1", "1", "0"]),
        ("UInt128", "<<", ["1", "127", "1", "128"]),
    ];
    let folder = scratch("targets-wide-limits");
    let cache = folder.join("cache");
    for (number, (ty, operator, [a, b, c, d])) in limits.into_iter().enumerate() {
        let right = if operator == "<<" { "Int" } else { ty };
        let source = folder.join(format!("limit{number}.mote"));
        let output = folder.join(format!("limit{number}.wasm"));
        let program = format!(
            "fn apply(a: {ty}, b: {right}) -> {ty} {{\n    a {operator} b\n}}\n\n\
             fn main() {{\n    let a: {ty} = {a}\n    let b: {right} = {b}\n    \
             println(apply(a, b))\n    let c: {ty} = {c}\n    let d: {right} = {d}\n    \
             println(apply(c, d))\n}}\n"
        );
        fs::write(&source, &program).expect("the source is written");
        let jit = mote(&["run", text(&source)], &cache);
        let built = mote(
            &[
                "build",
                text(&source),
                "--target=wasm32-wasi",
                &format!("--output={}", text(&output)),
            ],
            &cache,
        );
        assert_eq!(built.status, Some(0), "{program}{}", built.stderr);
        assert_eq!(jit.status, Some(101), "{program}{}", jit.stderr);
        assert_eq!(jit.stdout.lines().count(), 1, "{program}{}", jit.stderr);
        assert_eq!(run_wasm(&output), jit, "{program}");
    }
}

#[test]
fn a_conversion_between_a_128_bit_integer_and_a_float_is_refused_for_wasm() {
    let folder = scratch("targets-wide-float");
    let source = folder.join("float.mote");
    let output = folder.join("float.wasm");
    fs::write(
        &source,
        "fn convert(a: Int128) -> Float {\n    a as Float\n}\n\n\
         fn main() {\n    println(convert(1) > 0.5)\n}\n",
    )
    .expect("the source is written");
    let built = mote(
        &[
            "build",
            text(&source),
            "--target=wasm32-wasi",
            &format!("--output={}", text(&output)),
        ],
        &folder.join("cache"),
    );
    assert_eq!(built.status, Some(1), "{}", built.stderr);
    assert!(
        built.stderr.starts_with("error[E8775]")
            && built.stderr.contains("a 128 bit integer and a float"),
        "{}",
        built.stderr
    );
    assert!(!output.exists());
}

/// Builds `name` for `target` and gives the bytes of the file.
#[track_caller]
fn image(name: &str, target: &str, folder: &std::path::Path) -> Vec<u8> {
    let output = folder.join(format!("{name}-{target}"));
    let built = mote(
        &[
            "build",
            text(&program(name)),
            &format!("--target={target}"),
            &format!("--output={}", text(&output)),
        ],
        &folder.join("cache"),
    );
    assert_eq!(built.status, Some(0), "{name} {target}: {}", built.stderr);
    fs::read(&output).expect("the image is written")
}

#[test]
fn linux_images_are_static_elf_executables_with_the_entry_in_the_code() {
    let folder = scratch("targets-elf");
    for target in ["x86_64-linux-musl", "x86_64-linux-gnu"] {
        for name in ["hello", "structs", "fault_shift"] {
            let bytes = image(name, target, &folder);
            assert_eq!(&bytes[..4], b"\x7fELF", "{name}");
            assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 2, "executable");
            assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62, "x86_64");
            let entry = u64::from_le_bytes(bytes[24..32].try_into().unwrap());
            let count = usize::from(u16::from_le_bytes([bytes[56], bytes[57]]));
            let holds_entry = (0..count).any(|i| {
                let at = 64 + 56 * i;
                let word =
                    |o: usize| u64::from_le_bytes(bytes[at + o..at + o + 8].try_into().unwrap());
                let flags = u32::from_le_bytes(bytes[at + 4..at + 8].try_into().unwrap());
                flags & 1 != 0 && word(16) <= entry && entry < word(16) + word(40)
            });
            assert!(holds_entry, "{name}: the entry is outside the code");
            assert_eq!(
                bytes,
                image(name, target, &folder),
                "{name}: not deterministic"
            );
        }
    }
}

#[test]
fn windows_images_are_pe_executables() {
    let folder = scratch("targets-pe");
    let bytes = image("hello", "x86_64-windows-msvc", &folder);
    assert_eq!(&bytes[..2], b"MZ");
    assert_eq!(&bytes[0x40..0x44], b"PE\0\0");
    assert_eq!(bytes, image("hello", "x86_64-windows-msvc", &folder));
}

#[test]
fn a_build_for_a_machine_without_a_back_end_is_refused() {
    let cache = scratch("targets-other");
    let built = mote(
        &[
            "build",
            text(&program("hello")),
            "--target=aarch64-linux-gnu",
        ],
        &cache,
    );
    assert_eq!(built.status, Some(1));
    assert!(built.stderr.starts_with("error[E7005]"), "{}", built.stderr);
}

#[test]
fn run_for_another_machine_and_an_unknown_target_are_refused() {
    let cache = scratch("targets-run-other");
    let other = if cfg!(target_os = "linux") {
        "--target=x86_64-windows-msvc"
    } else {
        "--target=x86_64-linux-musl"
    };
    let ran = mote(&["run", text(&program("hello")), other], &cache);
    assert_eq!(ran.status, Some(3));
    assert!(ran.stderr.starts_with("error[E7005]"), "{}", ran.stderr);
    let unknown = mote(
        &["build", text(&program("hello")), "--target=vax-vms"],
        &cache,
    );
    assert_eq!(unknown.status, Some(3));
    assert!(
        unknown.stderr.starts_with("error[E7001]"),
        "{}",
        unknown.stderr
    );
}

#[test]
fn run_without_a_runner_for_wasm_is_e8611() {
    let folder = scratch("targets-no-runner");
    let empty = folder.join("empty");
    fs::create_dir_all(&empty).unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_mote"))
        .args(["run", text(&program("hello")), "--target=wasm32-wasi"])
        .env("MOTE_CACHE_DIR", folder.join("cache"))
        .env("PATH", &empty)
        .output()
        .unwrap();
    let ran = Ran::of(&output);
    assert_eq!(ran.status, Some(1));
    assert!(ran.stderr.starts_with("error[E8611]"), "{}", ran.stderr);
    assert_eq!(ran.stdout, "");
}

#[test]
fn the_default_wasm_output_is_named_after_the_source() {
    let folder = scratch("targets-default-output");
    let result = mote_in(
        &["build", text(&program("hello")), "--target=wasm32-wasi"],
        &folder.join("cache"),
        Some(&folder),
    );
    assert_eq!(result.status, Some(0), "{}", result.stderr);
    assert!(folder.join("main.wasm").is_file());
}

#[test]
fn derives_give_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("derive");
    let expected = "true\ntrue\nfalse\ntrue\n6760\n6761\n\
        Point { x: 1, y: 2 }\nPoint { x: 0, y: 0 }\nPair(4, true)\nPair(4, true)\n\
        Empty\nCircle(3)\nRect { w: 2, h: 5 }\nRect { w: 2, h: 5 }\n\
        Wrap { value: Point { x: 1, y: 2 } }\nNothing\ntrue\ntrue\ntrue\n\
        217\n6761\n6852\ntrue\nRed\ndeep \"blue\"\n";
    assert_eq!(jit.stdout, expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn reflection_gives_the_same_on_the_jit_the_executable_and_wasm() {
    let (jit, native, wasm) = on_all("reflect");
    let expected = "name\nmote\nretries\n5\nsecret\n7\ntrue\n\
        Empty\n0\nCircle\n1\nRect\n2\n\
        0\nempty\n1\n2\n2\n7\ntrue\nfalse\n";
    assert_eq!(jit.stdout, expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn construction_by_field_gives_the_same_on_all_back_ends() {
    let (jit, native, wasm) = on_all("construct");
    let expected = "6\n2\ntrue\nab\n30\n12\n0\n5\nc\ntrue\n";
    assert_eq!(jit.stdout, expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn a_variant_field_is_read_in_place_and_faults_on_another_variant() {
    let (jit, native, wasm) = on_all("variant_field");
    assert_eq!(jit.stdout, "true\nfalse\n7\n0\na\na\n", "{}", jit.stderr);
    assert!(jit.stderr.contains("contract violated"), "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn a_derivable_body_serves_each_type_on_all_back_ends() {
    let (jit, native, wasm) = on_all("derivable");
    let expected = "pkg.Point x=int y=int\ndescribed\n\
        pkg.Named<Int64> name=n value=int\ndescribed\n\
        pkg.Shape.Rect int int\ndescribed\npkg.Shape.Empty\ndescribed\n\
        pkg.shapes.Account balance=int\ndescribed\npkg.Point x=int y=int\nledger\n1\n";
    assert_eq!(jit.stdout, expected, "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn no_reflection_data_reaches_an_output() {
    let folder = scratch("targets-no-reflection");
    let cache = folder.join("cache");
    let outputs = ["reflect", "derive"].into_iter().flat_map(|program| {
        [
            build_native(program, &folder, &cache),
            build_wasm(program, &folder, &cache),
        ]
    });
    for output in outputs {
        let bytes = std::fs::read(&output).expect("the output is read");
        for name in [
            "FieldInfo",
            "VariantInfo",
            "TypeInfo",
            "DeriveInput",
            "skip",
        ] {
            let found = bytes.windows(name.len()).any(|w| w == name.as_bytes());
            assert!(!found, "`{name}` is in {}", output.display());
        }
    }
}

/// Declarations named like `std` items, without fields, or with const
/// parameters.
#[test]
fn derives_of_unusual_declarations_give_the_same_on_all_back_ends() {
    let (jit, native, wasm) = on_all("derive_shapes");
    assert_eq!(jit.stdout, "true\n".repeat(6), "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

/// Constants, strings and arrays in patterns, `match var` and `let else`.
#[test]
fn patterns_give_the_same_on_all_back_ends() {
    let (jit, native, wasm) = on_all("patterns");
    assert_eq!(jit.stdout, "1\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn field_defaults_give_the_same_on_all_back_ends() {
    let (jit, native, wasm) = on_all("declarations");
    assert_eq!(jit.stdout, "2\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}

#[test]
fn items_inside_blocks_give_the_same_on_all_back_ends() {
    let (jit, native, wasm) = on_all("local_items");
    assert_eq!(jit.stdout, "3\n", "{}", jit.stderr);
    assert_eq!(jit, native);
    assert_eq!(jit, wasm);
}
