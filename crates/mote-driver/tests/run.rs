//! Runs the programs of `tests/programs` with `mote run`.

mod support;

use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use support::{Ran, jit, mote, program, scratch, text};

#[track_caller]
fn passes(name: &str, expected_output: &str) {
    let ran = jit(name, &scratch(&format!("run-{name}")));
    assert_eq!(
        (ran.stdout.as_str(), ran.status),
        (expected_output, Some(0)),
        "{name}: {}",
        ran.stderr
    );
}

/// Whether `name` runs the same at each level, with the same checks at each.
fn same_at_each_level(name: &str) -> bool {
    let path = program(name);
    let cache = scratch(&format!("run-levels-{name}"));
    let at = |level: &str| {
        let args = [
            "run",
            text(&path),
            level,
            "--check-unsafe",
            "--detect-leaks",
        ];
        mote(&args, &cache)
    };
    let debug = at("--opt=debug");
    debug == at("--opt=speed") && debug == at("--opt=size")
}

/// Output, fault sites and drop order are the same at every level.
#[test]
fn every_program_runs_the_same_at_each_optimization_level() {
    let programs = program("hello");
    let folder = programs
        .parent()
        .and_then(|p| p.parent())
        .expect("programs");
    let mut names: Vec<String> = std::fs::read_dir(folder)
        .expect("the programs")
        .map(|entry| entry.expect("a program").file_name())
        .map(|name| name.to_string_lossy().into_owned())
        // The first is random by design; the second is too slow unoptimized.
        .filter(|name| name != "seeded" && name != "memory_torture")
        .collect();
    names.sort();
    let next = AtomicUsize::new(0);
    let differing = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(name) = names.get(next.fetch_add(1, Ordering::Relaxed)) {
                    if !same_at_each_level(name) {
                        differing.lock().expect("no panic").push(name);
                    }
                }
            });
        }
    });
    let differing = differing.into_inner().expect("no panic");
    assert!(differing.is_empty(), "{differing:?}");
}

#[test]
fn a_million_random_allocations_and_drops_leak_nothing() {
    let path = program("memory_torture");
    let flags = ["--opt=speed", "--check-unsafe", "--deny-leaks"];
    let mut args = vec!["run", text(&path)];
    args.extend(flags);
    let ran = mote(&args, &scratch("run-torture"));
    let found = (ran.stdout.as_str(), ran.status);
    assert_eq!(found, ("189600\n", Some(0)), "{}", ran.stderr);
}

#[test]
fn copies_of_a_class_value_name_one_object() {
    passes("classes", "6\n6\na\n7\n12\n0\n3\n1\n7\n");
}

#[test]
fn a_weak_reference_is_empty_once_its_object_is_dropped() {
    let expected = "true\n1\n1\ntrue\n7\n7\n-1\nfalse\ntrue\n101\n1\ntrue\n1\n0\n0\n";
    passes("weak_references", expected);
}

#[test]
fn a_class_takes_type_parameters_derives_and_traits() {
    let expected = "8\ntrue\nfalse\n1\npoint\n5\nfour\n11\n";
    passes("class_traits", expected);
}

#[test]
fn an_unmanaged_reference_is_counted_by_hand() {
    let expected = "kept\n7\n2\n1\ndropped\nafter\n8\ndropped\nend\n";
    passes("unmanaged_references", expected);
}

#[test]
fn an_arena_drops_what_asked_for_it_when_it_is_reset() {
    let expected = "12\n18\nhello\n3\n1999000\ntrue\n2\n1\n0\n12\n5\ntrue\ntrue\n9\n0\n5\n9\nend\n";
    passes("arenas", expected);
}

#[test]
fn a_list_and_a_string_live_in_an_arena() {
    let expected = "100\n104\n5000\ntrue\n1\n3\nabc\n103\nn1\n2\n7\n8\nend\n";
    passes("arena_lists", expected);
}

#[test]
fn lists_maps_and_sets_hold_move_only_values() {
    passes("move_only_lists", "true\n2\n1223\n3\ntrue\ntrue\n");
    passes(
        "move_only_maps",
        "true\n2\n10\ntrue\nfalse\ntrue\n5\n0\n3305\n0\n22\n",
    );
    passes("map_hasher", "42\n7\nok\n");
}

/// A leak report of the program, run with `flags`.
fn leak_run(flags: &[&str]) -> Ran {
    let path = program("leak_cycles");
    let mut args = vec!["run", text(&path)];
    args.extend(flags);
    // Each run has a folder of its own, as the tests run side by side.
    mote(
        &args,
        &scratch(&format!("run-leak_cycles{}", flags.concat())),
    )
}

#[test]
fn a_leaked_cycle_is_reported_by_its_path() {
    let ran = leak_run(&[]);
    assert_eq!((ran.stdout.as_str(), ran.status), ("3\n", Some(0)));
    for path in [
        "leak cycle: Hub.links -> Hub (1 object, ",
        "leak cycle: Ring.next -> Ring (1 object, ",
        "leak cycle: Leaf.parent -> Tree.root -> Leaf (2 objects, ",
        "leak cycle: Node.next -> Node.next -> Node (2 objects, ",
    ] {
        assert!(ran.stderr.contains(path), "{path}: {}", ran.stderr);
    }
}

#[test]
fn a_leak_is_a_json_line_and_can_fail_the_run() {
    let ran = leak_run(&["--format=json", "--deny-leaks"]);
    assert_eq!(ran.status, Some(101), "{}", ran.stderr);
    let line = "{\"schema\": \"mote-leak/1\", \"kind\": \"cycle\", \"types\": [\"Node\"]";
    assert!(ran.stderr.contains(line), "{}", ran.stderr);
}

#[test]
fn a_release_build_reports_no_leaks() {
    let ran = leak_run(&["--profile=speed"]);
    assert_eq!((ran.stderr.as_str(), ran.status), ("", Some(0)));
    let ran = leak_run(&["--profile=speed", "--detect-leaks"]);
    assert!(ran.stderr.contains("leak cycle: "), "{}", ran.stderr);
}

#[test]
fn what_a_shared_place_and_an_arena_refuse_stops_the_run() {
    refused("error_shared_slice", "E4016");
    refused("error_shared_var", "E4015");
    refused("error_shared_lend", "E4015");
    refused("error_shared_match", "E4016");
    refused("error_resurrect", "E4030");
    refused("error_arena_reset", "E4003");
    refused("error_arena_drop", "E4041");
    refused("error_arena_escape", "E4004");
}

#[test]
fn a_weak_reference_to_an_object_nothing_holds_is_warned_of() {
    let ran = jit("dead_weak", &scratch("run-dead_weak"));
    assert_eq!((ran.stdout.as_str(), ran.status), ("false\n", Some(0)));
    assert!(ran.stderr.starts_with("warning[W2005]"), "{}", ran.stderr);
}

#[test]
fn boxes_share_until_one_writes() {
    passes("boxes", "dropped\ndropped\nboxes ok\n");
}

#[test]
fn a_long_chain_of_boxes_is_freed_without_recursion() {
    passes("box_chains", "two\none\nzero\nchains ok\n");
}

#[test]
fn a_branch_that_yields_a_counted_value_keeps_it_alive() {
    let expected = "abc\nabc\nabc\nabc\nabc\nabc\n3\nabc\nabc\nabc\nabc\nabc\n";
    passes("branch_values", expected);
}

#[test]
fn a_write_copies_only_what_is_shared() {
    passes("cow", "cow ok\n");
}

#[test]
fn buffers_give_the_same_results_while_compiling() {
    passes("comptime_buffers", "75\n201905\n203\n25854\ntrue\n");
}

#[test]
fn a_large_copy_is_reported_where_the_lint_is_on() {
    let path = program("large_copy");
    let cache = scratch("run-large-copy");
    let quiet = mote(&["check", text(&path)], &cache);
    assert_eq!((quiet.status, quiet.stderr.as_str()), (Some(0), ""));
    let told = mote(&["check", text(&path), "--warn=large-copy"], &cache);
    assert!(told.stderr.contains("warning[W4005]"), "{}", told.stderr);
}

#[test]
fn lists_share_until_one_writes() {
    passes("lists", "first dropped\nsecond dropped\nlists ok\n");
}

#[test]
fn lists_are_sliced_matched_and_written_in_place() {
    passes("list_views", "dropped\nviews ok\n");
}

#[test]
fn every_list_method_gives_what_it_states() {
    passes("list_methods", "methods ok\n");
}

#[test]
fn hello_world_prints_its_line() {
    passes("hello", "hello\n");
}

#[test]
fn arithmetic_gives_the_expected_results() {
    passes("arithmetic", "arithmetic ok\n");
}

#[test]
fn structs_give_the_expected_results() {
    passes("structs", "structs ok\n");
}

#[test]
fn enums_give_the_expected_results() {
    passes("enums", "enums ok\n");
}

#[test]
fn control_flow_gives_the_expected_results() {
    passes("control", "control ok\n");
}

#[test]
fn generics_give_the_expected_results() {
    passes("generics", "generics ok\n");
}

#[test]
fn compile_time_code_gives_the_expected_results() {
    passes("comptime", "comptime ok\n");
}

#[test]
fn an_expression_in_a_type_gives_the_expected_results() {
    passes("type_expressions", "type expressions ok\n");
}

#[test]
fn a_128_bit_integer_passes_through_a_call() {
    passes("wide_call", "wide call ok\n");
}

#[test]
fn a_128_bit_integer_converts_to_and_from_a_float() {
    passes("wide_float", "wide float done\n");
}

#[test]
fn a_result_of_two_128_bit_integers_is_returned() {
    passes("wide_return", "3\ntrue\n5\n7\n9\n6\n2\n4\n4\n");
}

#[test]
fn exit_ends_the_program_with_its_status() {
    let ran = jit("exit_code", &scratch("run-exit"));
    assert_eq!(ran.status, Some(7));
    assert_eq!(ran.stdout, "");
}

#[test]
fn an_overflow_faults_with_status_101() {
    let ran = jit("fault_overflow", &scratch("run-overflow"));
    assert_eq!(ran.status, Some(101));
    assert!(
        ran.stderr
            .starts_with("fault: integer overflow: addition overflowed\n"),
        "{}",
        ran.stderr
    );
    assert!(ran.stderr.contains("main.mote:2:5"), "{}", ran.stderr);
    assert!(ran.stderr.contains("= in: pkg.add"), "{}", ran.stderr);
}

#[test]
fn a_division_by_zero_faults_with_status_101() {
    let ran = jit("fault_divide", &scratch("run-divide"));
    assert_eq!(ran.status, Some(101));
    assert!(
        ran.stderr.starts_with("fault: division by zero\n"),
        "{}",
        ran.stderr
    );
    assert!(ran.stderr.contains("main.mote:2:5"), "{}", ran.stderr);
}

#[test]
fn a_shift_out_of_range_faults_with_the_amount() {
    let ran = jit("fault_shift", &scratch("run-shift"));
    assert_eq!(ran.status, Some(101));
    assert!(
        ran.stderr
            .starts_with("fault: shift out of range: shift amount 40 out of range\n"),
        "{}",
        ran.stderr
    );
}

#[track_caller]
fn refused(name: &str, code: &str) {
    let ran = jit(name, &scratch(&format!("run-refused-{name}")));
    assert_eq!(ran.status, Some(1), "{name}");
    assert_eq!(ran.stdout, "", "nothing runs: {name}");
    assert!(
        ran.stderr.starts_with(&format!("error[{code}]")),
        "{name}: {}",
        ran.stderr
    );
}

#[test]
fn a_type_error_stops_the_run() {
    refused("error_type", "E2001");
}

#[test]
fn a_construct_the_compiler_does_not_support_stops_the_run() {
    refused("error_unsupported", "E8775");
}

#[test]
fn a_program_without_main_stops_the_run() {
    refused("error_no_main", "E5101");
}

#[test]
fn a_main_with_parameters_stops_the_run() {
    refused("error_main_params", "E5101");
}

#[test]
fn a_generic_function_that_never_stops_instantiating_stops_the_run() {
    refused("error_polymorphic", "E3021");
}

#[test]
fn a_use_of_raw_memory_that_the_layout_refuses_stops_the_run() {
    refused("error_reinterpret", "E4206");
    refused("error_volatile", "E4207");
    refused("error_padding", "E4205");
    refused("error_box_move", "E3010");
    refused("error_padded_marker", "E4205");
}

#[test]
fn a_main_with_type_parameters_stops_the_run() {
    refused("error_generic_main", "E5101");
}

#[test]
fn a_missing_file_stops_the_run() {
    let ran = mote(
        &["run", "tests/programs/none/main.mote"],
        &scratch("run-missing"),
    );
    assert_eq!(ran.status, Some(1));
    assert!(ran.stderr.starts_with("error[E8012]"), "{}", ran.stderr);
}

#[test]
fn an_optimized_run_gives_the_results_of_a_debug_run() {
    for name in [
        "hello",
        "arithmetic",
        "structs",
        "enums",
        "control",
        "generics",
    ] {
        let path = program(name);
        let cache = scratch("run-optimized");
        let debug: Ran = mote(&["run", text(&path), "--opt=debug"], &cache);
        let speed: Ran = mote(&["run", text(&path), "--release"], &cache);
        let size: Ran = mote(&["run", text(&path), "--opt=size"], &cache);
        assert_eq!(debug.status, Some(0), "{name}: {}", debug.stderr);
        assert_eq!(debug, speed, "{name}");
        assert_eq!(debug, size, "{name}");
    }
}

#[test]
fn strings_grow_share_and_give_back_their_memory() {
    passes("strings", "strings ok\n\"a\\tb\"\n");
}

#[test]
fn text_is_searched_split_and_parsed() {
    passes("text_search", "search ok\n");
}

#[test]
fn bytes_are_edited_and_read_as_numbers() {
    passes("bytes", "bytes ok\n");
}

#[test]
fn maps_and_sets_keep_the_order_of_their_keys() {
    passes("maps", "{\"a\": 1, \"b\": 2}{1, 2, 3}\nmaps ok\n");
}

#[test]
fn hashing_takes_its_seed_from_the_process_or_the_environment() {
    let cache = scratch("run-seeded");
    let path = program("seeded");
    let seeded = |seed: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_mote"));
        command
            .args(["run", text(&path)])
            .env("MOTE_CACHE_DIR", &cache);
        match seed {
            Some(seed) => command.env("MOTE_HASH_SEED", seed),
            None => command.env_remove("MOTE_HASH_SEED"),
        };
        Ran::of(&command.output().expect("the mote binary starts"))
    };
    assert_ne!(seeded(None).stdout, seeded(None).stdout);
    assert_eq!(seeded(Some("5")).stdout, "679025700220350242\n");
    let junk = seeded(Some("five"));
    assert_eq!(junk.status, Some(101), "{}", junk.stderr);
    assert!(junk.stderr.contains("MOTE_HASH_SEED"), "{}", junk.stderr);
}
