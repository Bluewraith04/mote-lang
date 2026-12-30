//! Passes, and the checks that run between them.

use mote_base::{DUMMY_SPAN, DiagSink, FileId, Span};
use mote_ir::mem2reg::Mem2Reg;
use mote_ir::ownership::InsertOwnership;
use mote_ir::pass::{Pass, PassError, PassInfo, run_pipeline};
use mote_ir::text::{parse_function, print_function};
use mote_ir::verify::{Rule, verify};
use mote_ir::{Function, Level, Op};

fn function(text: &str) -> Function {
    parse_function(text).unwrap_or_else(|e| panic!("the text parses: {e:?}"))
}

const PROMOTABLE: &str = "
func @f(i64) -> i64 level=L1 ptr=64 {
  slot s0 size=8 align=8
b0(%0: i64):
  %1: ptr = slot s0
  store %0, %1, align 8
  %2: i64 = load %1, align 8
  ret %2
}
";

const ESCAPING: &str = "
func @f(i64) -> i64 level=L1 ptr=64 {
  slot s0 size=8 align=8
b0(%0: i64):
  %1: ptr = slot s0
  store %0, %1, align 8
  call @g(%1) : (ptr) -> ()
  %2: i64 = load %1, align 8
  ret %2
}
";

fn slots(f: &Function) -> usize {
    f.insts
        .iter()
        .filter(|i| matches!(i.op, Op::Slot(_)))
        .count()
}

#[test]
fn a_slot_that_holds_one_value_becomes_a_value() {
    let mut f = function(PROMOTABLE);
    run_pipeline(&[&Mem2Reg], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!(slots(&f), 0);
    assert!(f.slots.is_empty());
    assert_eq!(verify(&f), vec![]);
}

#[test]
fn a_slot_whose_address_escapes_stays() {
    let mut f = function(ESCAPING);
    run_pipeline(&[&Mem2Reg], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!(slots(&f), 1);
}

#[test]
fn a_slot_written_on_two_paths_gets_a_block_parameter() {
    let mut f = function(
        "
func @f(i64) -> i64 level=L1 ptr=64 {
  slot s0 size=8 align=8
b0(%0: i64):
  %1: ptr = slot s0
  %2: i1 = icmp eq %0, %0
  cond_br %2, b1(), b2()
b1():
  store %0, %1, align 8
  br b3()
b2():
  %3: i64 = iconst 7
  store %3, %1, align 8
  br b3()
b3():
  %4: i64 = load %1, align 8
  ret %4
}
",
    );
    run_pipeline(&[&Mem2Reg], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!(slots(&f), 0);
    assert!(
        f.blocks
            .iter()
            .any(|b| !b.params.is_empty() && b.params.len() == 1)
    );
    assert_eq!(verify(&f), vec![]);
}

#[test]
fn a_load_before_any_store_keeps_the_slot() {
    let mut f = function(
        "
func @f() -> i64 level=L1 ptr=64 {
  slot s0 size=8 align=8
b0():
  %0: ptr = slot s0
  %1: i64 = load %0, align 8
  ret %1
}
",
    );
    run_pipeline(&[&Mem2Reg], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!(slots(&f), 1);
}

#[test]
fn a_pass_at_the_wrong_level_is_refused() {
    let mut f = function(PROMOTABLE);
    f.level = Level::L0;
    let error = run_pipeline(&[&Mem2Reg], &mut f, |_, _| {}).expect_err("the level is wrong");
    assert!(matches!(
        error,
        PassError::WrongLevel {
            expected: Level::L1,
            found: Level::L0,
            ..
        }
    ));
    assert_eq!(error.diag(DUMMY_SPAN).code().as_str(), "E9061");
}

#[test]
fn the_ownership_pass_moves_a_function_to_the_next_level() {
    let mut f = function(PROMOTABLE);
    f.level = Level::L0;
    run_pipeline(&[&InsertOwnership], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!(f.level, Level::L1);
}

struct Breaks;

impl Pass for Breaks {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "breaks",
            input: Level::L1,
            output: Level::L1,
        }
    }

    fn run(&self, f: &mut Function) {
        for inst in &mut f.insts {
            if let Op::Ret(values) = &mut inst.op {
                values.clear();
            }
        }
    }
}

#[test]
fn a_pass_that_leaves_invalid_ir_is_reported() {
    let mut f = function(PROMOTABLE);
    let error = run_pipeline(&[&Breaks], &mut f, |_, _| {}).expect_err("the result is invalid");
    let PassError::Invalid { after, errors } = &error else {
        panic!("expected an invalid result, found {error:?}");
    };
    assert_eq!(*after, "breaks");
    assert_eq!(errors[0].rule, Rule::Types);
    assert_eq!(error.diag(DUMMY_SPAN).code().as_str(), "E9060");
}

#[test]
fn pass_errors_are_complete_diagnostics() {
    let mut wrong_level = function(PROMOTABLE);
    wrong_level.level = Level::L0;
    let mut invalid = function(PROMOTABLE);
    let errors = [
        run_pipeline(&[&Mem2Reg], &mut wrong_level, |_, _| {}),
        run_pipeline(&[&Breaks], &mut invalid, |_, _| {}),
    ];
    let at = Span::new(FileId::from_u32(0), 0, 1);
    let mut sink = DiagSink::new();
    for error in errors {
        // The sink panics on a diagnostic without a rule or a help line.
        error.expect_err("the pass fails").diag(at).emit(&mut sink);
    }
    assert_eq!(sink.error_count(), 2);
}

#[test]
fn the_observer_sees_each_pass() {
    let mut f = function(PROMOTABLE);
    let mut seen = Vec::new();
    run_pipeline(&[&Mem2Reg, &Mem2Reg], &mut f, |name, _| seen.push(name)).expect("the passes run");
    assert_eq!(seen, ["mem2reg", "mem2reg"]);
}

#[test]
fn the_text_form_round_trips() {
    for text in [PROMOTABLE, ESCAPING] {
        let f = function(text);
        let printed = print_function(&f);
        assert_eq!(function(&printed), f);
        assert_eq!(print_function(&function(&printed)), printed);
    }
}

#[test]
fn flags_and_vector_types_round_trip() {
    let text = "
func @f(i32x4, f64x2) -> ptr memory(16, 8) level=L1 ptr=32 suspends abi {
  slot s0 size=16 align=8
b0(%0: i32x4, %1: f64x2):
  call @g(%0) : (i32x4) -> i64 suspends
  %2: ptr = slot s0
  ret %2
}
";
    let f = function(text);
    assert!(f.suspends && f.abi_lowered);
    assert_eq!(f.sig.memory_ret, Some((16, 8)));
    assert_eq!(
        print_function(&function(&print_function(&f))),
        print_function(&f)
    );
}

/// A local that one path gives away, dropped where its scope ends.
const MOVED_ON_ONE_PATH: &str = "
func @f(i64) -> () level=L0 ptr=64 {
  slot s0 size=8 align=8
b0(%0: i64):
  %1: ptr = slot s0
  own 0
  %2: i1 = icmp eq %0, %0
  cond_br %2, b1(), b2()
b1():
  disown 0
  br b2()
b2():
  drop_value @g(%1) : (ptr) -> () if 0
  disown 0
  ret
}
";

fn drops(f: &Function) -> usize {
    let drop = |op: &Op| matches!(op, Op::DropValue { .. });
    f.insts.iter().filter(|i| drop(&i.op)).count()
}

#[test]
fn a_drop_after_a_move_on_one_path_tests_a_flag() {
    let mut f = function(MOVED_ON_ONE_PATH);
    assert_eq!(function(&print_function(&f)), f);
    run_pipeline(&[&InsertOwnership], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!(slots(&f), 2);
    assert_eq!(f.blocks.len(), 5);
    assert_eq!(drops(&f), 1);
}

#[test]
fn a_drop_of_a_local_that_is_always_there_needs_no_flag() {
    let mut f = function(&MOVED_ON_ONE_PATH.replace("b1():\n  disown 0\n", "b1():\n"));
    run_pipeline(&[&InsertOwnership], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!((slots(&f), f.blocks.len(), drops(&f)), (1, 3, 1));
}

#[test]
fn a_drop_of_a_local_that_is_always_gone_is_removed() {
    let mut f = function(&MOVED_ON_ONE_PATH.replace("  own 0\n", "  own 0\n  disown 0\n"));
    run_pipeline(&[&InsertOwnership], &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!((slots(&f), drops(&f)), (1, 0));
}
