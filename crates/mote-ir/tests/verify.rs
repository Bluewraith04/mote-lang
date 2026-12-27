//! One broken function for each rule the verifier enforces.

use mote_ir::text::parse_function;
use mote_ir::verify::{Rule, verify};

fn rules(text: &str) -> Vec<Rule> {
    let function =
        parse_function(text).unwrap_or_else(|e| panic!("the text parses: {e:?}\n{text}"));
    verify(&function).iter().map(|e| e.rule).collect()
}

#[track_caller]
fn rejects(text: &str, rule: Rule) {
    let found = rules(text);
    assert!(
        found.contains(&rule),
        "expected {rule:?}, found {found:?}\n{text}"
    );
}

#[test]
fn a_correct_function_passes() {
    let text = "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  %1: i64 = add %0, %0
  ret %1
}
";
    assert_eq!(rules(text), vec![]);
}

#[test]
fn an_unreachable_block_is_a_structure_error() {
    rejects(
        "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  ret %0
b1():
  ret %0
}
",
        Rule::Structure,
    );
}

#[test]
fn a_use_that_is_not_dominated_is_an_ssa_error() {
    rejects(
        "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  %1: i1 = icmp eq %0, %0
  cond_br %1, b1(), b2()
b1():
  %2: i64 = add %0, %0
  br b3()
b2():
  br b3()
b3():
  ret %2
}
",
        Rule::Ssa,
    );
}

#[test]
fn operands_of_two_types_are_a_type_error() {
    rejects(
        "
func @f(i64, i32) -> i64 level=L0 ptr=64 {
b0(%0: i64, %1: i32):
  %2: i64 = add %0, %1
  ret %2
}
",
        Rule::Types,
    );
}

#[test]
fn a_result_that_differs_from_the_signature_is_a_type_error() {
    rejects(
        "
func @f(i64) -> i32 level=L0 ptr=64 {
b0(%0: i64):
  ret %0
}
",
        Rule::Types,
    );
}

#[test]
fn a_branch_condition_must_be_an_i1() {
    rejects(
        "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  cond_br %0, b1(), b1()
b1():
  ret %0
}
",
        Rule::Types,
    );
}

#[test]
fn a_call_must_match_the_signature_it_names() {
    rejects(
        "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  %1: i64 = call @g(%0, %0) : (i64) -> i64
  ret %1
}
",
        Rule::Calls,
    );
}

#[test]
fn a_fault_in_a_warm_block_is_a_fault_error() {
    rejects(
        "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  fault divide_by_zero %0
}
",
        Rule::Faults,
    );
}

#[test]
fn a_slot_that_is_not_declared_is_a_table_error() {
    rejects(
        "
func @f() -> ptr level=L0 ptr=64 {
b0():
  %0: ptr = slot s3
  ret %0
}
",
        Rule::Tables,
    );
}

#[test]
fn a_cycle_with_two_entries_is_irreducible() {
    rejects(
        "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  %1: i1 = icmp eq %0, %0
  cond_br %1, b1(), b2()
b1():
  cond_br %1, b2(), b3()
b2():
  cond_br %1, b1(), b3()
b3():
  ret %0
}
",
        Rule::Reducibility,
    );
}

#[test]
fn a_loop_with_one_entry_is_reducible() {
    let text = "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  br b1()
b1():
  %1: i1 = icmp eq %0, %0
  cond_br %1, b1(), b2()
b2():
  ret %0
}
";
    assert_eq!(rules(text), vec![]);
}

#[test]
fn an_aggregate_at_machine_level_is_a_level_error() {
    rejects(
        "
func @f(a0) -> () level=L2 ptr=64 {
  agg a0 \"P\" size=8 align=8 regs(0:i64) none [[0:i64]]
b0(%0: a0):
  ret
}
",
        Rule::Level,
    );
}

#[test]
fn an_argument_count_that_differs_from_the_block_is_a_structure_error() {
    rejects(
        "
func @f(i64) -> i64 level=L0 ptr=64 {
b0(%0: i64):
  br b1(%0, %0)
b1(%1: i64):
  ret %1
}
",
        Rule::Structure,
    );
}

#[test]
fn a_function_that_suspends_is_refused_at_machine_level() {
    rejects(
        "
func @f() -> () level=L2 ptr=64 suspends {
b0():
  ret
}
",
        Rule::Level,
    );
}

#[test]
fn a_suspending_function_is_accepted_before_machine_level() {
    let text = "
func @f() -> () level=L1 ptr=64 suspends {
b0():
  call @g() : () -> () suspends
  ret
}
";
    assert_eq!(rules(text), vec![]);
}

#[test]
fn a_call_that_suspends_needs_a_function_that_suspends() {
    rejects(
        "
func @f() -> () level=L1 ptr=64 {
b0():
  call @g() : () -> () suspends
  ret
}
",
        Rule::Calls,
    );
}

#[test]
fn a_call_that_suspends_is_refused_at_machine_level() {
    rejects(
        "
func @f() -> () level=L2 ptr=64 suspends {
b0():
  call @g() : () -> () suspends
  ret
}
",
        Rule::Level,
    );
}

#[test]
fn a_vector_value_is_refused_at_machine_level() {
    rejects(
        "
func @f(i32x4) -> () level=L2 ptr=64 {
b0(%0: i32x4):
  ret
}
",
        Rule::Level,
    );
    let before = "
func @f(i32x4) -> () level=L1 ptr=64 {
b0(%0: i32x4):
  ret
}
";
    assert_eq!(rules(before), vec![]);
}

#[test]
fn a_result_by_address_is_one_pointer() {
    rejects(
        "
func @f() -> i64 memory(8, 8) level=L2 ptr=64 {
b0():
  %0: i64 = iconst 0
  ret %0
}
",
        Rule::Types,
    );
    rejects(
        "
func @f() -> ptr memory(8, 3) level=L2 ptr=64 {
  slot s0 size=8 align=8
b0():
  %0: ptr = slot s0
  ret %0
}
",
        Rule::Types,
    );
}

#[test]
fn a_result_by_address_is_gone_once_the_abi_is_lowered() {
    rejects(
        "
func @f() -> ptr memory(8, 8) level=L2 ptr=64 abi {
  slot s0 size=8 align=8
b0():
  %0: ptr = slot s0
  ret %0
}
",
        Rule::Level,
    );
    let before = "
func @f() -> ptr memory(8, 8) level=L2 ptr=64 {
  slot s0 size=8 align=8
b0():
  %0: ptr = slot s0
  ret %0
}
";
    assert_eq!(rules(before), vec![]);
}

#[test]
fn the_abi_cannot_be_lowered_before_machine_level() {
    rejects(
        "
func @f() -> () level=L1 ptr=64 abi {
b0():
  ret
}
",
        Rule::Level,
    );
}

#[test]
fn a_value_that_is_neither_moved_nor_dropped_is_an_ownership_error() {
    rejects(
        "
func @f(i64) -> () level=L0 ptr=64 {
b0(%0: i64):
  own 0
  %2: i1 = icmp eq %0, %0
  cond_br %2, b1(), b2()
b1():
  disown 0
  br b2()
b2():
  ret
}
",
        Rule::Ownership,
    );
}

#[test]
fn a_value_given_over_a_held_one_is_an_ownership_error() {
    rejects(
        "
func @f() -> () level=L0 ptr=64 {
b0():
  own 0
  own 0
  disown 0
  ret
}
",
        Rule::Ownership,
    );
}

#[test]
fn an_ownership_cell_after_level_l0_is_a_level_error() {
    rejects(
        "
func @f() -> () level=L1 ptr=64 {
b0():
  own 0
  ret
}
",
        Rule::Level,
    );
}
