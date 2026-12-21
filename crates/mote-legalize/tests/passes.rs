//! The passes on hand-written functions.

use mote_ir::pass::{PassError, run_pipeline};
use mote_ir::text::parse_function;
use mote_ir::verify::verify;
use mote_ir::{Function, Level, Op, Type};
use mote_legalize::legalize;

fn lower(text: &str) -> Function {
    let mut f = parse_function(text).unwrap_or_else(|e| panic!("the text parses: {e:?}"));
    legalize(&mut f, |name, f| {
        assert_eq!(verify(f), vec![], "after {name}");
    })
    .expect("the passes run");
    f
}

const MEMORY: &str = "agg a0 \"Big\" size=24 align=8 memory none [[0:i64, 8:i64, 16:i64]]";
const PAIR: &str = "agg a0 \"Two\" size=16 align=8 regs(0:i64, 8:i64) none [[0:i64, 8:i64]]";

#[test]
fn a_memory_aggregate_parameter_is_an_address() {
    let f = lower(&format!(
        "
func @f(a0) -> i64 level=L1 ptr=64 {{
  {MEMORY}
b0(%0: a0):
  %1: i64 = extract %0, 2
  ret %1
}}
"
    ));
    assert_eq!(f.level, Level::L2);
    assert_eq!(f.sig.params, [Type::Ptr]);
    assert_eq!(f.sig.rets, [Type::I64]);
}

#[test]
fn a_memory_aggregate_result_is_written_through_an_address() {
    let f = lower(&format!(
        "
func @f(i64) -> a0 level=L1 ptr=64 {{
  {MEMORY}
b0(%0: i64):
  %1: a0 = make a0(%0, %0, %0)
  ret %1
}}
"
    ));
    assert_eq!(f.sig.params, [Type::Ptr, Type::I64]);
    assert!(f.sig.rets.is_empty());
}

#[test]
fn a_pair_travels_as_two_scalars() {
    let f = lower(&format!(
        "
func @f(a0) -> a0 level=L1 ptr=64 {{
  {PAIR}
b0(%0: a0):
  %1: i64 = extract %0, 1
  %2: i64 = extract %0, 0
  %3: a0 = make a0(%1, %2)
  ret %3
}}
"
    ));
    assert_eq!(f.sig.params, [Type::I64, Type::I64]);
    assert_eq!(f.sig.rets, [Type::I64, Type::I64]);
    assert!(
        f.insts
            .iter()
            .all(|i| !matches!(i.op, Op::Make { .. } | Op::Extract { .. }))
    );
}

#[test]
fn a_call_passes_aggregates_in_the_form_the_callee_has() {
    let f = lower(&format!(
        "
func @f(a1) -> i64 level=L1 ptr=64 {{
  {PAIR}
  agg a1 \"Big\" size=24 align=8 memory none [[0:i64, 8:i64, 16:i64]]
b0(%0: a1):
  %1: a0 = call @g(%0) : (a1) -> a0
  %2: i64 = extract %1, 0
  ret %2
}}
"
    ));
    let Some(Op::Call { callee, args }) = f
        .insts
        .iter()
        .map(|i| &i.op)
        .find(|o| matches!(o, Op::Call { .. }))
    else {
        panic!("the call is kept");
    };
    assert_eq!(callee.signature().params, [Type::Ptr]);
    assert_eq!(callee.signature().rets, [Type::I64, Type::I64]);
    assert_eq!(args.len(), 1);
}

#[test]
fn memory_aggregates_that_swap_in_a_loop_are_copied_through_staging() {
    let f = lower(&format!(
        "
func @f(a0, a0, i64) -> i64 level=L1 ptr=64 {{
  {MEMORY}
b0(%0: a0, %1: a0, %2: i64):
  br b1(%0, %1, %2)
b1(%3: a0, %4: a0, %5: i64):
  %6: i64 = iconst 0
  %7: i1 = icmp sgt %5, %6
  cond_br %7, b2(), b3()
b2():
  %8: i64 = iconst 1
  %9: i64 = sub %5, %8
  br b1(%4, %3, %9)
b3():
  %10: i64 = extract %3, 0
  ret %10
}}
"
    ));
    let copies = f
        .insts
        .iter()
        .filter(|i| matches!(i.op, Op::Memcpy { .. }))
        .count();
    assert!(
        copies >= 4,
        "each edge copies through a staging slot, found {copies}"
    );
}

#[test]
fn cold_blocks_come_last_and_critical_edges_that_carry_values_are_split() {
    let f = lower(
        "
func @f(i64, i8) -> i64 level=L1 ptr=64 {
b0(%0: i64, %9: i8):
  %8: i8 = iconst 0
  %1: i1 = icmp ne %9, %8
  cond_br %1, b1(), b3(%0)
b1():
  %2: i1 = icmp eq %0, %0
  cond_br %2, b3(%0), b2()
b2() cold:
  fault divide_by_zero %0
b3(%3: i64):
  ret %3
}
",
    );
    let last_warm = f
        .blocks
        .iter()
        .rposition(|b| !b.cold)
        .expect("a warm block");
    let first_cold = f.blocks.iter().position(|b| b.cold).expect("a cold block");
    assert!(last_warm < first_cold);
    for (at, block) in f.blocks.iter().enumerate() {
        let id = mote_ir::BlockId(at as u32);
        let successors = f.successors(id);
        if successors.len() > 1 {
            let term = f.inst(block.term.expect("a terminator"));
            for edge in term.op.edges() {
                let entering = f.predecessors()[edge.block.index()].len();
                assert!(
                    edge.args.is_empty() || entering < 2,
                    "b{at} has a critical edge"
                );
            }
        }
    }
}

#[test]
fn legalizing_a_function_that_is_at_level_l0_is_refused() {
    let mut f = parse_function(
        "
func @f() -> () level=L0 ptr=64 {
b0():
  ret
}
",
    )
    .expect("the text parses");
    let passes: [&dyn mote_ir::pass::Pass; 1] = [&mote_legalize::LowerAbi];
    let error = run_pipeline(&passes, &mut f, |_, _| {}).expect_err("the level is wrong");
    assert!(matches!(error, PassError::WrongLevel { .. }));
}

#[test]
fn the_address_of_a_result_is_returned_until_the_abi_is_lowered() {
    let mut f = parse_function(&format!(
        "
func @f(i64) -> a0 level=L1 ptr=64 {{
  {MEMORY}
b0(%0: i64):
  %1: a0 = make a0(%0, %0, %0)
  ret %1
}}
"
    ))
    .expect("the text parses");
    let passes: [&dyn mote_ir::pass::Pass; 1] = [&mote_legalize::LowerAggregates];
    run_pipeline(&passes, &mut f, |_, _| {}).expect("the pass runs");
    assert_eq!(f.sig.rets, [Type::Ptr]);
    assert_eq!(f.sig.memory_ret, Some((24, 8)));
    assert!(!f.abi_lowered);

    let passes: [&dyn mote_ir::pass::Pass; 1] = [&mote_legalize::LowerAbi];
    run_pipeline(&passes, &mut f, |_, _| {}).expect("the pass runs");
    assert!(f.sig.rets.is_empty());
    assert_eq!(f.sig.memory_ret, None);
    assert_eq!(f.sig.params, [Type::Ptr, Type::I64]);
    assert!(f.abi_lowered);
}

#[test]
fn a_call_gets_a_slot_for_a_result_by_address() {
    let f = lower(&format!(
        "
func @f() -> i64 level=L1 ptr=64 {{
  {MEMORY}
b0():
  %0: a0 = call @g() : () -> a0
  %1: i64 = extract %0, 1
  ret %1
}}
"
    ));
    let Some(Op::Call { callee, args }) = f
        .insts
        .iter()
        .map(|i| &i.op)
        .find(|o| matches!(o, Op::Call { .. }))
    else {
        panic!("the call is kept");
    };
    assert_eq!(callee.signature().params, [Type::Ptr]);
    assert!(callee.signature().rets.is_empty());
    assert_eq!(args.len(), 1);
    assert_eq!(f.slots.len(), 1);
}
