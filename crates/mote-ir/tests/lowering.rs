//! Lowering from the typed tree: what it gives and what it refuses.

mod support;

use mote_base::Target;
use mote_ir::{Op, Type};
use support::Package;

const WIDE: Target = Target::X86_64LinuxGnu;
const NARROW: Target = Target::Wasm32Freestanding;

#[test]
fn a_function_lowers_to_verified_ir() {
    let package = Package::new("fn add(a: Int, b: Int) -> Int { a + b }");
    assert_eq!(package.errors(), Vec::<String>::new());
    let module = package.l0_module(WIDE);
    assert_eq!(module.len(), 1);
    assert_eq!(module.verify(), vec![]);
    let f = module.get("pkg.add").expect("the function");
    assert_eq!(f.sig.params, [Type::I64, Type::I64]);
    assert_eq!(f.sig.rets, [Type::I64]);
}

#[test]
fn addition_checks_for_overflow() {
    let package = Package::new("fn add(a: Int, b: Int) -> Int { a + b }");
    let f = package.l0("pkg.add", WIDE).expect("the function");
    assert!(f.insts.iter().any(|i| matches!(i.op, Op::Overflow(..))));
    assert!(f.insts.iter().any(|i| matches!(i.op, Op::Fault { .. })));
    assert!(f.blocks.iter().any(|b| b.cold));
}

#[test]
fn division_checks_for_zero() {
    let package = Package::new("fn div(a: Int, b: Int) -> Int { a / b }");
    let f = package.l0("pkg.div", WIDE).expect("the function");
    let faults = f
        .insts
        .iter()
        .filter(|i| matches!(i.op, Op::Fault { .. }))
        .count();
    assert!(faults >= 2, "zero and overflow are both checked");
}

#[test]
fn zero_sized_values_have_no_parameters() {
    let package = Package::new("fn f(a: Null, b: Int) -> Null { }");
    let f = package.l0("pkg.f", WIDE).expect("the function");
    assert_eq!(f.sig.params, [Type::I64]);
    assert!(f.sig.rets.is_empty());
}

#[test]
fn a_var_parameter_is_an_address() {
    let package = Package::new("fn bump(var n: Int) { n += 1 }");
    let f = package.l0("pkg.bump", WIDE).expect("the function");
    assert_eq!(f.sig.params, [Type::Ptr]);
}

#[test]
fn pointer_width_follows_the_target() {
    let package = Package::new("fn bump(var n: Int) { n += 1 }");
    let wide = package.l0("pkg.bump", WIDE).expect("the function");
    let narrow = package.l0("pkg.bump", NARROW).expect("the function");
    assert_eq!((wide.pointer_bits, narrow.pointer_bits), (64, 32));
}

#[test]
fn a_call_carries_the_signature_of_the_callee() {
    let package = Package::new("fn one() -> Int { 1 }\nfn two() -> Int { one() + one() }");
    let module = package.l0_module(WIDE);
    assert_eq!(module.verify(), vec![]);
    let f = module.get("pkg.two").expect("the function");
    let calls = f
        .insts
        .iter()
        .filter(|i| matches!(i.op, Op::Call { .. }))
        .count();
    assert_eq!(calls, 2);
}

#[test]
fn string_literals_become_globals() {
    let package = Package::new("import std.sys\nfn main() { let _ = sys.write(1, \"hi\\n\") }");
    assert_eq!(package.errors(), Vec::<String>::new());
    let f = package.l0("pkg.main", WIDE).expect("the function");
    assert_eq!(f.globals.len(), 1);
    assert!(f.globals[0].symbol.starts_with(".str"));
}

#[test]
fn string_patterns_are_refused() {
    let package = Package::new(
        "fn f(s: StrSlice) -> Int {\n    match s {\n        \"a\" => 1\n        _ => 2\n    }\n}",
    );
    let errors = package.errors();
    let lowering = package.lowering_codes(WIDE);
    assert!(
        errors.contains(&"E8775".to_string()) || lowering.contains(&"E8775".to_string()),
        "checker {errors:?}, lowering {lowering:?}"
    );
    assert!(package.l0("pkg.f", WIDE).is_none());
}

#[test]
fn the_remainder_of_floats_is_refused() {
    let package = Package::new("fn f(a: Float, b: Float) -> Float { a % b }");
    let errors = package.errors();
    let lowering = package.lowering_codes(WIDE);
    assert!(
        errors.contains(&"E8775".to_string()) || lowering.contains(&"E8775".to_string()),
        "checker {errors:?}, lowering {lowering:?}"
    );
}

#[test]
fn a_function_with_type_errors_gives_no_ir() {
    let package = Package::new("fn f() -> Int { true }");
    assert!(!package.errors().is_empty());
    assert!(package.l0("pkg.f", WIDE).is_none());
}
