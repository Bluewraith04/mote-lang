//! Compiles IR written as text and calls the result.

use mote_codegen_cranelift::{CodegenError, Program, RunError, compile};
use mote_ir::text::parse_module;

type Op64 = fn(i64, i64) -> i64;
type Op128 = fn(i128, i128) -> i128;
type Pred64 = fn(i64, i64) -> bool;

fn build(text: &str) -> Program {
    let module = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    compile(&module, &|loc| format!("{}:{}", loc.file, loc.offset))
        .unwrap_or_else(|e| panic!("{e:?}\n{text}"))
}

fn call(program: &Program, name: &str, args: &[i64]) -> i64 {
    program
        .call_i64(name, args)
        .unwrap_or_else(|e| panic!("{e}"))
        .expect("the function gives a value")
}

/// One function of two `i64` parameters whose body is `body` and result `%r`.
fn binary_function(name: &str, body: &str) -> String {
    format!(
        "func @{name}(i64, i64) -> i64 level=L2 ptr=64 abi {{\nb0(%0: i64, %1: i64):\n{body}\n}}\n"
    )
}

#[test]
fn integer_operations_wrap_like_the_machine() {
    let cases: [(&str, Op64); 9] = [
        ("add", i64::wrapping_add),
        ("sub", i64::wrapping_sub),
        ("mul", i64::wrapping_mul),
        ("and", |a, b| a & b),
        ("or", |a, b| a | b),
        ("xor", |a, b| a ^ b),
        ("shl", |a, b| a << (b & 63)),
        ("ashr", |a, b| a >> (b & 63)),
        ("lshr", |a, b| ((a as u64) >> (b & 63)) as i64),
    ];
    for (op, expected) in cases {
        let text = binary_function(op, &format!("  %r: i64 = {op} %0, %1\n  ret %r"));
        let program = build(&text);
        for (a, b) in [(7, 3), (-7, 3), (i64::MAX, 2), (i64::MIN, 1), (0, 5)] {
            assert_eq!(
                call(&program, op, &[a, b]),
                expected(a, b),
                "{op}({a}, {b})"
            );
        }
    }
}

#[test]
fn division_and_remainder() {
    let cases: [(&str, Op64); 4] = [
        ("sdiv", |a, b| a / b),
        ("udiv", |a, b| ((a as u64) / (b as u64)) as i64),
        ("srem", |a, b| a % b),
        ("urem", |a, b| ((a as u64) % (b as u64)) as i64),
    ];
    for (op, expected) in cases {
        let text = binary_function(op, &format!("  %r: i64 = {op} %0, %1\n  ret %r"));
        let program = build(&text);
        for (a, b) in [(17, 5), (-17, 5), (17, -5), (1 << 40, 3)] {
            assert_eq!(
                call(&program, op, &[a, b]),
                expected(a, b),
                "{op}({a}, {b})"
            );
        }
    }
}

#[test]
fn division_of_128_bit_integers() {
    let cases: [(&str, Op128); 4] = [
        ("sdiv", |a, b| a / b),
        ("udiv", |a, b| ((a as u128) / (b as u128)) as i128),
        ("srem", |a, b| a % b),
        ("urem", |a, b| ((a as u128) % (b as u128)) as i128),
    ];
    for (op, expected) in cases {
        // The operands are the 64 bit arguments sign extended and multiplied
        // by 2^64 + 1, so both halves are in use.
        let text = binary_function(
            op,
            &format!(
                "  %2: i128 = sext %0\n  %3: i128 = sext %1\n  %4: i128 = iconst 18446744073709551617\n  \
                 %5: i128 = mul %2, %4\n  %6: i128 = {op} %5, %3\n  %7: i128 = iconst 64\n  \
                 %8: i128 = lshr %6, %7\n  %9: i128 = xor %6, %8\n  %r: i64 = trunc %9\n  ret %r"
            ),
        );
        let program = build(&text);
        for (a, b) in [
            (1000, 7),
            (-1000, 7),
            (1000, -7),
            (123_456_789_012, 1_000_003),
        ] {
            let wide = i128::from(a) * ((1i128 << 64) + 1);
            let result = expected(wide, i128::from(b));
            let want = (result ^ (((result as u128) >> 64) as i128)) as i64;
            assert_eq!(call(&program, op, &[a, b]), want, "{op}({a}, {b})");
        }
    }
}

#[test]
fn overflow_flags_at_every_width() {
    let widths: [(&str, i64, i64); 4] = [
        ("i8", i8::MAX.into(), i8::MIN.into()),
        ("i16", i16::MAX.into(), i16::MIN.into()),
        ("i32", i32::MAX.into(), i32::MIN.into()),
        ("i64", i64::MAX, i64::MIN),
    ];
    for (ty, max, min) in widths {
        for op in [
            "add_ovf_s",
            "sub_ovf_s",
            "mul_ovf_s",
            "add_ovf_u",
            "sub_ovf_u",
            "mul_ovf_u",
        ] {
            let body = if ty == "i64" {
                format!("  %4: i64, %5: i1 = {op} %0, %1\n  %r: i64 = zext %5\n  ret %r")
            } else {
                format!(
                    "  %2: {ty} = trunc %0\n  %3: {ty} = trunc %1\n  %4: {ty}, %5: i1 = {op} %2, %3\n  \
                     %r: i64 = zext %5\n  ret %r"
                )
            };
            let text = binary_function(op, &body);
            let program = build(&text);
            let bits = max.count_ones() + 1;
            let wrap = |v: i128| -> i128 {
                let m = 1i128 << bits;
                let r = v.rem_euclid(m);
                if op.ends_with('s') && r >= m / 2 {
                    r - m
                } else {
                    r
                }
            };
            let signed = op.ends_with('s');
            for (a, b) in [(max, 1), (min, 1), (min, -1), (3, 4), (max, max), (-3, 5)] {
                let narrow = |v: i64| -> i128 { wrap_to(i128::from(v), bits, signed) };
                let (x, y) = (narrow(a), narrow(b));
                let exact = match &op[..3] {
                    "add" => x + y,
                    "sub" => x - y,
                    _ => x * y,
                };
                let overflowed = i64::from(wrap(exact) != exact);
                assert_eq!(
                    call(&program, op, &[a, b]),
                    overflowed,
                    "{ty} {op}({a}, {b})"
                );
            }
        }
    }
}

/// The value of the low `bits` bits of `v`, signed or not.
fn wrap_to(v: i128, bits: u32, signed: bool) -> i128 {
    let m = 1i128 << bits;
    let r = v.rem_euclid(m);
    if signed && r >= m / 2 { r - m } else { r }
}

#[test]
fn comparisons_and_selects() {
    let preds: [(&str, Pred64); 10] = [
        ("eq", |a, b| a == b),
        ("ne", |a, b| a != b),
        ("slt", |a, b| a < b),
        ("sle", |a, b| a <= b),
        ("sgt", |a, b| a > b),
        ("sge", |a, b| a >= b),
        ("ult", |a, b| (a as u64) < (b as u64)),
        ("ule", |a, b| (a as u64) <= (b as u64)),
        ("ugt", |a, b| (a as u64) > (b as u64)),
        ("uge", |a, b| (a as u64) >= (b as u64)),
    ];
    for (pred, expected) in preds {
        let text = binary_function(
            pred,
            &format!(
                "  %2: i1 = icmp {pred} %0, %1\n  %3: i64 = iconst 10\n  %4: i64 = iconst 20\n  \
                 %r: i64 = select %2, %3, %4\n  ret %r"
            ),
        );
        let program = build(&text);
        for (a, b) in [(1, 2), (2, 1), (3, 3), (-1, 1), (1, -1)] {
            let want = if expected(a, b) { 10 } else { 20 };
            assert_eq!(call(&program, pred, &[a, b]), want, "{pred}({a}, {b})");
        }
    }
}

#[test]
fn not_of_a_comparison_flips_it() {
    let text = binary_function(
        "f",
        "  %2: i1 = icmp slt %0, %1\n  %3: i1 = not %2\n  %r: i64 = zext %3\n  ret %r",
    );
    let program = build(&text);
    assert_eq!(call(&program, "f", &[1, 2]), 0);
    assert_eq!(call(&program, "f", &[2, 1]), 1);
}

#[test]
fn narrow_integers_cast() {
    let text = "func @f(i64) -> i64 level=L2 ptr=64 abi {\nb0(%0: i64):\n  %1: i8 = trunc %0\n  \
                %2: i64 = sext %1\n  %3: i16 = trunc %0\n  %4: i64 = zext %3\n  %r: i64 = add %2, %4\n  ret %r\n}\n";
    let program = build(text);
    for v in [0i64, 1, 127, 128, 255, 300, -1, -129, 70000] {
        let want = i64::from(v as i8) + i64::from(v as u16);
        assert_eq!(call(&program, "f", &[v]), want, "{v}");
    }
}

#[test]
fn floats_convert_and_saturate() {
    // Converts the argument to a float, adds one half, and converts back to
    // the integer type named.
    for (ty, min, max) in [
        ("i8", i64::from(i8::MIN), i64::from(i8::MAX)),
        ("i16", i64::from(i16::MIN), i64::from(i16::MAX)),
        ("i32", i64::from(i32::MIN), i64::from(i32::MAX)),
        ("i64", i64::MIN, i64::MAX),
    ] {
        let widen = if ty == "i64" {
            "  ret %2\n"
        } else {
            "  %r: i64 = sext %2\n  ret %r\n"
        };
        let text = format!(
            "func @f(i64) -> i64 level=L2 ptr=64 abi {{\nb0(%0: i64):\n  %1: f64 = bitcast %0\n  \
             %2: {ty} = fptosi_sat %1\n{widen}}}\n"
        );
        let program = build(&text);
        let cases = [0.0, 1.9, -1.9, 1e30, -1e30, f64::NAN];
        for v in cases {
            let want = match v {
                v if v.is_nan() => 0,
                v if v >= max as f64 => max,
                v if v <= min as f64 => min,
                v => v as i64,
            };
            assert_eq!(call(&program, "f", &[v.to_bits() as i64]), want, "{ty} {v}");
        }
    }
    let text = "func @f(i64) -> i64 level=L2 ptr=64 abi {\nb0(%0: i64):\n  %1: f64 = bitcast %0\n  \
                %2: i8 = fptoui_sat %1\n  %r: i64 = zext %2\n  ret %r\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "f", &[300.5f64.to_bits() as i64]), 255);
    assert_eq!(call(&program, "f", &[(-5.0f64).to_bits() as i64]), 0);
    assert_eq!(call(&program, "f", &[9.7f64.to_bits() as i64]), 9);
}

#[test]
fn float_arithmetic_and_comparison() {
    let text = "func @f(i64, i64) -> i64 level=L2 ptr=64 abi {\nb0(%0: i64, %1: i64):\n  \
                %2: f64 = sitofp %0\n  %3: f64 = sitofp %1\n  %4: f64 = fmul %2, %3\n  \
                %5: f64 = fconst 0x3ff8000000000000\n  %6: f64 = fadd %4, %5\n  %7: f64 = fneg %6\n  \
                %8: f32 = fptrunc %7\n  %9: f64 = fpext %8\n  %10: i1 = fcmp olt %9, %2\n  \
                %11: i64 = fptosi_sat %9\n  %12: i64 = zext %10\n  %13: i64 = shl %12, %12\n  \
                %r: i64 = add %11, %13\n  ret %r\n}\n";
    let program = build(text);
    // -(3 * 4 + 1.5) = -13.5, which is less than 3.0 and truncates to -13.
    assert_eq!(call(&program, "f", &[3, 4]), -13 + 2);
}

#[test]
fn loops_pass_values_through_block_parameters() {
    let text = "func @sum(i64) -> i64 level=L2 ptr=64 abi {\nb0(%0: i64):\n  %1: i64 = iconst 0\n  \
                %2: i64 = iconst 1\n  br b1(%1, %2)\nb1(%3: i64, %4: i64):\n  %5: i1 = icmp sle %4, %0\n  \
                cond_br %5, b2(), b3()\nb2():\n  %6: i64 = add %3, %4\n  %7: i64 = iconst 1\n  \
                %8: i64 = add %4, %7\n  br b1(%6, %8)\nb3():\n  ret %3\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "sum", &[0]), 0);
    assert_eq!(call(&program, "sum", &[10]), 55);
    assert_eq!(call(&program, "sum", &[1000]), 500_500);
}

#[test]
fn a_switch_picks_its_case_or_the_default() {
    let text = "func @f(i64) -> i64 level=L2 ptr=64 abi {\nb0(%0: i64):\n  %1: i32 = trunc %0\n  \
                switch %1, default b4(), case 1 b1(), case 7 b2(), case 4294967295 b3()\n\
                b1():\n  %2: i64 = iconst 100\n  ret %2\nb2():\n  %3: i64 = iconst 700\n  ret %3\n\
                b3():\n  %4: i64 = iconst 999\n  ret %4\nb4():\n  %5: i64 = iconst 18446744073709551615\n  ret %5\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "f", &[1]), 100);
    assert_eq!(call(&program, "f", &[7]), 700);
    assert_eq!(call(&program, "f", &[-1]), 999);
    assert_eq!(call(&program, "f", &[2]), -1);
}

#[test]
fn slots_hold_values_and_memcpy_moves_them() {
    let text = "func @f(i64, i64) -> i64 level=L2 ptr=64 abi {\n  slot s0 size=16 align=8\n  \
                slot s1 size=16 align=8\nb0(%0: i64, %1: i64):\n  %2: ptr = slot s0\n  %3: ptr = slot s1\n  \
                %4: i64 = iconst 8\n  %5: ptr = ptr_add inbounds %2, %4\n  store %0, %2, align 8\n  \
                store %1, %5, align 8\n  memcpy %3, %2, 16\n  %6: ptr = ptr_add inbounds %3, %4\n  \
                %7: i64 = load %3, align 8\n  %8: i64 = load %6, align 8\n  %9: i8 = load %6, align 1\n  \
                %10: i64 = zext %9\n  %11: i64 = mul %7, %8\n  %r: i64 = add %11, %10\n  ret %r\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "f", &[6, 7]), 6 * 7 + 7);
    // The low byte of 0x1ff is read from the second word.
    assert_eq!(call(&program, "f", &[1, 0x1ff]), 0x1ff + 0xff);
}

#[test]
fn large_copies_go_through_the_runtime() {
    let text = "func @f(i64) -> i64 level=L2 ptr=64 abi {\n  slot s0 size=1024 align=8\n  \
                slot s1 size=1024 align=8\nb0(%0: i64):\n  %1: ptr = slot s0\n  %2: ptr = slot s1\n  \
                %3: i64 = iconst 1000\n  %4: ptr = ptr_add inbounds %1, %3\n  store %0, %4, align 1\n  \
                memcpy %2, %1, 1024\n  %5: ptr = ptr_add inbounds %2, %3\n  %r: i64 = load %5, align 1\n  ret %r\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "f", &[0x1122_3344_5566]), 0x1122_3344_5566);
}

#[test]
fn functions_call_each_other() {
    let text = "func @fib(i64) -> i64 level=L2 ptr=64 abi {\nb0(%0: i64):\n  %1: i64 = iconst 2\n  \
                %2: i1 = icmp slt %0, %1\n  cond_br %2, b1(), b2()\nb1():\n  ret %0\nb2():\n  \
                %3: i64 = iconst 1\n  %4: i64 = sub %0, %3\n  %5: i64 = call @fib(%4) : (i64) -> i64\n  \
                %6: i64 = sub %0, %1\n  %7: i64 = call @fib(%6) : (i64) -> i64\n  %r: i64 = add %5, %7\n  ret %r\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "fib", &[20]), 6765);
}

#[test]
fn a_global_is_readable() {
    let text = "func @f(i64) -> i64 level=L2 ptr=64 abi {\n  \
                global g0 \".strtest\" string align=16 bytes=\"000102030405060708090a0b0c0d0e0f1011\"\n\
                b0(%0: i64):\n  %1: ptr = global_addr g0\n  %2: ptr = ptr_add inbounds %1, %0\n  \
                %3: i8 = load %2, align 1\n  %r: i64 = zext %3\n  ret %r\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "f", &[17]), 0x11);
    assert_eq!(call(&program, "f", &[3]), 3);
}

#[test]
fn a_table_holds_the_addresses_of_functions_and_of_tables() {
    let double = "func @double(i64) -> i64 level=L2 ptr=64 abi {\n\
                  b0(%0: i64):\n  %r: i64 = add %0, %0\n  ret %r\n}\n";
    // `g0` is `{double, &g1}`, and `g1` is `{double}`.
    let caller = "func @f(i64) -> i64 level=L2 ptr=64 abi {\n  \
                  global g0 \".outer\" table align=8 bytes=\"00000000000000000000000000000000\"\n  \
                  reloc g0 offset=0 func_addr @double : (i64) -> i64\n  \
                  reloc g0 offset=8 global_named \".inner\"\n  \
                  global g1 \".inner\" table align=8 bytes=\"0000000000000000\"\n  \
                  reloc g1 offset=0 func_addr @double : (i64) -> i64\n\
                  b0(%0: i64):\n  %1: ptr = global_addr g0\n  %2: ptr = load %1, align 8\n  \
                  %3: i64 = call_indirect(%2, %0) : (i64) -> i64\n  \
                  %4: i64 = iconst 8\n  %5: ptr = ptr_add inbounds %1, %4\n  \
                  %6: ptr = load %5, align 8\n  %7: ptr = load %6, align 8\n  \
                  %r: i64 = call_indirect(%7, %3) : (i64) -> i64\n  ret %r\n}\n";
    let program = build(&format!("{double}{caller}"));
    assert_eq!(call(&program, "f", &[5]), 20);
}

#[test]
fn the_write_intrinsic_reports_its_result() {
    let text = "func @f(i64, i64) -> i64 level=L2 ptr=64 abi {\n  \
                global g0 \".strtest\" string align=16 bytes=\"61626364\"\nb0(%0: i64, %1: i64):\n  \
                %2: ptr = global_addr g0\n  %r: i64 = call sys_write(%0, %1, %2)\n  ret %r\n}\n";
    let program = build(text);
    assert_eq!(call(&program, "f", &[1, 0]), 0);
    assert_eq!(call(&program, "f", &[1, 4]), 4);
    assert_eq!(call(&program, "f", &[2, 4]), 4);
    assert_eq!(call(&program, "f", &[77, 4]), -9);
    assert_eq!(call(&program, "f", &[1, -1]), -22);
}

#[test]
fn a_function_is_started_only_with_its_own_signature() {
    let text = "func @one(i64) -> i64 level=L2 ptr=64 abi {\nb0(%0: i64):\n  ret %0\n}\n\
                func @none() -> () level=L2 ptr=64 abi {\nb0():\n  ret\n}\n";
    let program = build(text);
    assert_eq!(program.run("none"), Ok(()));
    assert!(matches!(
        program.run("one"),
        Err(RunError::Signature { .. })
    ));
    assert!(matches!(program.run("two"), Err(RunError::NoFunction(_))));
    assert!(matches!(
        program.call_i64("one", &[]),
        Err(RunError::Signature { .. })
    ));
    assert_eq!(program.functions().collect::<Vec<_>>(), ["none", "one"]);
}

#[test]
fn a_function_below_level_l2_is_refused() {
    let text = "func @f() -> () level=L1 ptr=64 {\nb0():\n  ret\n}\n";
    let module = parse_module(text).expect("parses");
    let errors = compile(&module, &|_| String::new()).err().expect("refused");
    assert!(matches!(errors[0], CodegenError::Invalid(_)), "{errors:?}");
    assert_eq!(
        errors[0].diag(mote_base::DUMMY_SPAN).code().as_str(),
        "E9060"
    );
}

#[test]
fn a_function_for_another_pointer_width_is_refused() {
    let text = "func @f() -> () level=L2 ptr=32 abi {\nb0():\n  ret\n}\n";
    let module = parse_module(text).expect("parses");
    let errors = compile(&module, &|_| String::new()).err().expect("refused");
    assert!(
        matches!(errors[0], CodegenError::Target { .. }),
        "{errors:?}"
    );
    assert_eq!(
        errors[0].diag(mote_base::DUMMY_SPAN).code().as_str(),
        "E7005"
    );
}

#[test]
fn a_call_of_a_function_that_is_not_there_is_refused() {
    let text = "func @f() -> i64 level=L2 ptr=64 abi {\nb0():\n  %0: i64 = call @g() : () -> i64\n  ret %0\n}\n";
    let module = parse_module(text).expect("parses");
    let errors = compile(&module, &|_| String::new()).err();
    assert!(errors.is_some_and(|e| matches!(e[0], CodegenError::Invalid(_))));
}
