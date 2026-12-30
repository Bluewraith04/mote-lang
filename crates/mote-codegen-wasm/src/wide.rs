//! 128 bit integers, each held as two `i64` halves, low then high.
//!
//! What takes more than a few instructions is a function of the module. These
//! follow `_start`, so a module without 128 bit integers carries none.

use mote_base::ice;
use mote_ir::{BinOp, CastOp, IntPred, OvfOp, Type, UnOp, ValueId};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, MemArgTarget, ValType};

use crate::func::Emitter;

const LOW: usize = 0;
const HIGH: usize = 1;

/// The place of one half of a value in memory.
fn half_of(align: u64, half: usize) -> MemArg {
    MemArg {
        offset: 8 * half as u64,
        align: if align == 0 {
            3
        } else {
            align.trailing_zeros().min(3)
        },
        target: MemArgTarget::Memory(0),
        ordering: None,
    }
}

/// The instructions of 128 bit values. Each leaves its result on the stack,
/// low half first.
impl Emitter<'_> {
    fn call_helper(&mut self, helper: Helper) {
        self.out.push(I::Call(self.env.helpers + helper as u32));
    }

    /// Pushes both halves of `a` combined with those of `b`.
    fn each_half(&mut self, op: I<'static>, a: ValueId, b: ValueId) {
        for half in [LOW, HIGH] {
            self.get_half(a, half);
            self.get_half(b, half);
            self.out.push(op.clone());
        }
    }

    pub(crate) fn constant_wide(&mut self, bits: u128) {
        self.out.push(I::I64Const(bits as u64 as i64));
        self.out.push(I::I64Const((bits >> 64) as u64 as i64));
    }

    pub(crate) fn select_wide(&mut self, c: ValueId, a: ValueId, b: ValueId, result: ValueId) {
        for half in [LOW, HIGH] {
            self.get_half(a, half);
            self.get_half(b, half);
            self.get(c);
            self.out.push(I::Select);
        }
        self.set(result);
    }

    pub(crate) fn load_wide(&mut self, ptr: ValueId, align: u64) {
        for half in [LOW, HIGH] {
            self.get(ptr);
            self.out.push(I::I64Load(half_of(align, half)));
        }
    }

    pub(crate) fn store_wide(&mut self, value: ValueId, ptr: ValueId, align: u64) {
        for half in [LOW, HIGH] {
            self.get(ptr);
            self.get_half(value, half);
            self.out.push(I::I64Store(half_of(align, half)));
        }
    }

    pub(crate) fn unary_wide(&mut self, op: UnOp, a: ValueId) {
        match op {
            UnOp::Not => {
                for half in [LOW, HIGH] {
                    self.get_half(a, half);
                    self.out.push(I::I64Const(-1));
                    self.out.push(I::I64Xor);
                }
            }
            UnOp::Neg => {
                self.out.push(I::I64Const(0));
                self.get_half(a, LOW);
                self.out.push(I::I64Sub);
                // 0 - high - borrow, where the low half borrows unless 0.
                self.out.push(I::I64Const(0));
                self.get_half(a, HIGH);
                self.out.push(I::I64Sub);
                self.get_half(a, LOW);
                self.out.push(I::I64Const(0));
                self.out.push(I::I64Ne);
                self.out.push(I::I64ExtendI32U);
                self.out.push(I::I64Sub);
            }
            UnOp::Fneg => ice!("`Fneg` on an integer"),
        }
    }

    /// `a + b` or `a - b`, low half then high.
    fn add_wide(&mut self, subtract: bool, a: ValueId, b: ValueId) {
        let op = if subtract { I::I64Sub } else { I::I64Add };
        let low = self.temp(ValType::I64);
        self.get_half(a, LOW);
        self.get_half(b, LOW);
        self.out.push(op.clone());
        self.out.push(I::LocalTee(low));
        self.get_half(a, HIGH);
        self.get_half(b, HIGH);
        self.out.push(op.clone());
        // The carry out of the low half: its sum wrapped below `a`, or
        // `b` was above `a`.
        if subtract {
            self.get_half(a, LOW);
            self.get_half(b, LOW);
        } else {
            self.out.push(I::LocalGet(low));
            self.get_half(a, LOW);
        }
        self.out.push(I::I64LtU);
        self.out.push(I::I64ExtendI32U);
        self.out.push(op);
    }

    pub(crate) fn binary_wide(&mut self, op: BinOp, a: ValueId, b: ValueId) {
        let shift = match op {
            BinOp::Add => return self.add_wide(false, a, b),
            BinOp::Sub => return self.add_wide(true, a, b),
            BinOp::And => return self.each_half(I::I64And, a, b),
            BinOp::Or => return self.each_half(I::I64Or, a, b),
            BinOp::Xor => return self.each_half(I::I64Xor, a, b),
            BinOp::Shl => Some(Helper::Shl),
            BinOp::Lshr => Some(Helper::Lshr),
            BinOp::Ashr => Some(Helper::Ashr),
            _ => None,
        };
        if let Some(helper) = shift {
            self.get(a);
            self.get_amount(b, true);
            return self.call_helper(helper);
        }
        let divide = match op {
            BinOp::Mul => None,
            BinOp::Sdiv => Some(0),
            BinOp::Udiv => Some(1),
            BinOp::Srem => Some(2),
            BinOp::Urem => Some(3),
            other => ice!("`{other:?}` on an integer"),
        };
        if let Some(code) = divide {
            self.out.push(I::I64Const(code));
        }
        self.get(a);
        self.get(b);
        self.call_helper(match divide {
            Some(_) => Helper::DivRem,
            None => Helper::Mul,
        });
    }

    pub(crate) fn overflow_wide(
        &mut self,
        op: OvfOp,
        a: ValueId,
        b: ValueId,
        value: ValueId,
        flag: ValueId,
    ) {
        match op {
            OvfOp::MulS | OvfOp::MulU => {
                self.get(a);
                self.get(b);
                self.call_helper(if op == OvfOp::MulS {
                    Helper::MulS
                } else {
                    Helper::MulU
                });
                self.set(flag);
                self.set(value);
                return;
            }
            _ => {}
        }
        self.add_wide(matches!(op, OvfOp::SubS | OvfOp::SubU), a, b);
        self.set(value);
        match op {
            // (a ^ r) & (b ^ r) < 0, of the high halves.
            OvfOp::AddS | OvfOp::SubS => {
                let other = if op == OvfOp::AddS { value } else { b };
                self.get_half(a, HIGH);
                self.get_half(value, HIGH);
                self.out.push(I::I64Xor);
                if op == OvfOp::AddS {
                    self.get_half(b, HIGH);
                } else {
                    self.get_half(a, HIGH);
                }
                self.get_half(other, HIGH);
                self.out.push(I::I64Xor);
                self.out.push(I::I64And);
                self.out.push(I::I64Const(0));
                self.out.push(I::I64LtS);
            }
            OvfOp::AddU => self.compare_wide(IntPred::Ult, value, a),
            _ => self.compare_wide(IntPred::Ult, a, b),
        }
        self.set(flag);
    }

    /// Pushes the `i32` that says whether `pred` holds.
    pub(crate) fn compare_wide(&mut self, pred: IntPred, a: ValueId, b: ValueId) {
        use IntPred::*;
        if matches!(pred, Eq | Ne) {
            self.each_half(I::I64Xor, a, b);
            self.out.push(I::I64Or);
            self.out.push(I::I64Eqz);
            if pred == Ne {
                self.out.push(I::I32Eqz);
            }
            return;
        }
        // `a > b` is `b < a`, and `<=` and `>=` are what `>` and `<` are not.
        let (x, y) = match pred {
            Sgt | Sle | Ugt | Ule => (b, a),
            _ => (a, b),
        };
        self.get_half(x, HIGH);
        self.get_half(y, HIGH);
        self.out.push(match pred {
            Slt | Sle | Sgt | Sge => I::I64LtS,
            _ => I::I64LtU,
        });
        self.get_half(x, HIGH);
        self.get_half(y, HIGH);
        self.out.push(I::I64Eq);
        self.get_half(x, LOW);
        self.get_half(y, LOW);
        self.out.push(I::I64LtU);
        self.out.push(I::I32And);
        self.out.push(I::I32Or);
        if matches!(pred, Sle | Sge | Ule | Uge) {
            self.out.push(I::I32Eqz);
        }
    }

    /// Pushes whether the value equals `case`, or with `wide` as `I64LtU`
    /// whether it is below it.
    pub(crate) fn compare_case_wide(&mut self, value: ValueId, case: u128, wide: I<'static>) {
        let (low, high) = (case as u64 as i64, (case >> 64) as u64 as i64);
        self.get_half(value, HIGH);
        self.out.push(I::I64Const(high));
        if matches!(wide, I::I64Eq) {
            self.out.push(I::I64Eq);
            self.get_half(value, LOW);
            self.out.push(I::I64Const(low));
            self.out.push(I::I64Eq);
            self.out.push(I::I32And);
            return;
        }
        self.out.push(I::I64LtU);
        self.get_half(value, HIGH);
        self.out.push(I::I64Const(high));
        self.out.push(I::I64Eq);
        self.get_half(value, LOW);
        self.out.push(I::I64Const(low));
        self.out.push(I::I64LtU);
        self.out.push(I::I32And);
        self.out.push(I::I32Or);
    }

    /// A conversion to or from 128 bits, of integers.
    pub(crate) fn cast_wide(&mut self, op: CastOp, a: ValueId, to: Type) {
        let from = self.ty(a);
        match (op, from, to) {
            (CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::Bitcast, _, _) if from == to => {
                self.get(a)
            }
            (CastOp::Zext, _, Type::I128) => {
                self.get(a);
                if from != Type::I64 {
                    self.out.push(I::I64ExtendI32U);
                }
                self.out.push(I::I64Const(0));
            }
            (CastOp::Sext, _, Type::I128) => {
                let low = self.temp(ValType::I64);
                if from == Type::I1 {
                    self.out.push(I::I64Const(0));
                    self.get(a);
                    self.out.push(I::I64ExtendI32U);
                    self.out.push(I::I64Sub);
                } else {
                    self.get(a);
                    self.sext(from);
                    if from != Type::I64 {
                        self.out.push(I::I64ExtendI32S);
                    }
                }
                self.out.push(I::LocalTee(low));
                self.out.push(I::LocalGet(low));
                self.out.push(I::I64Const(63));
                self.out.push(I::I64ShrS);
            }
            (CastOp::Trunc, Type::I128, _) => {
                self.get_half(a, LOW);
                if !Self::is_wide(to) {
                    self.out.push(I::I32WrapI64);
                    self.mask(to);
                }
            }
            _ => ice!("`{op:?}` from {from:?} to {to:?}"),
        }
    }
}

/// The functions, in the order they are written in.
#[derive(Clone, Copy)]
pub(crate) enum Helper {
    /// `(a, b) -> product`, wrapped.
    Mul,
    /// `(a, b) -> (product, i32 overflowed)` of unsigned numbers.
    MulU,
    /// `(a, b) -> (product, i32 overflowed)` of signed numbers.
    MulS,
    /// `(op, a, b) -> result`; `op` is as for `mote_int128_divrem`.
    DivRem,
    /// `(a, i64 amount) -> shifted`, for amounts below 128.
    Shl,
    Lshr,
    Ashr,
}

pub(crate) const HELPERS: [Helper; 7] = [
    Helper::Mul,
    Helper::MulU,
    Helper::MulS,
    Helper::DivRem,
    Helper::Shl,
    Helper::Lshr,
    Helper::Ashr,
];

impl Helper {
    pub fn name(self) -> &'static str {
        match self {
            Helper::Mul => "mote.mul128",
            Helper::MulU => "mote.mul128_unsigned",
            Helper::MulS => "mote.mul128_signed",
            Helper::DivRem => "mote.divrem128",
            Helper::Shl => "mote.shl128",
            Helper::Lshr => "mote.lshr128",
            Helper::Ashr => "mote.ashr128",
        }
    }

    pub fn signature(self) -> (Vec<ValType>, Vec<ValType>) {
        const WORD: ValType = ValType::I64;
        match self {
            Helper::Mul => (vec![WORD; 4], vec![WORD; 2]),
            Helper::MulU | Helper::MulS => (vec![WORD; 4], vec![WORD, WORD, ValType::I32]),
            Helper::DivRem => (vec![WORD; 5], vec![WORD; 2]),
            Helper::Shl | Helper::Lshr | Helper::Ashr => (vec![WORD; 3], vec![WORD; 2]),
        }
    }

    /// The body; `first` is the index of the first helper.
    pub fn body(self, first: u32) -> Function {
        match self {
            Helper::Mul => multiply(),
            Helper::MulU => multiply_unsigned(),
            Helper::MulS => multiply_signed(first),
            Helper::DivRem => divide(),
            Helper::Shl => shift_left(),
            Helper::Lshr => shift_right(I::I64ShrU),
            Helper::Ashr => shift_right(I::I64ShrS),
        }
    }
}

fn finish(locals: &[(u32, ValType)], instructions: &[I<'static>]) -> Function {
    let mut function = Function::new(locals.iter().copied());
    for instruction in instructions {
        function.instruction(instruction);
    }
    function.instruction(&I::End);
    function
}

/// Pushes the high 64 bits of the unsigned product of two locals, with four
/// `i64` locals from `t` for the parts.
fn high_product(body: &mut Vec<I<'static>>, x: u32, y: u32, t: u32) {
    let (low, high) = (
        [I::I64Const(0xFFFF_FFFF), I::I64And],
        [I::I64Const(32), I::I64ShrU],
    );
    let part = |body: &mut Vec<I<'static>>, x_half: &[I<'static>], y_half: &[I<'static>], to| {
        body.push(I::LocalGet(x));
        body.extend_from_slice(x_half);
        body.push(I::LocalGet(y));
        body.extend_from_slice(y_half);
        body.push(I::I64Mul);
        body.push(I::LocalSet(to));
    };
    part(body, &low, &low, t);
    part(body, &low, &high, t + 1);
    part(body, &high, &low, t + 2);
    part(body, &high, &high, t + 3);
    // The middle column, whose top half carries into the result.
    body.push(I::LocalGet(t));
    body.extend_from_slice(&high);
    body.push(I::LocalGet(t + 1));
    body.extend_from_slice(&low);
    body.push(I::I64Add);
    body.push(I::LocalGet(t + 2));
    body.extend_from_slice(&low);
    body.push(I::I64Add);
    body.extend_from_slice(&high);
    for at in [t + 1, t + 2] {
        body.push(I::LocalGet(at));
        body.extend_from_slice(&high);
        body.push(I::I64Add);
    }
    body.push(I::LocalGet(t + 3));
    body.push(I::I64Add);
}

fn multiply() -> Function {
    // Parameters: 0 and 1 are `a`, 2 and 3 are `b`.
    let mut body = vec![I::LocalGet(0), I::LocalGet(2), I::I64Mul];
    high_product(&mut body, 0, 2, 4);
    body.extend([
        I::LocalGet(0),
        I::LocalGet(3),
        I::I64Mul,
        I::I64Add,
        I::LocalGet(1),
        I::LocalGet(2),
        I::I64Mul,
        I::I64Add,
    ]);
    finish(&[(4, ValType::I64)], &body)
}

fn multiply_unsigned() -> Function {
    // Parameters: 0 and 1 are `a`, 2 and 3 are `b`. Locals: 4 to 7 are parts,
    // 8 is the high half, 9 the term added to it; 10 is the flag.
    let mut body = Vec::new();
    // Both high halves set: the product is 2^128 or more.
    body.extend([
        I::LocalGet(1),
        I::I64Const(0),
        I::I64Ne,
        I::LocalGet(3),
        I::I64Const(0),
        I::I64Ne,
        I::I32And,
        I::LocalSet(10),
    ]);
    high_product(&mut body, 0, 2, 4);
    body.push(I::LocalSet(8));
    // Each cross product is added to the high half and may not exceed it.
    for (high, low) in [(1, 2), (3, 0)] {
        high_product(&mut body, high, low, 4);
        body.extend([
            I::I64Const(0),
            I::I64Ne,
            I::LocalGet(10),
            I::I32Or,
            I::LocalSet(10),
            I::LocalGet(high),
            I::LocalGet(low),
            I::I64Mul,
            I::LocalTee(9),
            I::LocalGet(8),
            I::I64Add,
            I::LocalTee(8),
            I::LocalGet(9),
            I::I64LtU,
            I::LocalGet(10),
            I::I32Or,
            I::LocalSet(10),
        ]);
    }
    body.extend([
        I::LocalGet(0),
        I::LocalGet(2),
        I::I64Mul,
        I::LocalGet(8),
        I::LocalGet(10),
    ]);
    finish(&[(6, ValType::I64), (1, ValType::I32)], &body)
}

/// Negates the number in the locals `low` and `high` when `when` pushes 1.
fn negate_if(body: &mut Vec<I<'static>>, low: u32, high: u32, when: &[I<'static>]) {
    body.extend_from_slice(when);
    body.extend([
        I::If(BlockType::Empty),
        // -(h, l) is (!h + (l == 0), -l).
        I::LocalGet(high),
        I::I64Const(-1),
        I::I64Xor,
        I::LocalGet(low),
        I::I64Eqz,
        I::I64ExtendI32U,
        I::I64Add,
        I::LocalSet(high),
        I::I64Const(0),
        I::LocalGet(low),
        I::I64Sub,
        I::LocalSet(low),
        I::End,
    ]);
}

fn negative(local: u32) -> [I<'static>; 3] {
    [I::LocalGet(local), I::I64Const(0), I::I64LtS]
}

fn multiply_signed(first: u32) -> Function {
    // Parameters: 0 and 1 are `a`, 2 and 3 are `b`. Locals: 4 and 5 the
    // product, 6 whether it is negative, 7 the flag.
    let mut body = Vec::new();
    body.extend(negative(1));
    body.extend(negative(3));
    body.extend([I::I32Xor, I::LocalSet(6)]);
    let a = negative(1);
    negate_if(&mut body, 0, 1, &a);
    let b = negative(3);
    negate_if(&mut body, 2, 3, &b);
    body.extend([
        I::LocalGet(0),
        I::LocalGet(1),
        I::LocalGet(2),
        I::LocalGet(3),
        I::Call(first + Helper::MulU as u32),
        I::LocalSet(7),
        I::LocalSet(5),
        I::LocalSet(4),
        // A magnitude of 2^127 fits only when negative.
        I::LocalGet(5),
        I::I64Const(0),
        I::I64LtS,
        I::LocalGet(6),
        I::I32Eqz,
        I::LocalGet(4),
        I::I64Const(0),
        I::I64Ne,
        I::I32Or,
        I::LocalGet(5),
        I::I64Const(i64::MIN),
        I::I64Ne,
        I::I32Or,
        I::I32And,
        I::LocalGet(7),
        I::I32Or,
        I::LocalSet(7),
    ]);
    negate_if(&mut body, 4, 5, &[I::LocalGet(6)]);
    body.extend([I::LocalGet(4), I::LocalGet(5), I::LocalGet(7)]);
    finish(
        &[(2, ValType::I64), (1, ValType::I32), (1, ValType::I32)],
        &body,
    )
}

/// Binary long division: one quotient bit per round, 128 rounds. A zero
/// divisor gives 0.
fn divide() -> Function {
    // Parameters: 0 the operation, 1 and 2 are `a`, 3 and 4 are `b`. Locals:
    // 5 and 6 the remainder, 7 the carry out of it, 8 the round, 9 and 10
    // whether `a` and `b` are negated. The quotient grows in `a`.
    let signed = |local| {
        let mut test = vec![I::LocalGet(0), I::I64Const(1), I::I64And, I::I64Eqz];
        test.extend(negative(local));
        test.push(I::I32And);
        test
    };
    let mut body = vec![
        I::LocalGet(3),
        I::LocalGet(4),
        I::I64Or,
        I::I64Eqz,
        I::If(BlockType::Empty),
        I::I64Const(0),
        I::I64Const(0),
        I::Return,
        I::End,
    ];
    body.extend(signed(2));
    body.push(I::LocalSet(9));
    body.extend(signed(4));
    body.push(I::LocalSet(10));
    negate_if(&mut body, 1, 2, &[I::LocalGet(9)]);
    negate_if(&mut body, 3, 4, &[I::LocalGet(10)]);
    body.extend([
        I::Loop(BlockType::Empty),
        // The remainder takes the top bit of `a`, keeping what leaves it.
        I::LocalGet(6),
        I::I64Const(63),
        I::I64ShrU,
        I::I32WrapI64,
        I::LocalSet(7),
        I::LocalGet(6),
        I::I64Const(1),
        I::I64Shl,
        I::LocalGet(5),
        I::I64Const(63),
        I::I64ShrU,
        I::I64Or,
        I::LocalSet(6),
        I::LocalGet(5),
        I::I64Const(1),
        I::I64Shl,
        I::LocalGet(2),
        I::I64Const(63),
        I::I64ShrU,
        I::I64Or,
        I::LocalSet(5),
        I::LocalGet(2),
        I::I64Const(1),
        I::I64Shl,
        I::LocalGet(1),
        I::I64Const(63),
        I::I64ShrU,
        I::I64Or,
        I::LocalSet(2),
        I::LocalGet(1),
        I::I64Const(1),
        I::I64Shl,
        I::LocalSet(1),
        // Takes the divisor off where it fits: carry, or remainder >= b.
        I::LocalGet(7),
        I::LocalGet(6),
        I::LocalGet(4),
        I::I64GtU,
        I::LocalGet(6),
        I::LocalGet(4),
        I::I64Eq,
        I::LocalGet(5),
        I::LocalGet(3),
        I::I64GeU,
        I::I32And,
        I::I32Or,
        I::I32Or,
        I::If(BlockType::Empty),
        I::LocalGet(6),
        I::LocalGet(4),
        I::I64Sub,
        I::LocalGet(5),
        I::LocalGet(3),
        I::I64LtU,
        I::I64ExtendI32U,
        I::I64Sub,
        I::LocalSet(6),
        I::LocalGet(5),
        I::LocalGet(3),
        I::I64Sub,
        I::LocalSet(5),
        I::LocalGet(1),
        I::I64Const(1),
        I::I64Or,
        I::LocalSet(1),
        I::End,
        I::LocalGet(8),
        I::I32Const(1),
        I::I32Add,
        I::LocalTee(8),
        I::I32Const(128),
        I::I32LtU,
        I::BrIf(0),
        I::End,
        // Operations 2 and 3 give the remainder, with the sign of `a`.
        I::LocalGet(0),
        I::I64Const(2),
        I::I64GeU,
        I::If(BlockType::Empty),
    ]);
    negate_if(&mut body, 5, 6, &[I::LocalGet(9)]);
    body.extend([I::LocalGet(5), I::LocalGet(6), I::Return, I::End]);
    negate_if(
        &mut body,
        1,
        2,
        &[I::LocalGet(9), I::LocalGet(10), I::I32Xor],
    );
    body.extend([I::LocalGet(1), I::LocalGet(2)]);
    finish(&[(2, ValType::I64), (4, ValType::I32)], &body)
}

/// Whether the amount, parameter 2, moves bits across a whole half.
fn across() -> [I<'static>; 4] {
    [I::LocalGet(2), I::I64Const(64), I::I64And, I::I64Eqz]
}

// Wasm takes a shift amount modulo 64. The bits that cross are shifted once by
// 1 and then by `63 - amount`, which is right for an amount of 0 too.

fn shift_left() -> Function {
    let mut body = Vec::from(across());
    body.extend([
        I::If(BlockType::Empty),
        I::LocalGet(0),
        I::LocalGet(2),
        I::I64Shl,
        I::LocalGet(1),
        I::LocalGet(2),
        I::I64Shl,
        I::LocalGet(0),
        I::I64Const(1),
        I::I64ShrU,
        I::I64Const(63),
        I::LocalGet(2),
        I::I64Sub,
        I::I64ShrU,
        I::I64Or,
        I::Return,
        I::End,
        I::I64Const(0),
        I::LocalGet(0),
        I::LocalGet(2),
        I::I64Shl,
    ]);
    finish(&[], &body)
}

/// A shift to the right that fills the high half with what `fill` moves in.
fn shift_right(fill: I<'static>) -> Function {
    let mut body = Vec::from(across());
    body.extend([
        I::If(BlockType::Empty),
        I::LocalGet(0),
        I::LocalGet(2),
        I::I64ShrU,
        I::LocalGet(1),
        I::I64Const(1),
        I::I64Shl,
        I::I64Const(63),
        I::LocalGet(2),
        I::I64Sub,
        I::I64Shl,
        I::I64Or,
        I::LocalGet(1),
        I::LocalGet(2),
        fill.clone(),
        I::Return,
        I::End,
        I::LocalGet(1),
        I::LocalGet(2),
        fill.clone(),
    ]);
    if matches!(fill, I::I64ShrS) {
        body.extend([I::LocalGet(1), I::I64Const(63), I::I64ShrS]);
    } else {
        body.push(I::I64Const(0));
    }
    finish(&[], &body)
}
