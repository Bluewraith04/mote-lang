//! Arithmetic, comparisons and conversions, with the checks that fault.

use mote_base::Span;
use mote_types::body::{BinaryOp, ExprId};
use mote_types::sig::SigKind;
use mote_types::{Ty, item_signature};

use super::{Diverged, Lowered, Lowerer};
use crate::ir::{
    BinOp, CastOp, Edge, FaultKind, FloatPred, IntPred, LocId, Op, OvfOp, Type, UnOp, ValueId,
};

/// How the operations see a type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Class {
    Int(Type, bool),
    Float(Type),
    Bool,
    Char,
    Other,
}

impl Lowerer<'_, '_> {
    pub(crate) fn class(&mut self, ty: Ty) -> Class {
        match ty {
            Ty::Int(int) => match self.value_type(ty) {
                Some(t) => Class::Int(t, int.signed()),
                None => Class::Other,
            },
            Ty::Float(_) => match self.value_type(ty) {
                Some(t) => Class::Float(t),
                None => Class::Other,
            },
            Ty::Bool => Class::Bool,
            Ty::Char => Class::Char,
            _ => Class::Other,
        }
    }

    /// Branches to the fault block of `kind` when `cond` holds.
    pub(crate) fn fault_if(
        &mut self,
        cond: ValueId,
        kind: FaultKind,
        loc: LocId,
        operands: &[ValueId],
    ) {
        let types: Vec<Type> = operands.iter().map(|&v| self.b.ty(v)).collect();
        let fault = self.fault_block(kind, loc, &types);
        let next = self.b.create_block();
        let op = Op::CondBr {
            cond,
            then: Edge::new(fault, operands.to_vec()),
            other: Edge::new(next, Vec::new()),
        };
        self.b.emit(op, &[], Some(loc));
        self.b.seal(next);
        self.b.switch_to(next);
    }

    fn zero(&mut self, ty: Type) -> ValueId {
        self.b.iconst(ty, 0)
    }

    /// Integer arithmetic that keeps the low bits of the result.
    pub(crate) fn wrapping(&mut self, op: BinaryOp, lhs: ExprId, rhs: ExprId) -> Lowered {
        let ty = self.ty_of(lhs);
        let (Some(a), Some(b)) = (self.lower_expr(lhs)?, self.lower_expr(rhs)?) else {
            mote_base::ice!("an integer operand has no value");
        };
        let Some(t) = self.value_type(ty) else {
            mote_base::ice!("an integer has no IR type");
        };
        let op = match op {
            BinaryOp::Add => BinOp::Add,
            BinaryOp::Subtract => BinOp::Sub,
            _ => BinOp::Mul,
        };
        Ok(Some(self.b.emit1(Op::Binary(op, a, b), t, None)))
    }

    /// Arithmetic, bit operations and shifts; comparisons give a `Bool`.
    pub(crate) fn arith(
        &mut self,
        op: BinaryOp,
        a: ValueId,
        b: ValueId,
        ty: Ty,
        span: Span,
    ) -> Lowered {
        use BinaryOp as B;
        let loc = self.loc(span);
        let class = self.class(ty);
        let value = match (class, op) {
            (Class::Int(t, signed), B::Add | B::Subtract | B::Multiply) => {
                let (ovf, kind) = match (op, signed) {
                    (B::Add, true) => (OvfOp::AddS, FaultKind::OverflowAdd),
                    (B::Add, false) => (OvfOp::AddU, FaultKind::OverflowAdd),
                    (B::Subtract, true) => (OvfOp::SubS, FaultKind::OverflowSub),
                    (B::Subtract, false) => (OvfOp::SubU, FaultKind::OverflowSub),
                    (B::Multiply, true) => (OvfOp::MulS, FaultKind::OverflowMul),
                    _ => (OvfOp::MulU, FaultKind::OverflowMul),
                };
                let r = self
                    .b
                    .emit(Op::Overflow(ovf, a, b), &[t, Type::I1], Some(loc));
                self.fault_if(r[1], kind, loc, &[a, b]);
                r[0]
            }
            (Class::Int(t, signed), B::Divide | B::Remainder) => {
                let divide = op == B::Divide;
                let zero = self.zero(t);
                let is_zero = self.b.icmp(IntPred::Eq, b, zero);
                let kind = if divide {
                    FaultKind::DivideByZero
                } else {
                    FaultKind::RemainderByZero
                };
                self.fault_if(is_zero, kind, loc, &[]);
                if signed {
                    let bits = t.bits().unwrap_or(64);
                    let min = self.b.iconst(t, 1u128 << (bits - 1));
                    let minus_one = self.b.iconst(t, u128::MAX);
                    let is_min = self.b.icmp(IntPred::Eq, a, min);
                    let is_minus_one = self.b.icmp(IntPred::Eq, b, minus_one);
                    let both =
                        self.b
                            .emit1(Op::Binary(BinOp::And, is_min, is_minus_one), Type::I1, None);
                    let kind = if divide {
                        FaultKind::OverflowDiv
                    } else {
                        FaultKind::OverflowRem
                    };
                    self.fault_if(both, kind, loc, &[a, b]);
                }
                let bin = match (divide, signed) {
                    (true, true) => BinOp::Sdiv,
                    (true, false) => BinOp::Udiv,
                    (false, true) => BinOp::Srem,
                    (false, false) => BinOp::Urem,
                };
                self.b.emit1(Op::Binary(bin, a, b), t, Some(loc))
            }
            (Class::Int(t, _), B::BitAnd | B::BitOr | B::BitXor) => {
                self.b.emit1(Op::Binary(bit_op(op), a, b), t, None)
            }
            (Class::Bool, B::BitAnd | B::BitOr | B::BitXor) => {
                self.b.emit1(Op::Binary(bit_op(op), a, b), Type::I8, None)
            }
            (Class::Float(t), B::Add | B::Subtract | B::Multiply | B::Divide) => {
                let bin = match op {
                    B::Add => BinOp::Fadd,
                    B::Subtract => BinOp::Fsub,
                    B::Multiply => BinOp::Fmul,
                    _ => BinOp::Fdiv,
                };
                self.b.emit1(Op::Binary(bin, a, b), t, None)
            }
            (Class::Float(_), B::Remainder) => {
                self.unsupported(span, "the remainder of floats");
                return Err(Diverged);
            }
            (_, B::Equal | B::NotEqual | B::Less | B::LessEqual | B::Greater | B::GreaterEqual) => {
                let c = self.compare(op, a, b, ty);
                self.b.emit1(Op::Cast(CastOp::Zext, c), Type::I8, None)
            }
            _ => mote_base::ice!("the operator {op:?} on {ty:?} reached lowering"),
        };
        Ok(Some(value))
    }

    /// A shift; the amount may have any integer type.
    pub(crate) fn shift(
        &mut self,
        op: BinaryOp,
        value: ValueId,
        amount: ValueId,
        ty: Ty,
        span: Span,
    ) -> Lowered {
        let loc = self.loc(span);
        let Class::Int(t, signed) = self.class(ty) else {
            mote_base::ice!("a shift of {ty:?} reached lowering");
        };
        let amount_ty = self.b.ty(amount);
        let bits = t.bits().unwrap_or(64);
        let limit = self.b.iconst(amount_ty, u128::from(bits));
        let outside = self.b.icmp(IntPred::Uge, amount, limit);
        self.fault_if(outside, FaultKind::ShiftOutOfRange, loc, &[amount]);
        let amount = self.convert_int(amount, amount_ty, false, t);
        let bin = match (op, signed) {
            (BinaryOp::ShiftLeft, _) => BinOp::Shl,
            (_, true) => BinOp::Ashr,
            (_, false) => BinOp::Lshr,
        };
        Ok(Some(self.b.emit1(Op::Binary(bin, value, amount), t, None)))
    }

    /// Negation, which faults for the smallest integer.
    pub(crate) fn negate(&mut self, a: ValueId, ty: Ty, span: Span) -> Lowered {
        let loc = self.loc(span);
        match self.class(ty) {
            Class::Int(t, signed) => {
                let zero = self.zero(t);
                let ovf = if signed { OvfOp::SubS } else { OvfOp::SubU };
                let r = self
                    .b
                    .emit(Op::Overflow(ovf, zero, a), &[t, Type::I1], Some(loc));
                self.fault_if(r[1], FaultKind::OverflowNeg, loc, &[a]);
                Ok(Some(r[0]))
            }
            Class::Float(t) => Ok(Some(self.b.emit1(Op::Unary(UnOp::Fneg, a), t, None))),
            _ => mote_base::ice!("a negation of {ty:?} reached lowering"),
        }
    }

    /// An `i1` that tells how two values of `ty` compare.
    pub(crate) fn compare(&mut self, op: BinaryOp, a: ValueId, b: ValueId, ty: Ty) -> ValueId {
        use BinaryOp as B;
        match self.class(ty) {
            Class::Float(_) => {
                let pred = match op {
                    B::Equal => FloatPred::Oeq,
                    B::NotEqual => FloatPred::Une,
                    B::Less => FloatPred::Olt,
                    B::LessEqual => FloatPred::Ole,
                    B::Greater => FloatPred::Ogt,
                    _ => FloatPred::Oge,
                };
                self.b.emit1(Op::FCmp(pred, a, b), Type::I1, None)
            }
            class => {
                let signed = matches!(class, Class::Int(_, true));
                let pred = match (op, signed) {
                    (B::Equal, _) => IntPred::Eq,
                    (B::NotEqual, _) => IntPred::Ne,
                    (B::Less, true) => IntPred::Slt,
                    (B::Less, false) => IntPred::Ult,
                    (B::LessEqual, true) => IntPred::Sle,
                    (B::LessEqual, false) => IntPred::Ule,
                    (B::Greater, true) => IntPred::Sgt,
                    (B::Greater, false) => IntPred::Ugt,
                    (_, true) => IntPred::Sge,
                    (_, false) => IntPred::Uge,
                };
                self.b.icmp(pred, a, b)
            }
        }
    }

    /// An integer converted to another width.
    pub(crate) fn convert_int(
        &mut self,
        v: ValueId,
        from: Type,
        signed: bool,
        to: Type,
    ) -> ValueId {
        let (a, b) = (from.bits().unwrap_or(0), to.bits().unwrap_or(0));
        if a == b {
            v
        } else if a < b {
            let op = if signed { CastOp::Sext } else { CastOp::Zext };
            self.b.emit1(Op::Cast(op, v), to, None)
        } else {
            self.b.emit1(Op::Cast(CastOp::Trunc, v), to, None)
        }
    }

    /// The declared value of a unit enum, as an `i32`.
    pub(crate) fn discriminant(&mut self, tag: Option<ValueId>, adt: mote_types::DefId) -> ValueId {
        let signature = item_signature(self.cx, adt);
        let SigKind::Adt(sig) = &signature.kind else {
            mote_base::ice!("the discriminant of a type that is not an enum was asked for");
        };
        let values: Vec<i128> = sig.variants.iter().map(|v| v.discriminant).collect();
        let make = |this: &mut Self, v: i128| this.b.iconst(Type::I32, v as u128);
        let Some(tag) = tag else {
            return make(self, values.first().copied().unwrap_or(0));
        };
        let mut result = make(self, values[values.len() - 1]);
        if values.iter().enumerate().all(|(i, &v)| v == i as i128) {
            return tag;
        }
        for (at, &value) in values.iter().enumerate().rev().skip(1) {
            let index = self.b.iconst(Type::I32, at as u128);
            let is = self.b.icmp(IntPred::Eq, tag, index);
            let chosen = make(self, value);
            result = self
                .b
                .emit1(Op::Select(is, chosen, result), Type::I32, None);
        }
        result
    }

    /// A value converted by `as`.
    pub(crate) fn cast(&mut self, value: Option<ValueId>, from: Ty, to: Ty, span: Span) -> Lowered {
        if from == to {
            return Ok(value);
        }
        if self.is_pointer(from) || self.is_pointer(to) {
            return Ok(value.map(|v| self.pointer_cast(v, from, to, span)));
        }
        let source = match from {
            Ty::Adt(adt, _) => {
                let tag = match value {
                    Some(v) => Some(self.b.emit1(Op::TagOf(v), Type::I32, None)),
                    None => None,
                };
                Some((self.discriminant(tag, adt), Type::I32, true))
            }
            Ty::Bool => value.map(|v| (v, Type::I8, false)),
            Ty::Char => value.map(|v| (v, Type::I32, false)),
            _ => match (self.class(from), value) {
                (Class::Int(t, signed), Some(v)) => Some((v, t, signed)),
                (Class::Float(t), Some(v)) => Some((v, t, true)),
                _ => None,
            },
        };
        let Some((v, src, signed)) = source else {
            mote_base::ice!("a conversion from {from:?} to {to:?} reached lowering");
        };
        let Some(dst) = self.value_type(to) else {
            mote_base::ice!("a conversion to {to:?} reached lowering");
        };
        let result = if src.is_float() {
            match (dst.is_float(), to) {
                (true, _) if src == dst => v,
                (true, _) => {
                    let op = if dst == Type::F64 {
                        CastOp::Fpext
                    } else {
                        CastOp::Fptrunc
                    };
                    self.b.emit1(Op::Cast(op, v), dst, None)
                }
                (false, Ty::Int(int)) => {
                    let op = if int.signed() {
                        CastOp::FptosiSat
                    } else {
                        CastOp::FptouiSat
                    };
                    self.b.emit1(Op::Cast(op, v), dst, None)
                }
                _ => mote_base::ice!("a conversion from {from:?} to {to:?} reached lowering"),
            }
        } else if dst.is_float() {
            let op = if signed {
                CastOp::Sitofp
            } else {
                CastOp::Uitofp
            };
            self.b.emit1(Op::Cast(op, v), dst, None)
        } else {
            self.convert_int(v, src, signed, dst)
        };
        Ok(Some(result))
    }

    fn is_pointer(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Adt(def, _) if self.map.pointer(def).is_some())
    }

    /// A pointer to another pointer or to its address, or an address to a
    /// pointer. The address 0 faults.
    fn pointer_cast(&mut self, value: ValueId, from: Ty, to: Ty, span: Span) -> ValueId {
        let Some(dst) = self.value_type(to) else {
            mote_base::ice!("a conversion to {to:?} reached lowering");
        };
        let src = self.b.ty(value);
        if self.is_pointer(from) && self.is_pointer(to) {
            return value;
        }
        if dst == Type::Ptr {
            let zero = self.b.iconst(src, 0);
            let null = self.b.icmp(IntPred::Eq, value, zero);
            let loc = self.loc(span);
            let fault = self.fault_block(FaultKind::NullAddress, loc, &[]);
            let goes_on = self.b.create_block();
            self.b.cond_br(null, fault, goes_on);
            self.b.seal(goes_on);
            self.b.switch_to(goes_on);
        }
        self.b.emit1(Op::Cast(CastOp::Bitcast, value), dst, None)
    }
}

fn bit_op(op: BinaryOp) -> BinOp {
    match op {
        BinaryOp::BitAnd => BinOp::And,
        BinaryOp::BitOr => BinOp::Or,
        _ => BinOp::Xor,
    }
}
