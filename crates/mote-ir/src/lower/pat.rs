//! Patterns: tests that branch to a failure block, and bindings.

use mote_types::body::{Bound, PatId, PatKind};
use mote_types::sig::SigKind;
use mote_types::{Ty, item_signature};

use super::ops::Class;
use super::{Lowerer, Val};
use crate::ir::{BlockId, FieldKind, IntPred, Op, Type, ValueId};

impl Lowerer<'_, '_> {
    /// A block that nothing runs in, for the failure of a pattern that
    /// cannot fail.
    pub(crate) fn dead_end(&mut self) -> BlockId {
        let saved = self.b.current();
        let block = self.b.create_block();
        self.b.switch_to(block);
        self.b.emit(Op::Unreachable, &[], None);
        self.b.seal(block);
        if let Some(saved) = saved {
            self.b.switch_to(saved);
        }
        block
    }

    /// Continues in a new block when `cond` holds, else goes to `fail`.
    fn branch_or_fail(&mut self, cond: ValueId, fail: BlockId) {
        let next = self.b.create_block();
        self.b.cond_br(cond, next, fail);
        self.b.seal(next);
        self.b.switch_to(next);
    }

    /// Tests `val` against a pattern and binds what it names.
    ///
    /// Control goes on in the current block when the pattern matches and to
    /// `fail` when it does not.
    pub(crate) fn test_pat(&mut self, pat: PatId, val: Val, fail: BlockId) {
        let typed = self.typed();
        let p = typed.typed.pat(pat);
        match &p.kind {
            PatKind::Error | PatKind::Wild | PatKind::Null => {}
            PatKind::Binding { local, sub } => {
                if let Some(sub) = sub {
                    self.test_pat(*sub, val, fail);
                }
                self.write_local(*local, val);
            }
            PatKind::Bool(expected) => {
                let Some(v) = val else {
                    mote_base::ice!("a boolean pattern met a value without bytes");
                };
                let want = self.b.iconst(Type::I8, u128::from(*expected));
                let cond = self.b.icmp(IntPred::Eq, v, want);
                self.branch_or_fail(cond, fail);
            }
            PatKind::String(_) => {
                self.unsupported(p.span, "string patterns");
            }
            PatKind::Range {
                low,
                high,
                inclusive,
            } => {
                let Some(v) = val else {
                    mote_base::ice!("a range pattern met a value without bytes");
                };
                let (t, signed) = match self.class(p.ty) {
                    Class::Int(t, signed) => (t, signed),
                    Class::Char => (Type::I32, false),
                    _ => mote_base::ice!("a range pattern of {:?}", p.ty),
                };
                if let Some(low) = low {
                    let bound = self.bound_value(*low, t);
                    let pred = if signed { IntPred::Sge } else { IntPred::Uge };
                    let cond = self.b.icmp(pred, v, bound);
                    self.branch_or_fail(cond, fail);
                }
                if let Some(high) = high {
                    let bound = self.bound_value(*high, t);
                    let pred = match (signed, inclusive) {
                        (true, true) => IntPred::Sle,
                        (true, false) => IntPred::Slt,
                        (false, true) => IntPred::Ule,
                        (false, false) => IntPred::Ult,
                    };
                    let cond = self.b.icmp(pred, v, bound);
                    self.branch_or_fail(cond, fail);
                }
            }
            PatKind::Variant {
                adt,
                variant,
                fields,
            } => {
                let signature = item_signature(self.cx, *adt);
                let SigKind::Adt(sig) = &signature.kind else {
                    mote_base::ice!("a variant pattern of a type that is not a struct or enum");
                };
                if sig.variants.len() > 1 {
                    let Some(v) = val else {
                        mote_base::ice!("an enum pattern met a value without bytes");
                    };
                    let tag = self.b.emit1(Op::TagOf(v), Type::I32, None);
                    let want = self.b.iconst(Type::I32, u128::from(*variant));
                    let cond = self.b.icmp(IntPred::Eq, tag, want);
                    self.branch_or_fail(cond, fail);
                }
                for (index, &field) in fields.iter().enumerate() {
                    let field_ty = typed.typed.pat(field).ty;
                    let inner = self.field_of(val, *variant, index as u32, field_ty);
                    self.test_pat(field, inner, fail);
                }
            }
            PatKind::Or(alternatives) => {
                let matched = self.b.create_block();
                let last = alternatives.len().saturating_sub(1);
                for (at, &alternative) in alternatives.iter().enumerate() {
                    if at == last {
                        self.test_pat(alternative, val, fail);
                        self.b.br(matched, &[]);
                    } else {
                        let next = self.b.create_block();
                        self.test_pat(alternative, val, next);
                        self.b.br(matched, &[]);
                        self.b.seal(next);
                        self.b.switch_to(next);
                    }
                }
                self.b.seal(matched);
                self.b.switch_to(matched);
            }
        }
    }

    /// The value of one field of a struct or of a variant of an enum.
    pub(crate) fn field_of(&mut self, val: Val, variant: u32, index: u32, ty: Ty) -> Val {
        let agg = val?;
        let Type::Agg(id) = self.b.ty(agg) else {
            mote_base::ice!("a field of a value that is not an aggregate");
        };
        let layout = self.b.f.agg(id);
        let kind = layout.variants[variant as usize].fields[index as usize].kind;
        let single = layout.variants.len() == 1;
        let result = match kind {
            FieldKind::Zst => return None,
            FieldKind::Scalar(t) => t,
            FieldKind::Agg(inner) => Type::Agg(inner),
        };
        let _ = ty;
        let op = if single {
            Op::Extract { agg, index }
        } else {
            Op::VariantField {
                agg,
                variant,
                index,
            }
        };
        Some(self.b.emit1(op, result, None))
    }

    fn bound_value(&mut self, bound: Bound, ty: Type) -> ValueId {
        let value = if bound.negative {
            0u128.wrapping_sub(bound.magnitude)
        } else {
            bound.magnitude
        };
        self.b.iconst(ty, value)
    }
}
