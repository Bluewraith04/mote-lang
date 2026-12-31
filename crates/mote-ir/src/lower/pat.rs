//! Patterns: tests that branch to a failure block, and bindings.

use mote_types::body::{Bound, PatId, PatKind};
use mote_types::sig::SigKind;
use mote_types::{Ty, item_signature};

use super::ops::Class;
use super::{Lowerer, Storage, Val};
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
    pub(super) fn branch_or_fail(&mut self, cond: ValueId, fail: BlockId) {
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
        self.test_at(pat, val, None, fail);
    }

    /// Whether a binding of `pat` names a part of the matched value.
    fn binds_in_place(&self, pat: PatId) -> bool {
        let typed = self.typed();
        let parts: Vec<PatId> = match &typed.typed.pat(pat).kind {
            PatKind::Binding { local, sub } => {
                if matches!(self.locals[*local as usize], Storage::Ref(_)) {
                    return true;
                }
                sub.iter().copied().collect()
            }
            PatKind::Variant { fields, .. } => fields.clone(),
            PatKind::Array { prefix, suffix, .. } => prefix.iter().chain(suffix).copied().collect(),
            PatKind::Or(alternatives) => alternatives.clone(),
            _ => Vec::new(),
        };
        parts
            .into_iter()
            .any(|part| mote_base::stack_guard(|| self.binds_in_place(part)))
    }

    /// `test_pat` of a value that is at `at`, whose `var` bindings name it
    /// there.
    pub(crate) fn test_at(&mut self, pat: PatId, val: Val, at: Option<ValueId>, fail: BlockId) {
        let typed = self.typed();
        let p = typed.typed.pat(pat);
        match &p.kind {
            PatKind::Error | PatKind::Wild | PatKind::Null => {}
            PatKind::Binding { local, sub } => {
                if let Some(sub) = sub {
                    mote_base::stack_guard(|| self.test_at(*sub, val, at, fail));
                }
                match (self.locals[*local as usize], at) {
                    (Storage::Ref(var), Some(address)) => self.b.def_var(var, address),
                    _ => self.write_local(*local, val),
                }
            }
            PatKind::Bool(expected) => {
                let Some(v) = val else {
                    mote_base::ice!("a boolean pattern met a value without bytes");
                };
                let want = self.b.iconst(Type::I8, u128::from(*expected));
                let cond = self.b.icmp(IntPred::Eq, v, want);
                self.branch_or_fail(cond, fail);
            }
            PatKind::String(text) => self.test_text(text, p.ty, val, fail),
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
                    let index = index as u32;
                    let field_ty = typed.typed.pat(field).ty;
                    let inner = self.part_of(p.ty, val, *variant, index, field_ty);
                    let address = at.and_then(|at| self.field_address(p.ty, at, *variant, index));
                    mote_base::stack_guard(|| self.test_at(field, inner, address, fail));
                }
            }
            PatKind::Array {
                prefix,
                rest,
                named,
                suffix,
            } => {
                let parts = (prefix.as_slice(), *rest, *named, suffix.as_slice());
                if let Some(element) = self.list_element(p.ty) {
                    let mut val = val;
                    if let Some(at) = at
                        && self.binds_in_place(pat)
                    {
                        self.list_isolate(p.ty, at, p.span);
                        val = self.load_from(at, p.ty);
                    }
                    let Some(value) = val else {
                        mote_base::ice!("a list pattern met a value without bytes");
                    };
                    let list = self.list_elements(value, element);
                    let slice = self.make_slice(list.len, list.data);
                    self.test_slice(element, slice, parts, fail);
                    return;
                }
                match (self.map.slice_element(p.ty), val) {
                    (Some(element), Some(value)) => self.test_slice(element, value, parts, fail),
                    _ => self.test_array(p.ty, val, at, parts, fail),
                }
            }
            PatKind::Deref(inner) => {
                let inner_ty = typed.typed.pat(*inner).ty;
                let pointed = val.and_then(|ptr| self.load_from(ptr, inner_ty));
                mote_base::stack_guard(|| self.test_at(*inner, pointed, val, fail));
            }
            PatKind::Or(alternatives) => {
                let matched = self.b.create_block();
                let last = alternatives.len().saturating_sub(1);
                for (index, &alternative) in alternatives.iter().enumerate() {
                    let next = (index != last).then(|| self.b.create_block());
                    let other = next.unwrap_or(fail);
                    mote_base::stack_guard(|| self.test_at(alternative, val, at, other));
                    self.chose(pat, index);
                    self.b.br(matched, &[]);
                    if let Some(next) = next {
                        self.b.seal(next);
                        self.b.switch_to(next);
                    }
                }
                self.b.seal(matched);
                self.b.switch_to(matched);
            }
        }
    }

    /// The address of one field of a value of type `ty` at `at`.
    pub(super) fn field_address(
        &mut self,
        ty: Ty,
        at: ValueId,
        variant: u32,
        field: u32,
    ) -> Option<ValueId> {
        // The value at `at` is a reference; the field is in its object.
        if self.is_class(ty) {
            let object = self.load_from(at, ty)?;
            return self.class_field(ty, object, field);
        }
        let agg = self.types.agg(&mut self.b.f, ty)?;
        let kind = self.b.f.agg(agg).variants[variant as usize].fields[field as usize].kind;
        if kind == FieldKind::Zst {
            return None;
        }
        let op = Op::FieldAddr {
            agg,
            ptr: at,
            variant,
            field,
        };
        Some(self.b.emit1(op, Type::Ptr, None))
    }

    pub(super) fn is_class(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Adt(def, _) if self.map.is_class(def))
    }

    /// The field at `index` of the value `val` of `owner`, which may be a
    /// reference to a class object.
    pub(crate) fn part_of(&mut self, owner: Ty, val: Val, variant: u32, index: u32, ty: Ty) -> Val {
        if !self.is_class(owner) {
            return self.field_of(val, variant, index, ty);
        }
        let at = self.class_field(owner, val?, index)?;
        self.load_from(at, ty)
    }

    /// Compares the length of a string and then each of its bytes.
    fn test_text(&mut self, text: &str, ty: Ty, val: Val, fail: BlockId) {
        let Some(value) = val else {
            mote_base::ice!("a string pattern met a value without bytes");
        };
        let (length, data) = if ty == Ty::StrSlice {
            let length = self.b.emit1(
                Op::Extract {
                    agg: value,
                    index: 0,
                },
                Type::I64,
                None,
            );
            let data = self.b.emit1(
                Op::Extract {
                    agg: value,
                    index: 1,
                },
                Type::Ptr,
                None,
            );
            (length, data)
        } else {
            self.string_parts(value)
        };
        let want = self.b.iconst(Type::I64, text.len() as u128);
        let cond = self.b.icmp(IntPred::Eq, length, want);
        self.branch_or_fail(cond, fail);
        for (at, byte) in text.bytes().enumerate() {
            let offset = self.pointer_offset(at as u64);
            let op = Op::PtrAdd {
                ptr: data,
                offset,
                inbounds: true,
            };
            let address = self.b.emit1(op, Type::Ptr, None);
            let op = Op::Load {
                ptr: address,
                align: 1,
            };
            let found = self.b.emit1(op, Type::I8, None);
            let want = self.b.iconst(Type::I8, u128::from(byte));
            let cond = self.b.icmp(IntPred::Eq, found, want);
            self.branch_or_fail(cond, fail);
        }
    }

    /// Tests the elements of a fixed array. An instance of a generic function
    /// can have an array too short for the pattern, which then fails.
    fn test_array(
        &mut self,
        ty: Ty,
        val: Val,
        at: Option<ValueId>,
        (prefix, rest, named, suffix): (&[PatId], bool, Option<PatId>, &[PatId]),
        fail: BlockId,
    ) {
        let Some((element, length)) = self.types.array(ty) else {
            mote_base::ice!("an array pattern of {ty:?}");
        };
        let written = (prefix.len() + suffix.len()) as u64;
        let fits = written == length || rest && written < length;
        if !fits {
            let never = self.b.iconst(Type::I1, 0);
            self.branch_or_fail(never, fail);
        }
        let base = at.or_else(|| {
            let value = val?;
            let slot = self.new_slot(ty);
            self.store_to(slot, ty, value);
            Some(slot)
        });
        let stride = self.types.layout(element).size;
        let from_end = length.saturating_sub(suffix.len() as u64);
        let front = prefix.iter().enumerate().map(|(i, &pat)| (i as u64, pat));
        let back = suffix
            .iter()
            .enumerate()
            .map(|(i, &pat)| (from_end + i as u64, pat));
        for (index, pat) in front.chain(back).collect::<Vec<_>>() {
            let sized = self.value_type(element).is_some();
            let address = match base {
                _ if !sized => None,
                Some(base) if fits => {
                    let offset = self.pointer_offset(stride * index);
                    let op = Op::PtrAdd {
                        ptr: base,
                        offset,
                        inbounds: true,
                    };
                    Some(self.b.emit1(op, Type::Ptr, None))
                }
                // Nothing runs here: the names still need a value.
                _ => Some(self.new_slot(element)),
            };
            let value = address.and_then(|address| self.load_from(address, element));
            let inside = address.filter(|_| at.is_some());
            mote_base::stack_guard(|| self.test_at(pat, value, inside, fail));
        }
        if let Some(named) = named {
            // The rest is a slice of the array where it is.
            let data = match base {
                Some(base) => base,
                None => self.new_slot(element),
            };
            let count = self
                .b
                .iconst(Type::I64, u128::from(length.saturating_sub(written)));
            let skipped = if fits { prefix.len() } else { 0 };
            self.bind_rest(named, element, data, skipped, count, fail);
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
