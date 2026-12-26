//! Fixed arrays: their values are built in memory and their elements are
//! reached by address.

use mote_base::Span;
use mote_types::Ty;
use mote_types::body::ExprId;

use super::{Diverged, Lowered, Lowerer};
use crate::ir::{BinOp, FaultKind, IntPred, Op, Type, ValueId};
use crate::lower::expr::Place;

impl Lowerer<'_, '_> {
    fn array_type(&self, ty: Ty) -> (Ty, u64) {
        self.types
            .array(ty)
            .unwrap_or_else(|| mote_base::ice!("the type {ty:?} is not an array"))
    }

    /// The address `index` elements of `element` after `base`.
    pub(super) fn element_address(
        &mut self,
        base: ValueId,
        element: Ty,
        index: ValueId,
    ) -> ValueId {
        let stride = self.types.layout(element).size;
        let stride = self.b.iconst(Type::I64, u128::from(stride));
        let offset = self
            .b
            .emit1(Op::Binary(BinOp::Mul, index, stride), Type::I64, None);
        let to = self.b.f.pointer_int();
        let offset = self.convert_int(offset, Type::I64, false, to);
        let op = Op::PtrAdd {
            ptr: base,
            offset,
            inbounds: true,
        };
        self.b.emit1(op, Type::Ptr, None)
    }

    /// The element of an array place, after its bounds check.
    pub(crate) fn element_place(
        &mut self,
        base: &Place,
        base_ty: Ty,
        index: ExprId,
        span: Span,
    ) -> Result<Place, Diverged> {
        let (element, length) = self.array_type(base_ty);
        let Some(index) = self.lower_expr(index)? else {
            mote_base::ice!("an index without a value");
        };
        let bound = self.b.iconst(Type::I64, u128::from(length));
        // A negative index is a large unsigned number.
        let outside = self.b.icmp(IntPred::Uge, index, bound);
        let loc = self.loc(span);
        let kind = FaultKind::IndexOutOfBounds(length as u32);
        self.fault_if(outside, kind, loc, &[index]);
        // No index is inside an empty array.
        if length == 0 {
            self.b.emit(Op::Unreachable, &[], None);
            return Err(Diverged);
        }
        let base = match base {
            Place::Mem { addr, .. } => *addr,
            Place::Zst => return Ok(Place::Zst),
            Place::Var { .. } => mote_base::ice!("an indexed array lives in a register"),
        };
        if self.value_type(element).is_none() {
            return Ok(Place::Zst);
        }
        let addr = self.element_address(base, element, index);
        Ok(Place::Mem { addr, ty: element })
    }

    /// A place holding the value of an expression that names no storage.
    pub(crate) fn spill(&mut self, id: ExprId) -> Result<Place, Diverged> {
        let ty = self.ty_of(id);
        let Some(value) = self.lower_expr(id)? else {
            return Ok(Place::Zst);
        };
        let addr = self.new_slot(ty);
        self.store_to(addr, ty, value);
        Ok(Place::Mem { addr, ty })
    }

    /// `[a, b, c]`.
    pub(crate) fn array(&mut self, ty: Ty, elements: &[ExprId]) -> Lowered {
        let (element, _) = self.array_type(ty);
        let slot = self.value_type(ty).map(|_| self.new_slot(ty));
        let stride = self.types.layout(element).size;
        for (at, &written) in elements.iter().enumerate() {
            let value = self.lower_expr(written)?;
            if let (Some(slot), Some(value)) = (slot, value) {
                let index = self.b.iconst(Type::I64, at as u128);
                let addr = match stride {
                    0 => slot,
                    _ => self.element_address(slot, element, index),
                };
                self.store_to(addr, element, value);
            }
        }
        for &element in elements {
            self.take(element);
        }
        Ok(slot.and_then(|slot| self.load_from(slot, ty)))
    }

    /// `[v; N]`: `v` is evaluated once and stored `N` times.
    pub(crate) fn repeat(&mut self, ty: Ty, value: ExprId) -> Lowered {
        let (element, length) = self.array_type(ty);
        let value = self.lower_expr(value)?;
        let (Some(_), Some(value)) = (self.value_type(ty), value) else {
            return Ok(None);
        };
        let slot = self.new_slot(ty);
        let header = self.b.create_block();
        let at = self.b.f.add_param(header, Type::I64);
        let body = self.b.create_block();
        let done = self.b.create_block();
        let zero = self.b.iconst(Type::I64, 0);
        self.b.br(header, &[zero]);
        self.b.switch_to(header);
        let bound = self.b.iconst(Type::I64, u128::from(length));
        let more = self.b.icmp(IntPred::Ult, at, bound);
        self.b.cond_br(more, body, done);
        self.b.seal(body);
        self.b.switch_to(body);
        let addr = self.element_address(slot, element, at);
        self.store_to(addr, element, value);
        let one = self.b.iconst(Type::I64, 1);
        let next = self
            .b
            .emit1(Op::Binary(BinOp::Add, at, one), Type::I64, None);
        self.b.br(header, &[next]);
        self.b.seal(header);
        self.b.seal(done);
        self.b.switch_to(done);
        Ok(self.load_from(slot, ty))
    }
}
