//! Slices: a length and the address of the first element.

use mote_base::Span;
use mote_types::body::{ExprId, ExprKind, Literal, LocalId, PatId};
use mote_types::comptime::has_indirections;
use mote_types::copy::{is_borrow, is_box, is_list, needs_drop};
use mote_types::sig::{Convention, SigKind};
use mote_types::ty::IntTy;
use mote_types::{Ty, TyList, adt_instance, item_signature};

use super::expr::Place;
use super::{Diverged, Lowered, Lowerer, Ref, Val, concrete, instance_name};
use crate::ir::{BinOp, BlockId, Callee, CalleeRef, FaultKind, IntPred, Op, Type, ValueId};

/// The elements a value holds in order.
pub(crate) struct Elements {
    pub len: ValueId,
    pub data: ValueId,
    pub element: Ty,
    /// Whether the elements are the bytes of a string.
    text: bool,
}

impl Lowerer<'_, '_> {
    /// Whether `ty` is a `Slice` or a `MutSlice`.
    pub(crate) fn is_slice(&self, ty: Ty) -> bool {
        self.map.slice_element(ty).is_some()
    }

    /// The length and the address of the elements of a slice.
    pub(crate) fn parts(&mut self, slice: ValueId) -> (ValueId, ValueId) {
        let len = self.extract(slice, 0, Type::I64);
        let data = self.extract(slice, 1, Type::Ptr);
        (len, data)
    }

    fn extract(&mut self, agg: ValueId, index: u32, ty: Type) -> ValueId {
        self.b.emit1(Op::Extract { agg, index }, ty, None)
    }

    /// The slice of `len` elements at `data`.
    pub(crate) fn make_slice(&mut self, len: ValueId, data: ValueId) -> ValueId {
        let Some(agg) = self.types.agg(&mut self.b.f, Ty::StrSlice) else {
            mote_base::ice!("a slice has no layout");
        };
        let fields = vec![len, data];
        self.b.emit1(Op::Make { agg, fields }, Type::Agg(agg), None)
    }

    /// An address for no elements: any that is not null.
    fn no_elements(&mut self) -> ValueId {
        let global = self.string_global(&"".into());
        self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None)
    }

    /// The element of `ty`, when it is a `List`.
    pub(crate) fn list_element(&self, ty: Ty) -> Option<Ty> {
        match ty {
            Ty::Adt(def, args) if is_list(&self.map, def) => args.as_slice().first().copied(),
            _ => None,
        }
    }

    /// The elements of an array, a slice, a list or a string. With `write`, a
    /// list is first made the only reference to its elements.
    pub(crate) fn elements(&mut self, base: ExprId, write: bool) -> Result<Elements, Diverged> {
        let ty = self.ty_of(base);
        if let Some(element) = self.list_element(ty) {
            let value = if write {
                let place = self.lower_place(base)?;
                let Some(address) = self.place_address(&place) else {
                    mote_base::ice!("a list without bytes");
                };
                self.list_isolate(ty, address, self.typed().typed.expr(base).span);
                self.load_from(address, ty)
            } else if self.is_place(base) {
                let place = self.lower_place(base)?;
                self.read_place(&place)
            } else {
                self.lower_expr(base)?
            };
            let Some(value) = value else {
                mote_base::ice!("a list without a value");
            };
            return Ok(self.list_elements(value, element));
        }
        let byte = Ty::Int(IntTy::U8);
        if let Some((element, length)) = self.types.array(ty) {
            let place = if self.is_place(base) {
                self.lower_place(base)?
            } else {
                self.spill(base)?
            };
            let data = match self.place_address(&place) {
                Some(address) => address,
                None => self.no_elements(),
            };
            let len = self.b.iconst(Type::I64, u128::from(length));
            return Ok(Elements {
                len,
                data,
                element,
                text: false,
            });
        }
        let typed = self.typed();
        if let ExprKind::Literal(Literal::String(text)) = &typed.typed.expr(base).kind {
            let global = self.string_global(text);
            let object = self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None);
            let data = self.at_offset(object, 32);
            let len = self.b.iconst(Type::I64, text.len() as u128);
            return Ok(Elements {
                len,
                data,
                element: byte,
                text: true,
            });
        }
        let Some(value) = self.lower_expr(base)? else {
            mote_base::ice!("a value without elements is sliced");
        };
        let (element, text) = match self.map.slice_element(ty) {
            Some(element) => (element, false),
            None => (byte, true),
        };
        let (len, data) = if ty == Ty::String {
            self.string_parts(value)
        } else {
            self.parts(value)
        };
        Ok(Elements {
            len,
            data,
            element,
            text,
        })
    }

    /// The length and the address of the elements of the list `value`.
    pub(crate) fn list_elements(&mut self, value: ValueId, element: Ty) -> Elements {
        let object = match self.b.ty(value) {
            Type::Agg(_) => self.extract(value, 0, Type::Ptr),
            _ => value,
        };
        let length = self.at_offset(object, 16);
        let load = Op::Load {
            ptr: length,
            align: 8,
        };
        let len = self.b.emit1(load, Type::I64, None);
        let align = self.types.layout(element).align.max(16);
        let data = self.at_offset(object, 32u64.next_multiple_of(align));
        Elements {
            len,
            data,
            element,
            text: false,
        }
    }

    /// Makes the list at `address` the only reference to its elements.
    pub(crate) fn list_isolate(&mut self, holder: Ty, address: ValueId, span: Span) {
        let Ty::Adt(_, args) = holder else {
            mote_base::ice!("{holder:?} is not a `List`");
        };
        let Some(function) = self.map.std_item("list", "list_isolate") else {
            mote_base::ice!("`std.list.list_isolate` is missing");
        };
        let signature = item_signature(self.cx, function);
        let SigKind::Fn(sig) = &signature.kind else {
            mote_base::ice!("`list_isolate` is not a function");
        };
        let sig = concrete(self.cx, sig.substitute(args.as_slice()));
        let ir_sig = self.ir_signature(&sig);
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, function, args);
        self.refer(name.clone(), Ref::Function((function, args)));
        let callee = Callee::Direct(CalleeRef {
            name,
            sig: ir_sig.clone(),
            suspends: false,
        });
        let op = Op::Call {
            callee,
            args: vec![address],
        };
        let loc = self.loc(span);
        self.b.emit(op, &ir_sig.rets, Some(loc));
    }

    pub(crate) fn at_offset(&mut self, ptr: ValueId, bytes: u64) -> ValueId {
        let offset = self.pointer_offset(bytes);
        let op = Op::PtrAdd {
            ptr,
            offset,
            inbounds: true,
        };
        self.b.emit1(op, Type::Ptr, None)
    }

    /// The address of the element at `index`.
    pub(crate) fn element_of(&mut self, data: ValueId, element: Ty, index: ValueId) -> ValueId {
        match self.types.layout(element).size {
            0 => data,
            _ => self.element_address(data, element, index),
        }
    }

    /// Faults where `bad` holds, after `std` has written what is wrong.
    fn fault_where(&mut self, bad: ValueId, said: &str, args: Vec<ValueId>, span: Span) {
        let fails = self.b.create_block();
        let goes_on = self.b.create_block();
        self.b.cond_br(bad, fails, goes_on);
        self.b.seal(fails);
        self.b.switch_to(fails);
        self.call_std("list", said, args, span);
        let loc = self.loc(span);
        let fault = self.fault_block(FaultKind::Reported, loc, &[]);
        self.b.br(fault, &[]);
        self.b.seal(goes_on);
        self.b.switch_to(goes_on);
    }

    /// Calls a function of `std` that takes values and gives none.
    fn call_std(&mut self, module: &str, name: &str, args: Vec<ValueId>, span: Span) {
        let Some(def) = self.map.std_item(module, name) else {
            mote_base::ice!("`std.{module}.{name}` is missing");
        };
        let signature = item_signature(self.cx, def);
        let SigKind::Fn(sig) = &signature.kind else {
            mote_base::ice!("`std.{module}.{name}` is not a function");
        };
        let ir_sig = self.ir_signature(sig);
        let map = self.map.clone();
        let type_args = TyList::new(&[]);
        let name = instance_name(self.cx, &map, def, type_args);
        self.refer(name.clone(), Ref::Function((def, type_args)));
        let callee = Callee::Direct(CalleeRef {
            name,
            sig: ir_sig.clone(),
            suspends: false,
        });
        let loc = self.loc(span);
        self.b
            .emit(Op::Call { callee, args }, &ir_sig.rets, Some(loc));
    }

    /// The place of one element of a slice, after its bounds check.
    pub(crate) fn slice_element_place(
        &mut self,
        base: ExprId,
        index: ExprId,
        write: bool,
        span: Span,
    ) -> Result<Place, Diverged> {
        let elements = self.elements(base, write)?;
        let Some(index) = self.lower_expr(index)? else {
            mote_base::ice!("an index without a value");
        };
        // A negative index is a large unsigned number.
        let outside = self.b.icmp(IntPred::Uge, index, elements.len);
        self.fault_where(outside, "index_fault", vec![index, elements.len], span);
        if self.value_type(elements.element).is_none() {
            return Ok(Place::Zst);
        }
        let addr = self.element_of(elements.data, elements.element, index);
        Ok(Place::Mem {
            addr,
            ty: elements.element,
        })
    }

    /// `base[start..end]`.
    pub(crate) fn slice(
        &mut self,
        base: ExprId,
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
        span: Span,
        write: bool,
    ) -> Lowered {
        let elements = self.elements(base, write)?;
        let len = elements.len;
        let written_start = match start {
            Some(start) => self.lower_expr(start)?,
            None => None,
        };
        let written_end = match end {
            Some(end) => self.lower_expr(end)?,
            None => None,
        };
        if written_start.is_none() && written_end.is_none() {
            return Ok(Some(self.make_slice(len, elements.data)));
        }
        let from = match written_start {
            Some(from) => from,
            None => self.b.iconst(Type::I64, 0),
        };
        let to = written_end.unwrap_or(len);
        let inclusive = inclusive && written_end.is_some();
        // The end after the last element taken.
        let (past, outside) = if inclusive {
            let outside = self.b.icmp(IntPred::Uge, to, len);
            let one = self.b.iconst(Type::I64, 1);
            let past = self
                .b
                .emit1(Op::Binary(BinOp::Add, to, one), Type::I64, None);
            (past, outside)
        } else {
            (to, self.b.icmp(IntPred::Ugt, to, len))
        };
        let crossed = self.b.icmp(IntPred::Ugt, from, past);
        let bad = self
            .b
            .emit1(Op::Binary(BinOp::Or, outside, crossed), Type::I1, None);
        let flag = self.b.iconst(Type::I8, u128::from(inclusive));
        self.fault_where(bad, "range_fault", vec![from, to, flag, len], span);
        if elements.text {
            if written_start.is_some() {
                self.check_boundary(elements.data, len, from, span);
            }
            if written_end.is_some() {
                self.check_boundary(elements.data, len, past, span);
            }
        }
        let count = self
            .b
            .emit1(Op::Binary(BinOp::Sub, past, from), Type::I64, None);
        let data = self.element_of(elements.data, elements.element, from);
        Ok(Some(self.make_slice(count, data)))
    }

    /// Faults when the byte at `index` continues a character.
    fn check_boundary(&mut self, data: ValueId, len: ValueId, index: ValueId, span: Span) {
        let inside = self.b.create_block();
        let done = self.b.create_block();
        let at_end = self.b.icmp(IntPred::Eq, index, len);
        self.b.cond_br(at_end, done, inside);
        self.b.seal(inside);
        self.b.switch_to(inside);
        let address = self.element_address(data, Ty::Int(IntTy::U8), index);
        let load = Op::Load {
            ptr: address,
            align: 1,
        };
        let byte = self.b.emit1(load, Type::I8, None);
        let mask = self.b.iconst(Type::I8, 0xC0);
        let top = self
            .b
            .emit1(Op::Binary(BinOp::And, byte, mask), Type::I8, None);
        let continued = self.b.iconst(Type::I8, 0x80);
        let bad = self.b.icmp(IntPred::Eq, top, continued);
        self.fault_where(bad, "boundary_fault", vec![index], span);
        self.b.br(done, &[]);
        self.b.seal(done);
        self.b.switch_to(done);
    }

    /// How each parameter is passed. A `read` one goes by address when the
    /// result may borrow elements that stand in its own bytes.
    pub(super) fn effective(
        &self,
        declared: &[(Convention, Ty)],
        ret: Ty,
    ) -> Vec<(Convention, Ty)> {
        let lends = is_borrow(self.cx, &self.map, ret);
        declared
            .iter()
            .map(|&(convention, ty)| match convention {
                Convention::Read
                    if lends && self.holds_array(ty) && has_indirections(self.cx, ty) =>
                {
                    (Convention::Var, ty)
                }
                _ => (convention, ty),
            })
            .collect()
    }

    /// Whether a value of `ty` has the elements of an array in its own bytes.
    fn holds_array(&self, ty: Ty) -> bool {
        let Ty::Adt(def, args) = ty else {
            return false;
        };
        if self.map.array_def() == Some(def) {
            return true;
        }
        if self.map.represented(ty) != ty || self.map.std_item("list", "List") == Some(def) {
            return false;
        }
        adt_instance(self.cx, (def, args)).is_some_and(|adt| {
            adt.variants
                .iter()
                .flat_map(|v| &v.fields)
                .any(|f| mote_base::stack_guard(|| self.holds_array(f.ty)))
        })
    }

    /// The body of `mem.get`: the value at the place.
    pub(super) fn get(&mut self, declared: &[(Convention, Ty)]) {
        let source = self.param(0);
        let holder = declared[0].1;
        let ty = self.referred(holder);
        let mut address = self.read_local(source);
        if let Some(value) = address
            && self.boxed(holder)
        {
            address = Some(self.box_call("box_payload", holder, value));
        }
        let value = address.and_then(|address| self.load_from(address, ty));
        if needs_drop(self.cx, &self.map, ty) {
            self.retain_at(address, ty);
        }
        self.ret(value);
    }

    /// The body of `mem.set`: the old value at the place drops.
    pub(super) fn set(&mut self, declared: &[(Convention, Ty)]) {
        let (dest, value) = (self.param(0), self.param(1));
        let ty = declared[1].1;
        let holder = declared[0].1;
        let address = if self.boxed(holder) {
            let at = self.argument_address(0);
            Some(self.box_call("box_isolate", holder, at))
        } else {
            self.read_local(dest)
        };
        let new = self.read_local(value);
        // The parameter's value moves into the place, so it is not dropped.
        self.set_flag(value, &[], false);
        if let (Some(address), Some(new)) = (address, new) {
            let old = self.droppable(ty).then(|| {
                let slot = self.new_slot(ty);
                if let Some(old) = self.load_from(address, ty) {
                    self.store_to(slot, ty, old);
                }
                slot
            });
            self.store_to(address, ty, new);
            if let Some(old) = old {
                self.drop_at(Some(old), ty, None, &[]);
            }
        }
        self.clean_scopes(0);
        self.ret(None);
    }

    /// The body of `element`: the address of one element of a slice.
    pub(super) fn element(&mut self) {
        let (items, at) = (self.param(0), self.param(1));
        let ty = self.body.typed.local(items).ty;
        let Some(element) = self.map.slice_element(ty) else {
            mote_base::ice!("`element` takes a slice");
        };
        let (Some(items), Some(at)) = (self.read_local(items), self.read_local(at)) else {
            mote_base::ice!("a slice or an index without a value");
        };
        let (_, data) = self.parts(items);
        let address = self.element_of(data, element, at);
        self.ret(Some(address));
    }

    /// Whether `ty` is a `Box`.
    fn boxed(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Adt(def, _) if is_box(&self.map, def))
    }

    /// Calls the function `name` of `std.mem` for the box type `holder`, which
    /// gives the address of the value of the box.
    fn box_call(&mut self, name: &str, holder: Ty, arg: ValueId) -> ValueId {
        let Ty::Adt(_, args) = holder else {
            mote_base::ice!("{holder:?} is not a `Box`");
        };
        let Some(function) = self.map.std_item("mem", name) else {
            mote_base::ice!("`std.mem` has no `{name}`");
        };
        let signature = item_signature(self.cx, function);
        let SigKind::Fn(sig) = &signature.kind else {
            mote_base::ice!("`{name}` is not a function");
        };
        let sig = concrete(self.cx, sig.substitute(args.as_slice()));
        let ir_sig = self.ir_signature(&sig);
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, function, args);
        self.refer(name.clone(), Ref::Function((function, args)));
        let callee = Callee::Direct(CalleeRef {
            name,
            sig: ir_sig,
            suspends: false,
        });
        let op = Op::Call {
            callee,
            args: vec![arg],
        };
        self.b.emit1(op, Type::Ptr, None)
    }

    fn param(&self, at: usize) -> LocalId {
        self.body.typed.params[at]
    }

    /// The type a `MutRef` refers to.
    fn referred(&self, ty: Ty) -> Ty {
        match ty {
            Ty::Adt(_, args) => args.as_slice()[0],
            _ => mote_base::ice!("{ty:?} is not a `MutRef`"),
        }
    }

    pub(super) fn ret(&mut self, value: Val) {
        let values = value.into_iter().collect();
        self.b.emit(Op::Ret(values), &[], None);
    }

    /// Tests the elements of a slice against an array pattern, whose `var`
    /// bindings name them where they are.
    pub(crate) fn test_slice(
        &mut self,
        element: Ty,
        value: ValueId,
        (prefix, rest, named, suffix): (&[PatId], bool, Option<PatId>, &[PatId]),
        fail: BlockId,
    ) {
        let (len, data) = self.parts(value);
        let written = (prefix.len() + suffix.len()) as u128;
        let written = self.b.iconst(Type::I64, written);
        let pred = if rest { IntPred::Uge } else { IntPred::Eq };
        let fits = self.b.icmp(pred, len, written);
        self.branch_or_fail(fits, fail);
        for (at, &pat) in prefix.iter().enumerate() {
            let index = self.b.iconst(Type::I64, at as u128);
            self.test_element(pat, element, data, index, fail);
        }
        for (at, &pat) in suffix.iter().enumerate() {
            let back = self.b.iconst(Type::I64, (suffix.len() - at) as u128);
            let index = self
                .b
                .emit1(Op::Binary(BinOp::Sub, len, back), Type::I64, None);
            self.test_element(pat, element, data, index, fail);
        }
        if let Some(named) = named {
            let count = self
                .b
                .emit1(Op::Binary(BinOp::Sub, len, written), Type::I64, None);
            self.bind_rest(named, element, data, prefix.len(), count, fail);
        }
    }

    fn test_element(
        &mut self,
        pat: PatId,
        element: Ty,
        data: ValueId,
        index: ValueId,
        fail: BlockId,
    ) {
        let sized = self.value_type(element).is_some();
        let address = sized.then(|| self.element_of(data, element, index));
        let value = address.and_then(|address| self.load_from(address, element));
        mote_base::stack_guard(|| self.test_at(pat, value, address, fail));
    }

    /// Binds the slice of the `count` elements after the first `skipped`.
    pub(crate) fn bind_rest(
        &mut self,
        named: PatId,
        element: Ty,
        data: ValueId,
        skipped: usize,
        count: ValueId,
        fail: BlockId,
    ) {
        let index = self.b.iconst(Type::I64, skipped as u128);
        let from = self.element_of(data, element, index);
        let rest = self.make_slice(count, from);
        mote_base::stack_guard(|| self.test_at(named, Some(rest), None, fail));
    }
}
