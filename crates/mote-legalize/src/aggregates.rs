//! Aggregate values become scalars, or bytes in stack slots.
//!
//! A value of a layout that fits in registers is one or two scalar values.
//! Any other aggregate value is the address of a slot that is written once;
//! block parameters of that kind are slots that edges copy into.

use std::collections::BTreeMap;

use mote_ir::analysis::reverse_postorder;
use mote_ir::cleanup::compact;
use mote_ir::pass::{Pass, PassInfo};
use mote_ir::{
    AggClass, AggField, AggLayout, BlockId, Callee, CastOp, Edge, FieldKind, Function, InstId,
    IntPred, Level, Op, Signature, Tag, Type, ValueId,
};

use crate::emit::Emit;

/// Replaces aggregate values, parameters and results by what they are made of.
pub struct LowerAggregates;

impl Pass for LowerAggregates {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "lower_aggregates",
            input: Level::L1,
            output: Level::L2,
        }
    }

    fn run(&self, f: &mut Function) {
        let order = reverse_postorder(f);
        let mut state = State {
            repr: vec![None; f.values.len()],
            old_params: f.blocks.iter().map(|b| b.params.clone()).collect(),
            hoisted: Emit::new(),
            alias: BTreeMap::new(),
            f,
        };
        state.lower_params();
        for block in order {
            state.lower_block(block);
        }
        state.finish();
    }
}

/// What stands for an old aggregate value.
#[derive(Clone, Debug)]
enum Repr {
    /// The scalars of the value, in the order of its layout.
    Parts(Vec<ValueId>),
    /// The address of a slot that holds the value.
    Mem(ValueId),
}

struct State<'a> {
    f: &'a mut Function,
    repr: Vec<Option<Repr>>,
    old_params: Vec<Vec<ValueId>>,
    /// Slot addresses, placed at the start of the entry block.
    hoisted: Emit,
    /// Old scalar results that are now another value.
    alias: BTreeMap<ValueId, ValueId>,
}

impl State<'_> {
    fn finish(mut self) {
        let hoisted = std::mem::take(&mut self.hoisted.ids);
        let entry = &mut self.f.blocks[0];
        let mut insts = hoisted;
        insts.append(&mut entry.insts);
        entry.insts = insts;

        self.f.sig = self.flat_sig(&self.f.sig);

        let alias = std::mem::take(&mut self.alias);
        let resolve = |mut v: ValueId| {
            while let Some(&next) = alias.get(&v) {
                v = next;
            }
            v
        };
        self.f.replace_uses(resolve);
        compact(self.f);
    }

    // Types ---------------------------------------------------------------

    fn flat_types(&self, ty: Type) -> Vec<Type> {
        match ty {
            Type::Agg(id) => match &self.f.agg(id).class {
                AggClass::Regs(parts) => parts.iter().map(|&(_, t)| t).collect(),
                AggClass::Zst => Vec::new(),
                AggClass::Memory => vec![Type::Ptr],
            },
            _ => vec![ty],
        }
    }

    /// A memory aggregate is passed as the address of a value the callee only
    /// reads, and returned as the address of a value the callee owns.
    fn flat_sig(&self, sig: &Signature) -> Signature {
        let memory_ret = match sig.rets.as_slice() {
            [Type::Agg(id)] if self.f.agg(*id).class == AggClass::Memory => {
                let layout = self.f.agg(*id);
                Some((layout.size, layout.align))
            }
            _ => sig.memory_ret,
        };
        Signature {
            params: sig
                .params
                .iter()
                .flat_map(|&t| self.flat_types(t))
                .collect(),
            rets: sig.rets.iter().flat_map(|&t| self.flat_types(t)).collect(),
            noreturn: sig.noreturn,
            memory_ret,
        }
    }

    fn layout_of(&self, ty: Type) -> AggLayout {
        match ty {
            Type::Agg(id) => self.f.agg(id).clone(),
            _ => mote_base::ice!("{ty:?} is not an aggregate"),
        }
    }

    fn pointer_int(&self) -> Type {
        self.f.pointer_int()
    }

    fn size_of(&self, ty: Type) -> u64 {
        ty.size(self.f.pointer_bits)
            .unwrap_or_else(|| mote_base::ice!("{ty:?} has no size"))
    }

    // Parameters ----------------------------------------------------------

    fn lower_params(&mut self) {
        for at in 0..self.f.blocks.len() {
            let mut params = Vec::new();
            for param in self.old_params[at].clone() {
                let ty = self.f.ty(param);
                let Type::Agg(_) = ty else {
                    params.push(param);
                    continue;
                };
                let layout = self.layout_of(ty);
                match layout.class {
                    AggClass::Memory => {
                        // The function takes the address of a value it only reads.
                        let address = if at == 0 {
                            let address = self.f.new_value(Type::Ptr);
                            params.push(address);
                            address
                        } else {
                            self.new_slot(layout.size, layout.align)
                        };
                        self.repr[param.index()] = Some(Repr::Mem(address));
                    }
                    _ => {
                        let types = self.flat_types(ty);
                        let new: Vec<ValueId> =
                            types.into_iter().map(|t| self.f.new_value(t)).collect();
                        params.extend(&new);
                        self.repr[param.index()] = Some(Repr::Parts(new));
                    }
                }
            }
            self.f.blocks[at].params = params;
        }
    }

    fn new_slot(&mut self, size: u64, align: u64) -> ValueId {
        let slot = self.f.new_slot(size, align);
        self.hoisted.one(self.f, Op::Slot(slot), Type::Ptr)
    }

    // Blocks --------------------------------------------------------------

    fn lower_block(&mut self, block: BlockId) {
        let ids: Vec<InstId> = self.f.block_insts(block).collect();
        let mut out = Emit::new();
        for id in ids {
            let inst = self.f.inst(id).clone();
            out.loc = inst.loc;
            if inst.op.is_terminator() {
                self.lower_terminator(&mut out, inst.op, inst.results);
            } else {
                self.lower_inst(&mut out, id, inst.op, inst.results);
            }
        }
        out.finish(self.f, block);
    }

    fn lower_terminator(&mut self, out: &mut Emit, op: Op, results: Vec<ValueId>) {
        let op = match op {
            Op::Br(edge) => {
                let (args, copies) = self.plan(&edge);
                self.copy_all(out, &copies);
                Op::Br(Edge::new(edge.block, args))
            }
            Op::CondBr { cond, then, other } => Op::CondBr {
                cond,
                then: self.split(out, then),
                other: self.split(out, other),
            },
            Op::Switch {
                value,
                default,
                cases,
            } => Op::Switch {
                value,
                default: self.split(out, default),
                cases: cases
                    .into_iter()
                    .map(|(v, edge)| (v, self.split(out, edge)))
                    .collect(),
            },
            Op::Ret(values) => Op::Ret(self.flatten(&values)),
            other => other,
        };
        out.inst(self.f, op, results);
    }

    fn flatten(&self, values: &[ValueId]) -> Vec<ValueId> {
        let mut flat = Vec::new();
        for &v in values {
            match self.repr.get(v.index()).and_then(Option::as_ref) {
                None => flat.push(v),
                Some(Repr::Parts(parts)) => flat.extend(parts),
                Some(Repr::Mem(address)) => flat.push(*address),
            }
        }
        flat
    }

    /// The arguments of an edge, and the memory aggregates it copies:
    /// destination, source and size.
    fn plan(&self, edge: &Edge) -> (Vec<ValueId>, Vec<(ValueId, ValueId, u64)>) {
        let mut args = Vec::new();
        let mut copies = Vec::new();
        let params = &self.old_params[edge.block.index()];
        for (&param, &arg) in params.iter().zip(&edge.args) {
            match self.repr.get(arg.index()).and_then(Option::as_ref) {
                None => args.push(arg),
                Some(Repr::Parts(parts)) => args.extend(parts),
                Some(Repr::Mem(source)) => {
                    let Some(Repr::Mem(dest)) = self.repr[param.index()] else {
                        mote_base::ice!(
                            "a memory aggregate is passed to a parameter of another kind"
                        );
                    };
                    let size = self.layout_of(self.f.ty(param)).size;
                    copies.push((dest, *source, size));
                }
            }
        }
        (args, copies)
    }

    /// Copies through staging slots, so that no source is overwritten first.
    fn copy_all(&mut self, out: &mut Emit, copies: &[(ValueId, ValueId, u64)]) {
        let mut staged = Vec::new();
        for &(dest, source, size) in copies {
            let stage = self.new_slot(size, 16);
            out.op(
                self.f,
                Op::Memcpy {
                    dst: stage,
                    src: source,
                    size,
                },
                &[],
            );
            staged.push((dest, stage, size));
        }
        for (dest, stage, size) in staged {
            out.op(
                self.f,
                Op::Memcpy {
                    dst: dest,
                    src: stage,
                    size,
                },
                &[],
            );
        }
    }

    /// The edge, through a new block when it copies aggregates.
    fn split(&mut self, out: &Emit, edge: Edge) -> Edge {
        let (args, copies) = self.plan(&edge);
        if copies.is_empty() {
            return Edge::new(edge.block, args);
        }
        let new = self.f.new_block();
        let mut body = Emit::new();
        body.loc = out.loc;
        self.copy_all(&mut body, &copies);
        body.op(self.f, Op::Br(Edge::new(edge.block, args)), &[]);
        body.finish(self.f, new);
        Edge::new(new, Vec::new())
    }

    // Instructions --------------------------------------------------------

    fn repr_of(&self, v: ValueId) -> Repr {
        match self.repr.get(v.index()).and_then(Option::as_ref) {
            Some(r) => r.clone(),
            None => Repr::Parts(vec![v]),
        }
    }

    fn parts_of(&self, v: ValueId) -> Vec<ValueId> {
        match self.repr_of(v) {
            Repr::Parts(parts) => parts,
            Repr::Mem(_) => mote_base::ice!("an aggregate in memory where scalars are expected"),
        }
    }

    fn set(&mut self, old: ValueId, repr: Repr) {
        self.repr[old.index()] = Some(repr);
    }

    /// Gives the old result of a scalar the value that now stands for it.
    fn bind(&mut self, old: ValueId, repr: Repr) {
        if let Type::Agg(_) = self.f.ty(old) {
            self.set(old, repr);
        } else if let Repr::Parts(parts) = repr
            && let [value] = parts.as_slice()
        {
            self.alias.insert(old, *value);
        } else {
            mote_base::ice!("a scalar field is not one scalar");
        }
    }

    fn lower_inst(&mut self, out: &mut Emit, id: InstId, op: Op, results: Vec<ValueId>) {
        match op {
            Op::Make { agg, fields } => {
                let layout = self.f.agg(agg).clone();
                let repr = self.build(out, &layout, 0, &fields);
                self.set(results[0], repr);
            }
            Op::VariantMake {
                agg,
                variant,
                fields,
            } => {
                let layout = self.f.agg(agg).clone();
                let repr = self.build(out, &layout, variant as usize, &fields);
                self.set(results[0], repr);
            }
            Op::Extract { agg, index } => {
                let repr = self.field(out, agg, 0, index as usize);
                self.bind(results[0], repr);
            }
            Op::VariantField {
                agg,
                variant,
                index,
            } => {
                let repr = self.field(out, agg, variant as usize, index as usize);
                self.bind(results[0], repr);
            }
            Op::Insert { agg, index, value } => {
                let repr = self.insert(out, agg, index as usize, value);
                self.set(results[0], repr);
            }
            Op::TagOf(agg) => {
                let layout = self.layout_of(self.f.ty(agg));
                let repr = self.repr_of(agg);
                let tag = self.tag_scalar(out, &layout, &repr);
                let decoded = self.decode_tag(out, &layout.tag, tag);
                self.alias.insert(results[0], decoded);
            }
            Op::LoadAgg { ptr } => {
                let layout = self.layout_of(self.f.ty(results[0]));
                let repr = match layout.class {
                    AggClass::Memory => {
                        let slot = self.new_slot(layout.size, layout.align);
                        out.op(
                            self.f,
                            Op::Memcpy {
                                dst: slot,
                                src: ptr,
                                size: layout.size,
                            },
                            &[],
                        );
                        Repr::Mem(slot)
                    }
                    _ => self.load_repr(out, ptr, 0, self.kind_of(self.f.ty(results[0]))),
                };
                self.set(results[0], repr);
            }
            Op::StoreAgg { value, ptr } => {
                let ty = self.f.ty(value);
                let repr = self.repr_of(value);
                self.store_repr(out, ptr, 0, self.kind_of(ty), &repr);
            }
            Op::FieldAddr {
                agg,
                ptr,
                variant,
                field,
            } => {
                let offset =
                    self.f.agg(agg).variants[variant as usize].fields[field as usize].offset;
                let address = self.addr(out, ptr, offset);
                self.alias.insert(results[0], address);
            }
            Op::Select(cond, a, b) if self.f.ty(a).is_agg() => {
                let repr = match (self.repr_of(a), self.repr_of(b)) {
                    (Repr::Parts(x), Repr::Parts(y)) => {
                        let mut parts = Vec::new();
                        for (x, y) in x.into_iter().zip(y) {
                            let ty = self.f.ty(x);
                            parts.push(out.one(self.f, Op::Select(cond, x, y), ty));
                        }
                        Repr::Parts(parts)
                    }
                    (Repr::Mem(x), Repr::Mem(y)) => {
                        Repr::Mem(out.one(self.f, Op::Select(cond, x, y), Type::Ptr))
                    }
                    _ => mote_base::ice!("a select between aggregates of two representations"),
                };
                self.set(results[0], repr);
            }
            Op::Call { callee, args } => {
                let args = self.flatten(&args);
                let callee = match callee {
                    Callee::Direct(mut direct) => {
                        direct.sig = self.flat_sig(&direct.sig);
                        Callee::Direct(direct)
                    }
                    Callee::Indirect(sig) => Callee::Indirect(self.flat_sig(&sig)),
                    other @ Callee::Intrinsic(_) => other,
                };
                let mut new_results = Vec::new();
                for old in results {
                    if let Type::Agg(id) = self.f.ty(old) {
                        let types = self.flat_types(self.f.ty(old));
                        let parts: Vec<ValueId> =
                            types.into_iter().map(|t| self.f.new_value(t)).collect();
                        new_results.extend(&parts);
                        if self.f.agg(id).class == AggClass::Memory {
                            self.set(old, Repr::Mem(parts[0]));
                        } else {
                            self.set(old, Repr::Parts(parts));
                        }
                    } else {
                        new_results.push(old);
                    }
                }
                out.inst(self.f, Op::Call { callee, args }, new_results);
            }
            // The machine retains and drops a value by calling its glue.
            Op::Retain { ptr, mut glue } | Op::DropValue { ptr, mut glue, .. } => {
                glue.sig = self.flat_sig(&glue.sig);
                let call = Op::Call {
                    callee: Callee::Direct(glue),
                    args: vec![ptr],
                };
                out.inst(self.f, call, results);
            }
            Op::FuncAddr(mut target) => {
                target.sig = self.flat_sig(&target.sig);
                out.inst(self.f, Op::FuncAddr(target), results);
            }
            _ => {
                if results.iter().any(|&r| self.f.ty(r).is_agg()) {
                    mote_base::ice!("an aggregate result of an instruction that does not make one");
                }
                out.ids.push(id);
            }
        }
    }

    fn kind_of(&self, ty: Type) -> FieldKind {
        match ty {
            Type::Agg(id) => FieldKind::Agg(id),
            scalar => FieldKind::Scalar(scalar),
        }
    }

    // Layout helpers ------------------------------------------------------

    /// The scalars of a field, with their offsets from the field.
    fn field_parts(&self, kind: FieldKind) -> Vec<(u64, Type)> {
        match kind {
            FieldKind::Zst => Vec::new(),
            FieldKind::Scalar(t) => vec![(0, t)],
            FieldKind::Agg(id) => match &self.f.agg(id).class {
                AggClass::Regs(parts) => parts.clone(),
                AggClass::Zst => Vec::new(),
                AggClass::Memory => {
                    mote_base::ice!("a memory aggregate inside an aggregate held in registers")
                }
            },
        }
    }

    fn part_at(&self, container: &[(u64, Type)], offset: u64) -> usize {
        container
            .iter()
            .position(|&(o, _)| o == offset)
            .unwrap_or_else(|| mote_base::ice!("no scalar at offset {offset} of an aggregate"))
    }

    fn coerce(&mut self, out: &mut Emit, value: ValueId, to: Type) -> ValueId {
        let from = self.f.ty(value);
        if from == to {
            return value;
        }
        if from.size(self.f.pointer_bits) != to.size(self.f.pointer_bits) {
            mote_base::ice!("a scalar of {from:?} where {to:?} is stored");
        }
        out.one(self.f, Op::Cast(CastOp::Bitcast, value), to)
    }

    fn addr(&mut self, out: &mut Emit, base: ValueId, offset: u64) -> ValueId {
        if offset == 0 {
            return base;
        }
        let int = self.pointer_int();
        let offset = out.one(self.f, Op::Iconst(u128::from(offset)), int);
        out.one(
            self.f,
            Op::PtrAdd {
                ptr: base,
                offset,
                inbounds: true,
            },
            Type::Ptr,
        )
    }

    fn mark(&mut self, out: &mut Emit, ty: Type, mark: u128) -> ValueId {
        if ty == Type::Ptr {
            if mark == 0 {
                return out.one(self.f, Op::Null, Type::Ptr);
            }
            let int = self.pointer_int();
            let value = out.one(self.f, Op::Iconst(mark), int);
            return self.coerce(out, value, Type::Ptr);
        }
        out.one(self.f, Op::Iconst(mark), ty)
    }

    /// The offset, type and pattern that name a variant, if it has any.
    fn variant_mark(layout: &AggLayout, variant: usize) -> Option<(u64, Type, u128)> {
        match &layout.tag {
            Tag::None => None,
            Tag::Tagged { ty, marks } => Some((0, *ty, marks[variant])),
            Tag::Niche {
                offset,
                ty,
                untagged,
                marks,
            } => {
                if variant == *untagged as usize {
                    None
                } else {
                    marks[variant].map(|m| (*offset, *ty, m))
                }
            }
        }
    }

    // Aggregate operations ------------------------------------------------

    fn build(
        &mut self,
        out: &mut Emit,
        layout: &AggLayout,
        variant: usize,
        fields: &[ValueId],
    ) -> Repr {
        let declared: Vec<AggField> = layout.variants[variant]
            .fields
            .iter()
            .copied()
            .filter(|f| f.kind != FieldKind::Zst)
            .collect();
        if declared.len() != fields.len() {
            mote_base::ice!("an aggregate is made from the wrong number of fields");
        }
        let mark = Self::variant_mark(layout, variant);
        match &layout.class {
            AggClass::Memory => {
                let slot = self.new_slot(layout.size, layout.align);
                for (field, &value) in declared.iter().zip(fields) {
                    let repr = self.repr_of(value);
                    self.store_repr(out, slot, field.offset, field.kind, &repr);
                }
                if let Some((offset, ty, pattern)) = mark {
                    let value = self.mark(out, ty, pattern);
                    let address = self.addr(out, slot, offset);
                    let align = self.size_of(ty);
                    out.op(
                        self.f,
                        Op::Store {
                            value,
                            ptr: address,
                            align,
                        },
                        &[],
                    );
                }
                Repr::Mem(slot)
            }
            AggClass::Regs(container) => {
                let mut slots: Vec<Option<ValueId>> = vec![None; container.len()];
                for (field, &value) in declared.iter().zip(fields) {
                    let parts = self.parts_of(value);
                    for (&(rel, _), part) in self.field_parts(field.kind).iter().zip(parts) {
                        let at = self.part_at(container, field.offset + rel);
                        slots[at] = Some(self.coerce(out, part, container[at].1));
                    }
                }
                if let Some((offset, ty, pattern)) = mark {
                    let at = self.part_at(container, offset);
                    let value = self.mark(out, ty, pattern);
                    slots[at] = Some(self.coerce(out, value, container[at].1));
                }
                let mut parts = Vec::new();
                for (slot, &(_, ty)) in slots.into_iter().zip(container) {
                    parts.push(match slot {
                        Some(v) => v,
                        None => out.zero(self.f, ty),
                    });
                }
                Repr::Parts(parts)
            }
            AggClass::Zst => Repr::Parts(Vec::new()),
        }
    }

    fn field(&mut self, out: &mut Emit, agg: ValueId, variant: usize, index: usize) -> Repr {
        let layout = self.layout_of(self.f.ty(agg));
        let field = layout.variants[variant].fields[index];
        match (self.repr_of(agg), &layout.class) {
            (Repr::Mem(base), _) => self.load_repr(out, base, field.offset, field.kind),
            (Repr::Parts(parts), AggClass::Regs(container)) => {
                let mut out_parts = Vec::new();
                for (rel, ty) in self.field_parts(field.kind) {
                    let at = self.part_at(container, field.offset + rel);
                    out_parts.push(self.coerce(out, parts[at], ty));
                }
                Repr::Parts(out_parts)
            }
            _ => mote_base::ice!("a field of an aggregate with no scalars"),
        }
    }

    fn insert(&mut self, out: &mut Emit, agg: ValueId, index: usize, value: ValueId) -> Repr {
        let layout = self.layout_of(self.f.ty(agg));
        let field = layout.variants[0].fields[index];
        let new = self.repr_of(value);
        match (self.repr_of(agg), &layout.class) {
            (Repr::Mem(old), _) => {
                let slot = self.new_slot(layout.size, layout.align);
                out.op(
                    self.f,
                    Op::Memcpy {
                        dst: slot,
                        src: old,
                        size: layout.size,
                    },
                    &[],
                );
                self.store_repr(out, slot, field.offset, field.kind, &new);
                Repr::Mem(slot)
            }
            (Repr::Parts(mut parts), AggClass::Regs(container)) => {
                let Repr::Parts(new_parts) = new else {
                    mote_base::ice!("a memory aggregate inside an aggregate held in registers");
                };
                for ((rel, _), part) in self.field_parts(field.kind).into_iter().zip(new_parts) {
                    let at = self.part_at(container, field.offset + rel);
                    parts[at] = self.coerce(out, part, container[at].1);
                }
                Repr::Parts(parts)
            }
            _ => mote_base::ice!("an insert into an aggregate with no scalars"),
        }
    }

    fn tag_scalar(&mut self, out: &mut Emit, layout: &AggLayout, repr: &Repr) -> Option<ValueId> {
        let (offset, ty) = match &layout.tag {
            Tag::None => return None,
            Tag::Tagged { ty, .. } => (0, *ty),
            Tag::Niche { offset, ty, .. } => (*offset, *ty),
        };
        Some(match (repr, &layout.class) {
            (Repr::Mem(base), _) => {
                let address = self.addr(out, *base, offset);
                let align = self.size_of(ty);
                out.one(
                    self.f,
                    Op::Load {
                        ptr: address,
                        align,
                    },
                    ty,
                )
            }
            (Repr::Parts(parts), AggClass::Regs(container)) => {
                let at = self.part_at(container, offset);
                self.coerce(out, parts[at], ty)
            }
            _ => mote_base::ice!("a tag in an aggregate with no scalars"),
        })
    }

    /// The index of the variant, from the scalar that tells it.
    fn decode_tag(&mut self, out: &mut Emit, tag: &Tag, scalar: Option<ValueId>) -> ValueId {
        let index = |out: &mut Emit, f: &mut Function, i: usize| {
            out.one(f, Op::Iconst(i as u128), Type::I32)
        };
        match (tag, scalar) {
            (Tag::None, _) | (_, None) => index(out, self.f, 0),
            (Tag::Tagged { ty, marks }, Some(scalar)) => {
                let mut result = index(out, self.f, marks.len() - 1);
                for i in (0..marks.len() - 1).rev() {
                    let mark = self.mark(out, *ty, marks[i]);
                    let same = out.one(self.f, Op::ICmp(IntPred::Eq, scalar, mark), Type::I1);
                    let this = index(out, self.f, i);
                    result = out.one(self.f, Op::Select(same, this, result), Type::I32);
                }
                result
            }
            (
                Tag::Niche {
                    ty,
                    untagged,
                    marks,
                    ..
                },
                Some(scalar),
            ) => {
                let mut result = index(out, self.f, *untagged as usize);
                for (i, mark) in marks.iter().enumerate() {
                    let Some(pattern) = mark else { continue };
                    if i == *untagged as usize {
                        continue;
                    }
                    let mark = self.mark(out, *ty, *pattern);
                    let same = out.one(self.f, Op::ICmp(IntPred::Eq, scalar, mark), Type::I1);
                    let this = index(out, self.f, i);
                    result = out.one(self.f, Op::Select(same, this, result), Type::I32);
                }
                result
            }
        }
    }

    // Memory --------------------------------------------------------------

    fn load_repr(&mut self, out: &mut Emit, base: ValueId, offset: u64, kind: FieldKind) -> Repr {
        match kind {
            FieldKind::Zst => Repr::Parts(Vec::new()),
            FieldKind::Scalar(ty) => {
                let ptr = self.addr(out, base, offset);
                let align = self.size_of(ty);
                Repr::Parts(vec![out.one(self.f, Op::Load { ptr, align }, ty)])
            }
            FieldKind::Agg(id) => {
                let layout = self.f.agg(id).clone();
                match &layout.class {
                    AggClass::Memory => {
                        let slot = self.new_slot(layout.size, layout.align);
                        let src = self.addr(out, base, offset);
                        out.op(
                            self.f,
                            Op::Memcpy {
                                dst: slot,
                                src,
                                size: layout.size,
                            },
                            &[],
                        );
                        Repr::Mem(slot)
                    }
                    AggClass::Regs(parts) => {
                        let mut loaded = Vec::new();
                        for &(rel, ty) in parts {
                            let ptr = self.addr(out, base, offset + rel);
                            let align = self.size_of(ty);
                            loaded.push(out.one(self.f, Op::Load { ptr, align }, ty));
                        }
                        Repr::Parts(loaded)
                    }
                    AggClass::Zst => Repr::Parts(Vec::new()),
                }
            }
        }
    }

    fn store_repr(
        &mut self,
        out: &mut Emit,
        base: ValueId,
        offset: u64,
        kind: FieldKind,
        repr: &Repr,
    ) {
        match (kind, repr) {
            (FieldKind::Zst, _) => {}
            (FieldKind::Scalar(ty), Repr::Parts(parts)) => {
                let ptr = self.addr(out, base, offset);
                let align = self.size_of(ty);
                out.op(
                    self.f,
                    Op::Store {
                        value: parts[0],
                        ptr,
                        align,
                    },
                    &[],
                );
            }
            (FieldKind::Agg(id), Repr::Mem(src)) => {
                let size = self.f.agg(id).size;
                let dst = self.addr(out, base, offset);
                out.op(
                    self.f,
                    Op::Memcpy {
                        dst,
                        src: *src,
                        size,
                    },
                    &[],
                );
            }
            (FieldKind::Agg(id), Repr::Parts(parts)) => {
                let AggClass::Regs(layout_parts) = self.f.agg(id).class.clone() else {
                    return;
                };
                for (&(rel, ty), &value) in layout_parts.iter().zip(parts) {
                    let ptr = self.addr(out, base, offset + rel);
                    let align = self.size_of(ty);
                    out.op(self.f, Op::Store { value, ptr, align }, &[]);
                }
            }
            (FieldKind::Scalar(_), Repr::Mem(_)) => {
                mote_base::ice!("a scalar field is stored from a slot");
            }
        }
    }
}
