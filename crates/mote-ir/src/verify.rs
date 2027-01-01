//! The verifier: what a function must satisfy at its level.

use std::fmt;

use mote_base::FxHashSet;

use crate::analysis::{Dominators, irreducible_edge};
use crate::ir::{
    Address, AggClass, AggId, BinOp, BlockId, CastOp, FieldKind, Function, InstId, Level, Op, Tag,
    Type, UnOp, ValueId,
};
use crate::ownership::Cells;

/// The group of checks that a failure belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// Blocks, terminators, edges and parameters.
    Structure,
    /// One definition per value and dominance of uses.
    Ssa,
    /// Operand and result types.
    Types,
    /// Every cycle is entered through one block.
    Reducibility,
    /// What the level of the function allows.
    Level,
    /// Calls against the signature of the callee.
    Calls,
    /// Fault blocks.
    Faults,
    /// The tables of layouts, slots, globals and locations.
    Tables,
    /// Every owned value is moved or dropped.
    Ownership,
}

impl Rule {
    pub fn name(self) -> &'static str {
        match self {
            Rule::Structure => "structure",
            Rule::Ssa => "ssa",
            Rule::Types => "types",
            Rule::Reducibility => "reducibility",
            Rule::Level => "level",
            Rule::Calls => "calls",
            Rule::Faults => "faults",
            Rule::Tables => "tables",
            Rule::Ownership => "ownership",
        }
    }
}

/// One thing wrong with a function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyError {
    pub rule: Rule,
    pub function: String,
    pub block: Option<BlockId>,
    pub message: String,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({})", self.message, self.rule.name())?;
        if let Some(block) = self.block {
            write!(f, " in b{}", block.0)?;
        }
        Ok(())
    }
}

const MAX_ERRORS: usize = 16;

/// Everything the verifier finds wrong, at most a handful of errors.
pub fn verify(f: &Function) -> Vec<VerifyError> {
    let _timer = mote_base::trace::span("pass", "verify IR");
    let mut v = Verifier {
        f,
        errors: Vec::new(),
    };
    v.tables();
    v.signature();
    if !v.errors.is_empty() {
        return v.errors;
    }
    v.structure();
    if !v.errors.is_empty() {
        return v.errors;
    }
    v.ssa_and_types();
    v.levels();
    v.balance();
    v.reducibility();
    v.errors
}

struct Verifier<'a> {
    f: &'a Function,
    errors: Vec<VerifyError>,
}

impl Verifier<'_> {
    fn fail(&mut self, rule: Rule, block: Option<BlockId>, message: impl Into<String>) {
        if self.errors.len() < MAX_ERRORS {
            self.errors.push(VerifyError {
                rule,
                function: self.f.name.clone(),
                block,
                message: message.into(),
            });
        }
    }

    fn value_ok(&self, value: ValueId) -> bool {
        value.index() < self.f.values.len()
    }

    fn type_ok(&self, ty: Type) -> bool {
        match ty {
            Type::Agg(id) => id.index() < self.f.aggs.len(),
            _ => true,
        }
    }

    // Tables --------------------------------------------------------------

    fn tables(&mut self) {
        let f = self.f;
        for (at, layout) in f.aggs.iter().enumerate() {
            let here = format!("layout a{at}");
            if !layout.align.is_power_of_two() {
                self.fail(
                    Rule::Tables,
                    None,
                    format!("{here}: alignment is not a power of two"),
                );
            }
            if layout.variants.is_empty() {
                self.fail(Rule::Tables, None, format!("{here}: no variants"));
            }
            match &layout.class {
                AggClass::Zst if layout.size != 0 => {
                    self.fail(
                        Rule::Tables,
                        None,
                        format!("{here}: zero-sized class with bytes"),
                    );
                }
                AggClass::Regs(parts) => {
                    if parts.is_empty() || parts.len() > 2 {
                        self.fail(
                            Rule::Tables,
                            None,
                            format!("{here}: one or two scalars expected"),
                        );
                    }
                    for &(offset, ty) in parts {
                        let size = ty.size(f.pointer_bits).unwrap_or(u64::MAX);
                        if matches!(ty, Type::Agg(_) | Type::I1) || offset + size > layout.size {
                            self.fail(Rule::Tables, None, format!("{here}: bad scalar part"));
                        }
                    }
                }
                _ => {}
            }
            for (v, variant) in layout.variants.iter().enumerate() {
                for (i, field) in variant.fields.iter().enumerate() {
                    let size = match field.kind {
                        FieldKind::Zst => 0,
                        FieldKind::Scalar(ty) => match ty.size(f.pointer_bits) {
                            Some(size) if ty != Type::I1 => size,
                            _ => {
                                self.fail(
                                    Rule::Tables,
                                    None,
                                    format!("{here}: field {v}.{i} has a type that is not stored"),
                                );
                                0
                            }
                        },
                        FieldKind::Agg(inner) => {
                            if inner.index() >= at {
                                self.fail(
                                    Rule::Tables,
                                    None,
                                    format!(
                                        "{here}: field {v}.{i} names a layout not defined before"
                                    ),
                                );
                                0
                            } else {
                                f.aggs[inner.index()].size
                            }
                        }
                    };
                    if field.offset.saturating_add(size) > layout.size {
                        self.fail(
                            Rule::Tables,
                            None,
                            format!("{here}: field {v}.{i} is outside"),
                        );
                    }
                }
            }
            let count = layout.variants.len();
            match &layout.tag {
                Tag::None if count > 1 => {
                    self.fail(
                        Rule::Tables,
                        None,
                        format!("{here}: variants without a tag"),
                    );
                }
                Tag::Tagged { ty, marks } => {
                    if marks.len() != count || !ty.is_int() {
                        self.fail(Rule::Tables, None, format!("{here}: bad tag"));
                    }
                }
                Tag::Niche {
                    ty,
                    untagged,
                    marks,
                    ..
                } => {
                    if marks.len() != count || !ty.is_int() || *untagged as usize >= count {
                        self.fail(Rule::Tables, None, format!("{here}: bad niche tag"));
                    }
                }
                Tag::None => {}
            }
        }
        for (at, slot) in f.slots.iter().enumerate() {
            if !slot.align.is_power_of_two() {
                self.fail(
                    Rule::Tables,
                    None,
                    format!("slot s{at}: alignment is not a power of two"),
                );
            }
        }
        let symbols: FxHashSet<&str> = f.globals.iter().map(|g| g.symbol.as_str()).collect();
        for global in &f.globals {
            if !global.align.is_power_of_two() {
                self.fail(
                    Rule::Tables,
                    None,
                    format!("global {}: alignment is not a power of two", global.symbol),
                );
            }
            let width = u64::from(f.pointer_bits / 8);
            for reloc in &global.relocs {
                let end = reloc.offset.saturating_add(width);
                let unknown = matches!(
                    &reloc.target,
                    Address::Global(symbol) if !symbols.contains(symbol.as_str())
                );
                if reloc.offset % width != 0 || end > global.bytes.len() as u64 || unknown {
                    self.fail(
                        Rule::Tables,
                        None,
                        format!("global {}: an address is misplaced", global.symbol),
                    );
                }
            }
        }
    }

    fn signature(&mut self) {
        let f = self.f;
        for &ty in f.sig.params.iter().chain(&f.sig.rets) {
            if !self.type_ok(ty) {
                self.fail(
                    Rule::Tables,
                    None,
                    "the signature names a layout that does not exist",
                );
            }
            if ty == Type::I1 {
                self.fail(Rule::Types, None, "the signature has an i1");
            }
        }
        if f.sig.rets.len() > 2 {
            self.fail(Rule::Types, None, "more than two results");
        }
        if f.level < Level::L2 && f.sig.rets.len() > 1 {
            self.fail(
                Rule::Level,
                None,
                "more than one result before aggregates are lowered",
            );
        }
        if f.sig.noreturn && !f.sig.rets.is_empty() {
            self.fail(
                Rule::Types,
                None,
                "a function that never returns has a result",
            );
        }
        if let Some(problem) = memory_ret_problem(&f.sig) {
            self.fail(Rule::Types, None, problem);
        }
    }

    // Structure -----------------------------------------------------------

    fn structure(&mut self) {
        let f = self.f;
        if f.blocks.is_empty() {
            self.fail(Rule::Structure, None, "the function has no blocks");
            return;
        }
        let entry = &f.blocks[0];
        let entry_types: Vec<Type> = entry
            .params
            .iter()
            .map(|&p| f.values.get(p.index()).copied().unwrap_or(Type::I1))
            .collect();
        if entry_types != f.sig.params {
            self.fail(
                Rule::Structure,
                Some(BlockId(0)),
                "the entry block parameters differ from the signature",
            );
        }
        let mut defined = vec![false; f.values.len()];
        let mut used_insts = vec![false; f.insts.len()];
        for (at, block) in f.blocks.iter().enumerate() {
            let here = BlockId(at as u32);
            for &param in &block.params {
                if !self.value_ok(param) {
                    self.fail(Rule::Structure, Some(here), "a parameter is not a value");
                } else if std::mem::replace(&mut defined[param.index()], true) {
                    self.fail(
                        Rule::Ssa,
                        Some(here),
                        format!("%{} is defined twice", param.0),
                    );
                }
            }
            let Some(term) = block.term else {
                self.fail(Rule::Structure, Some(here), "the block has no terminator");
                continue;
            };
            for id in block.insts.iter().copied().chain([term]) {
                let Some(inst) = f.insts.get(id.index()) else {
                    self.fail(
                        Rule::Structure,
                        Some(here),
                        "the block names an instruction that does not exist",
                    );
                    continue;
                };
                if std::mem::replace(&mut used_insts[id.index()], true) {
                    self.fail(
                        Rule::Structure,
                        Some(here),
                        "an instruction is in two places",
                    );
                }
                if (id == term) != inst.op.is_terminator() {
                    self.fail(
                        Rule::Structure,
                        Some(here),
                        "a terminator that is not last, or a block that does not end in one",
                    );
                }
                for &result in &inst.results {
                    if !self.value_ok(result) {
                        self.fail(Rule::Structure, Some(here), "a result is not a value");
                    } else if std::mem::replace(&mut defined[result.index()], true) {
                        self.fail(
                            Rule::Ssa,
                            Some(here),
                            format!("%{} is defined twice", result.0),
                        );
                    }
                }
                let mut bad_use = false;
                inst.op.for_each_use(|v| bad_use |= !self.value_ok(v));
                if bad_use {
                    self.fail(Rule::Structure, Some(here), "an operand is not a value");
                }
                if let Some(loc) = inst.loc
                    && loc.index() >= f.locs.len()
                {
                    self.fail(Rule::Tables, Some(here), "a location that does not exist");
                }
            }
        }
        if !self.errors.is_empty() {
            return;
        }
        for (at, block) in f.blocks.iter().enumerate() {
            let here = BlockId(at as u32);
            let Some(term) = block.term else { continue };
            for edge in f.inst(term).op.edges() {
                let Some(target) = f.blocks.get(edge.block.index()) else {
                    self.fail(
                        Rule::Structure,
                        Some(here),
                        "a branch to a block that does not exist",
                    );
                    continue;
                };
                if edge.block == BlockId(0) {
                    self.fail(Rule::Structure, Some(here), "a branch to the entry block");
                }
                if edge.args.len() != target.params.len() {
                    self.fail(
                        Rule::Structure,
                        Some(here),
                        format!(
                            "a branch to b{} passes {} operands for {} parameters",
                            edge.block.0,
                            edge.args.len(),
                            target.params.len()
                        ),
                    );
                    continue;
                }
                for (&arg, &param) in edge.args.iter().zip(&target.params) {
                    if f.ty(arg) != f.ty(param) {
                        self.fail(
                            Rule::Types,
                            Some(here),
                            format!(
                                "a branch to b{} passes the wrong type for %{}",
                                edge.block.0, param.0
                            ),
                        );
                    }
                }
            }
        }
        if !self.errors.is_empty() {
            return;
        }
        let dom = Dominators::compute(f);
        for at in 0..f.blocks.len() {
            if !dom.reachable(BlockId(at as u32)) {
                self.fail(
                    Rule::Structure,
                    Some(BlockId(at as u32)),
                    "the block cannot be reached",
                );
            }
        }
    }

    // SSA and types -------------------------------------------------------

    fn ssa_and_types(&mut self) {
        let f = self.f;
        if !self.errors.is_empty() {
            return;
        }
        let dom = Dominators::compute(f);
        // Where each value is defined: its block and position; parameters
        // come before every instruction.
        let mut site: Vec<(BlockId, usize)> = vec![(BlockId(0), 0); f.values.len()];
        for (at, block) in f.blocks.iter().enumerate() {
            let here = BlockId(at as u32);
            for &p in &block.params {
                site[p.index()] = (here, 0);
            }
            for (position, id) in f.block_insts(here).enumerate() {
                for &r in &f.inst(id).results {
                    site[r.index()] = (here, position + 1);
                }
            }
        }
        for (at, _) in f.blocks.iter().enumerate() {
            let here = BlockId(at as u32);
            for (position, id) in f.block_insts(here).enumerate() {
                let inst = f.inst(id);
                let mut uses = Vec::new();
                inst.op.for_each_use(|v| uses.push(v));
                for used in uses {
                    let (def_block, def_position) = site[used.index()];
                    let ok = if def_block == here {
                        def_position <= position
                    } else {
                        dom.dominates(def_block, here)
                    };
                    if !ok {
                        self.fail(
                            Rule::Ssa,
                            Some(here),
                            format!("%{} is used where its definition does not dominate", used.0),
                        );
                    }
                }
                self.check_inst(here, id);
            }
        }
    }

    fn err_types(&mut self, block: BlockId, id: InstId, message: impl fmt::Display) {
        self.fail(
            Rule::Types,
            Some(block),
            format!("inst {}: {message}", id.0),
        );
    }

    fn check_inst(&mut self, block: BlockId, id: InstId) {
        let f = self.f;
        let inst = f.inst(id);
        let res: Vec<Type> = inst.results.iter().map(|&r| f.ty(r)).collect();
        let ty = |v: ValueId| f.ty(v);
        let ptr = f.pointer_int();
        // The results the op must have, or None when the op has its own check.
        let expect = |this: &mut Self, want: &[Type]| {
            if res != want {
                this.err_types(block, id, format!("results are {res:?}, expected {want:?}"));
            }
        };
        match &inst.op {
            Op::Iconst(value) => match res.as_slice() {
                [t] if t.is_int() && *t != Type::I128 => {
                    let bits = t.bits().unwrap_or(0);
                    if *value >> bits != 0 {
                        self.err_types(block, id, "constant does not fit its type");
                    }
                }
                [Type::I128] => {}
                _ => self.err_types(block, id, "an integer constant needs an integer result"),
            },
            Op::Fconst(bits) => match res.as_slice() {
                [Type::F32] if *bits >> 32 != 0 => {
                    self.err_types(block, id, "constant does not fit f32");
                }
                [Type::F32 | Type::F64] => {}
                _ => self.err_types(block, id, "a float constant needs a float result"),
            },
            Op::Null => expect(self, &[Type::Ptr]),
            Op::FuncAddr(target) => {
                let mut types = target.sig.params.iter().chain(&target.sig.rets);
                if !types.all(|&t| self.type_ok(t)) {
                    self.fail(
                        Rule::Tables,
                        Some(block),
                        "the function names a layout that does not exist",
                    );
                }
                expect(self, &[Type::Ptr]);
            }
            Op::GlobalAddr(global) => {
                if global.index() >= f.globals.len() {
                    self.fail(Rule::Tables, Some(block), "a global that does not exist");
                }
                expect(self, &[Type::Ptr]);
            }
            Op::Slot(slot) => {
                if slot.index() >= f.slots.len() {
                    self.fail(Rule::Tables, Some(block), "a slot that does not exist");
                }
                expect(self, &[Type::Ptr]);
            }
            Op::Unary(op, a) => {
                let ok = match op {
                    UnOp::Neg | UnOp::Not => ty(*a).is_int(),
                    UnOp::Fneg => ty(*a).is_float(),
                };
                if !ok {
                    self.err_types(block, id, "operand type does not fit the operation");
                }
                expect(self, &[ty(*a)]);
            }
            Op::Binary(op, a, b) => {
                if ty(*a) != ty(*b) {
                    self.err_types(block, id, "operand types differ");
                }
                let ok = if op.is_float() {
                    ty(*a).is_float()
                } else {
                    ty(*a).is_int()
                        && (ty(*a) != Type::I1 || matches!(op, BinOp::And | BinOp::Or | BinOp::Xor))
                };
                if !ok {
                    self.err_types(block, id, "operand type does not fit the operation");
                }
                expect(self, &[ty(*a)]);
            }
            Op::Overflow(_, a, b) => {
                if ty(*a) != ty(*b) || !ty(*a).is_int() || ty(*a) == Type::I1 {
                    self.err_types(block, id, "operands are not integers of one type");
                }
                expect(self, &[ty(*a), Type::I1]);
            }
            Op::ICmp(_, a, b) => {
                if ty(*a) != ty(*b) || !(ty(*a).is_int() || ty(*a) == Type::Ptr) {
                    self.err_types(
                        block,
                        id,
                        "operands are not integers or pointers of one type",
                    );
                }
                expect(self, &[Type::I1]);
            }
            Op::FCmp(_, a, b) => {
                if ty(*a) != ty(*b) || !ty(*a).is_float() {
                    self.err_types(block, id, "operands are not floats of one type");
                }
                expect(self, &[Type::I1]);
            }
            Op::Select(c, a, b) => {
                if ty(*c) != Type::I1 {
                    self.err_types(block, id, "the condition is not an i1");
                }
                if ty(*a) != ty(*b) {
                    self.err_types(block, id, "the alternatives differ in type");
                }
                expect(self, &[ty(*a)]);
            }
            Op::Cast(op, a) => self.check_cast(block, id, *op, ty(*a), &res),
            Op::Load { ptr: p, align } => {
                if ty(*p) != Type::Ptr {
                    self.err_types(block, id, "the address is not a ptr");
                }
                match res.as_slice() {
                    [t] if !t.is_agg() && *t != Type::I1 => {}
                    _ => self.err_types(block, id, "a load gives one stored scalar"),
                }
                if !align.is_power_of_two() {
                    self.err_types(block, id, "alignment is not a power of two");
                }
            }
            Op::Store {
                value,
                ptr: p,
                align,
            } => {
                if ty(*p) != Type::Ptr {
                    self.err_types(block, id, "the address is not a ptr");
                }
                if ty(*value).is_agg() || ty(*value) == Type::I1 {
                    self.err_types(block, id, "the stored value is not a stored scalar");
                }
                if !align.is_power_of_two() {
                    self.err_types(block, id, "alignment is not a power of two");
                }
                expect(self, &[]);
            }
            Op::LoadAgg { ptr: p } => {
                if ty(*p) != Type::Ptr {
                    self.err_types(block, id, "the address is not a ptr");
                }
                if !matches!(res.as_slice(), [Type::Agg(_)]) {
                    self.err_types(block, id, "an aggregate load gives an aggregate");
                }
            }
            Op::StoreAgg { value, ptr: p } => {
                if ty(*p) != Type::Ptr || !ty(*value).is_agg() {
                    self.err_types(block, id, "an aggregate store needs an aggregate and a ptr");
                }
                expect(self, &[]);
            }
            Op::PtrAdd { ptr: p, offset, .. } => {
                if ty(*p) != Type::Ptr || ty(*offset) != ptr {
                    self.err_types(
                        block,
                        id,
                        "a ptr and an offset of the pointer width expected",
                    );
                }
                expect(self, &[Type::Ptr]);
            }
            Op::FieldAddr {
                agg,
                ptr: p,
                variant,
                field,
            } => {
                if ty(*p) != Type::Ptr {
                    self.err_types(block, id, "the address is not a ptr");
                }
                if self.field_kind(*agg, *variant, *field).is_none() {
                    self.fail(Rule::Tables, Some(block), "a field that does not exist");
                }
                expect(self, &[Type::Ptr]);
            }
            Op::Memcpy { dst, src, .. } => {
                if ty(*dst) != Type::Ptr || ty(*src) != Type::Ptr {
                    self.err_types(block, id, "ptr operands expected");
                }
                expect(self, &[]);
            }
            Op::Make { agg, fields } => self.check_make(block, id, *agg, 0, fields, &res),
            Op::VariantMake {
                agg,
                variant,
                fields,
            } => self.check_make(block, id, *agg, *variant, fields, &res),
            Op::Extract { agg, index } => self.check_extract(block, id, *agg, 0, *index, &res),
            Op::VariantField {
                agg,
                variant,
                index,
            } => self.check_extract(block, id, *agg, *variant, *index, &res),
            Op::Insert { agg, index, value } => {
                let Type::Agg(layout) = ty(*agg) else {
                    self.err_types(block, id, "insert needs an aggregate");
                    return;
                };
                match self.field_kind(layout, 0, *index) {
                    Some(kind) if field_type(kind) == Some(ty(*value)) => {}
                    _ => self.err_types(block, id, "the inserted value does not fit the field"),
                }
                expect(self, &[ty(*agg)]);
            }
            Op::TagOf(a) => {
                if !ty(*a).is_agg() {
                    self.err_types(block, id, "tag_of needs an aggregate");
                }
                expect(self, &[Type::I32]);
            }
            Op::Call { callee, args } => self.check_call(block, id, callee, args, &res),
            Op::Br(_) | Op::Unreachable => {}
            Op::Own { .. } => expect(self, &[]),
            Op::Retain { ptr: p, glue } | Op::DropValue { ptr: p, glue, .. } => {
                if ty(*p) != Type::Ptr || glue.sig.params != [Type::Ptr] {
                    self.err_types(block, id, "a call of glue needs a ptr and glue of a ptr");
                }
                expect(self, &[]);
            }
            Op::CondBr { cond, .. } => {
                if ty(*cond) != Type::I1 {
                    self.err_types(block, id, "the condition is not an i1");
                }
            }
            Op::Switch { value, cases, .. } => {
                let t = ty(*value);
                match t.bits() {
                    Some(bits) if t != Type::I1 => {
                        let mut seen = Vec::new();
                        for (case, _) in cases {
                            if bits < 128 && case >> bits != 0 {
                                self.err_types(block, id, "a case does not fit the switch type");
                            }
                            if seen.contains(case) {
                                self.err_types(block, id, "two cases have the same value");
                            }
                            seen.push(*case);
                        }
                    }
                    _ => self.err_types(block, id, "the switch value is not an integer"),
                }
            }
            Op::Ret(values) => {
                let got: Vec<Type> = values.iter().map(|&v| ty(v)).collect();
                if got != f.sig.rets {
                    self.err_types(block, id, "the returned values differ from the signature");
                }
                if f.sig.noreturn {
                    self.err_types(block, id, "a function that never returns returns");
                }
            }
            Op::Fault { operands, .. } => {
                if operands
                    .iter()
                    .any(|&v| !ty(v).is_int() || ty(v) == Type::I1)
                {
                    self.err_types(block, id, "fault operands are integers");
                }
                if !f.blocks[block.index()].cold {
                    self.fail(Rule::Faults, Some(block), "a block that faults is not cold");
                }
            }
        }
    }

    fn field_kind(&self, agg: AggId, variant: u32, field: u32) -> Option<FieldKind> {
        let layout = self.f.aggs.get(agg.index())?;
        Some(
            layout
                .variants
                .get(variant as usize)?
                .fields
                .get(field as usize)?
                .kind,
        )
    }

    fn check_make(
        &mut self,
        block: BlockId,
        id: InstId,
        agg: AggId,
        variant: u32,
        fields: &[ValueId],
        res: &[Type],
    ) {
        let f = self.f;
        let Some(layout) = f.aggs.get(agg.index()) else {
            self.fail(Rule::Tables, Some(block), "a layout that does not exist");
            return;
        };
        let Some(v) = layout.variants.get(variant as usize) else {
            self.fail(Rule::Tables, Some(block), "a variant that does not exist");
            return;
        };
        let want: Vec<Type> = v.fields.iter().filter_map(|x| field_type(x.kind)).collect();
        let got: Vec<Type> = fields.iter().map(|&x| f.ty(x)).collect();
        if want != got {
            self.err_types(block, id, "the fields differ from the layout");
        }
        if res != [Type::Agg(agg)] {
            self.err_types(block, id, "the result is not an aggregate of the layout");
        }
    }

    fn check_extract(
        &mut self,
        block: BlockId,
        id: InstId,
        agg: ValueId,
        variant: u32,
        index: u32,
        res: &[Type],
    ) {
        let Type::Agg(layout) = self.f.ty(agg) else {
            self.err_types(block, id, "an aggregate expected");
            return;
        };
        match self.field_kind(layout, variant, index).and_then(field_type) {
            Some(t) if res == [t] => {}
            _ => self.err_types(block, id, "the result differs from the field"),
        }
    }

    fn check_cast(&mut self, block: BlockId, id: InstId, op: CastOp, from: Type, res: &[Type]) {
        let [to] = res else {
            self.err_types(block, id, "a conversion has one result");
            return;
        };
        let to = *to;
        let int = |t: Type| t.is_int();
        let ok = match op {
            CastOp::Zext => int(from) && int(to) && from.bits() < to.bits(),
            CastOp::Sext => int(from) && int(to) && from != Type::I1 && from.bits() < to.bits(),
            CastOp::Trunc => int(from) && int(to) && from.bits() > to.bits(),
            CastOp::Bitcast => {
                from != Type::I1
                    && to != Type::I1
                    && !from.is_agg()
                    && !to.is_agg()
                    && from.size(self.f.pointer_bits) == to.size(self.f.pointer_bits)
            }
            CastOp::Sitofp | CastOp::Uitofp => int(from) && from != Type::I1 && to.is_float(),
            CastOp::FptosiSat | CastOp::FptouiSat => from.is_float() && int(to) && to != Type::I1,
            CastOp::Fpext => from == Type::F32 && to == Type::F64,
            CastOp::Fptrunc => from == Type::F64 && to == Type::F32,
        };
        if !ok {
            self.err_types(block, id, format!("{op:?} from {from:?} to {to:?}"));
        }
    }

    fn check_call(
        &mut self,
        block: BlockId,
        id: InstId,
        callee: &crate::ir::Callee,
        args: &[ValueId],
        res: &[Type],
    ) {
        let f = self.f;
        let sig = callee.signature();
        if let Some(problem) = memory_ret_problem(&sig) {
            self.err_types(block, id, problem);
        }
        if let crate::ir::Callee::Direct(direct) = callee
            && direct.suspends
            && !f.suspends
        {
            self.fail(
                Rule::Calls,
                Some(block),
                format!(
                    "inst {}: a call that suspends in a function that does not",
                    id.0
                ),
            );
        }
        let mut got: Vec<Type> = args.iter().map(|&a| f.ty(a)).collect();
        if matches!(callee, crate::ir::Callee::Indirect(_)) {
            if got.first() != Some(&Type::Ptr) {
                self.err_types(
                    block,
                    id,
                    "an indirect call needs the address of a function",
                );
                return;
            }
            got.remove(0);
        }
        if got != sig.params {
            self.fail(
                Rule::Calls,
                Some(block),
                format!(
                    "inst {}: arguments {got:?} for parameters {:?}",
                    id.0, sig.params
                ),
            );
        }
        if res != sig.rets {
            self.fail(
                Rule::Calls,
                Some(block),
                format!("inst {}: results {res:?} for {:?}", id.0, sig.rets),
            );
        }
        for &t in sig.params.iter().chain(&sig.rets) {
            if t == Type::I1 {
                self.err_types(block, id, "an i1 reaches a call");
            }
            if !self.type_ok(t) {
                self.fail(
                    Rule::Tables,
                    Some(block),
                    "the callee names a layout that does not exist",
                );
            }
        }
    }

    // Levels --------------------------------------------------------------

    /// Ownership cells are resolved after level L0.
    fn no_cells(&mut self) {
        let f = self.f;
        for (at, block) in f.blocks.iter().enumerate() {
            for &id in &block.insts {
                let named = match &f.inst(id).op {
                    Op::Own { .. } => true,
                    Op::DropValue { cells, .. } => !cells.is_empty(),
                    _ => false,
                };
                if named {
                    let here = Some(BlockId(at as u32));
                    self.fail(Rule::Level, here, "an ownership cell after level L0");
                    return;
                }
            }
        }
    }

    /// Each cell is moved or dropped before it is given a value again and
    /// before the function returns.
    fn balance(&mut self) {
        let f = self.f;
        if f.level != Level::L0 || !self.errors.is_empty() {
            return;
        }
        let cells = Cells::of(f);
        for (at, entry) in cells.entries.iter().enumerate() {
            let here = BlockId(at as u32);
            let Some(mut state) = entry.clone() else {
                continue;
            };
            for id in f.block_insts(here) {
                let held = match &f.inst(id).op {
                    Op::Own { cell, owned: true } => state.may_hold(*cell).then_some(*cell),
                    Op::Ret(_) => state.first_held(),
                    _ => None,
                };
                if let Some(cell) = held {
                    let message = format!("the value of cell {cell} is lost");
                    self.fail(Rule::Ownership, Some(here), message);
                }
                state.step(&f.inst(id).op);
            }
        }
    }

    fn levels(&mut self) {
        let f = self.f;
        if !self.errors.is_empty() {
            return;
        }
        if f.abi_lowered && f.level != Level::L2 {
            self.fail(Rule::Level, None, "the ABI is lowered before level L2");
        }
        if f.abi_lowered && self.has_memory_ret() {
            self.fail(
                Rule::Level,
                None,
                "a result by address after the ABI is lowered",
            );
        }
        if f.level != Level::L0 {
            self.no_cells();
        }
        if f.level != Level::L2 {
            return;
        }
        if f.suspends {
            self.fail(Rule::Level, None, "a function that suspends at level L2");
        }
        if f.values.iter().any(|t| matches!(t, Type::Vec(..))) {
            self.fail(Rule::Level, None, "a vector value at level L2");
        }
        for &ty in f.values.iter().chain(&f.sig.params).chain(&f.sig.rets) {
            if ty.is_agg() {
                self.fail(Rule::Level, None, "an aggregate value at level L2");
                return;
            }
        }
        for (at, block) in f.blocks.iter().enumerate() {
            let here = BlockId(at as u32);
            for id in block.insts.iter().copied().chain(block.term) {
                let name = match &f.inst(id).op {
                    Op::Make { .. } => "make",
                    Op::Extract { .. } => "extract",
                    Op::Insert { .. } => "insert",
                    Op::VariantMake { .. } => "variant_make",
                    Op::TagOf(_) => "tag_of",
                    Op::VariantField { .. } => "variant_field",
                    Op::LoadAgg { .. } => "load_agg",
                    Op::StoreAgg { .. } => "store_agg",
                    Op::FieldAddr { .. } => "field_addr",
                    Op::Retain { .. } => "retain",
                    Op::DropValue { .. } => "drop_value",
                    Op::Call {
                        callee: crate::ir::Callee::Direct(direct),
                        ..
                    } if direct.suspends => "a call that suspends",
                    Op::Call { callee, .. } => {
                        let sig = callee.signature();
                        if sig.params.iter().chain(&sig.rets).any(|t| t.is_agg()) {
                            "a call that is not in machine form"
                        } else {
                            continue;
                        }
                    }
                    _ => continue,
                };
                self.fail(Rule::Level, Some(here), format!("{name} at level L2"));
            }
        }
    }

    fn has_memory_ret(&self) -> bool {
        let f = self.f;
        f.sig.memory_ret.is_some()
            || f.insts.iter().any(|i| match &i.op {
                Op::Call { callee, .. } => callee.signature().memory_ret.is_some(),
                Op::FuncAddr(target) => target.sig.memory_ret.is_some(),
                _ => false,
            })
    }

    fn reducibility(&mut self) {
        if !self.errors.is_empty() {
            return;
        }
        let dom = Dominators::compute(self.f);
        if let Some((from, to)) = irreducible_edge(self.f, &dom) {
            self.fail(
                Rule::Reducibility,
                Some(from),
                format!(
                    "the edge to b{} enters a cycle that has another entry",
                    to.0
                ),
            );
        }
    }
}

/// What is wrong with a result by address, if anything.
fn memory_ret_problem(sig: &crate::ir::Signature) -> Option<&'static str> {
    match sig.memory_ret {
        Some(_) if sig.rets != [Type::Ptr] || sig.noreturn => {
            Some("a result by address is one ptr and the function returns")
        }
        Some((_, align)) if !align.is_power_of_two() => {
            Some("the alignment of a result by address is not a power of two")
        }
        _ => None,
    }
}

/// The type of the value of a field, `None` for a field without one.
pub fn field_type(kind: FieldKind) -> Option<Type> {
    match kind {
        FieldKind::Zst => None,
        FieldKind::Scalar(t) => Some(t),
        FieldKind::Agg(id) => Some(Type::Agg(id)),
    }
}
