//! The bodies of the functions of `std.mem` that the compiler writes.

use mote_base::{Code, Diag, Span};
use mote_types::config::build_config;
use mote_types::copy::{needs_drop, observable_drop};
use mote_types::markers::Marker;
use mote_types::sig::Convention;
use mote_types::ty::{DefId, IntTy};
use mote_types::{Ty, TyList, adt_instance, holds, item_signature};

use super::{Diverged, Lowerer, Ref, Val, instance_name};
use crate::ir::{
    BinOp, Callee, CalleeRef, CastOp, FaultKind, IntPred, Intrinsic, Op, Signature, Tag, Type,
    ValueId,
};

impl Lowerer<'_, '_> {
    /// Writes the body being lowered, if it is one of the functions of pointers
    /// and raw memory.
    pub(super) fn memory_body(&mut self, declared: &[(Convention, Ty)]) -> bool {
        const MEM: [&str; 47] = [
            "first_word",
            "type_word",
            "by_reference",
            "class_of_word",
            "closure_destroy_of",
            "closure_free_of",
            "trace_of",
            "class_trace",
            "trace_value",
            "drop_value_of",
            "object_address",
            "payload_size",
            "payload_alignment",
            "class_drop",
            "class_destroy_of",
            "destroy_of",
            "observable",
            "duplicate",
            "check_aligned",
            "misalignment",
            "forget_bytes",
            "place",
            "volatile_load8",
            "volatile_load16",
            "volatile_load32",
            "volatile_load64",
            "volatile_store8",
            "volatile_store16",
            "volatile_store32",
            "volatile_store64",
            "valid_bytes",
            "transmute",
            "uninit",
            "size",
            "alignment",
            "load",
            "load_unaligned",
            "store",
            "store_unaligned",
            "offset",
            "distance_bytes",
            "below",
            "typed",
            "slice_data",
            "text_data",
            "slice_at",
            "mut_slice_at",
        ];
        const SYS: [&str; 10] = [
            "atomic_add32",
            "page_map",
            "page_unmap",
            "page_decommit",
            "page_commit",
            "page_size",
            "milliseconds",
            "entropy",
            "seed_variable",
            "is_null",
        ];
        const ALLOC: [&str; 3] = ["state", "interpreted", "checked"];
        const OBJECT: [&str; 1] = ["run_glue"];
        const LIST: [&str; 2] = ["list_destroy_of", "empty_object"];
        const ARENA: [&str; 1] = ["arena_ref"];
        const LEAKS: [&str; 4] = ["tracking", "denied", "as_json", "reporter"];
        let written = Some(self.body_instance.0);
        let modules = [
            ("arena", &ARENA[..]),
            ("rt.leaks", &LEAKS[..]),
            ("mem", &MEM[..]),
            ("rt.sys", &SYS[..]),
            ("rt.alloc", &ALLOC[..]),
            ("rt.object", &OBJECT[..]),
            ("list", &LIST[..]),
        ];
        let Some(name) = modules.iter().find_map(|&(module, names)| {
            let mut names = names.iter();
            names.find(|name| self.map.std_item(module, name) == written)
        }) else {
            return false;
        };
        let types = self.body_instance.1;
        let type_argument = |at: usize| types.as_slice()[at];
        let value = match *name {
            "size" | "alignment" => {
                let layout = self.types.layout(type_argument(0));
                let bytes = if *name == "size" {
                    layout.size
                } else {
                    layout.align
                };
                let ty = self.address_type();
                Some(self.b.iconst(ty, u128::from(bytes)))
            }
            "load" | "load_unaligned" => {
                let at = self.argument(0);
                let aligned = *name == "load";
                self.load_at(at, type_argument(0), aligned)
            }
            "destroy_of" => Some(self.destroy_of("mem", "box_destroy", type_argument(0))),
            "class_destroy_of" => Some(self.destroy_of("mem", "class_destroy", type_argument(0))),
            "type_word" => {
                let id = crate::mangle::type_id(&self.map, type_argument(0));
                Some(self.b.iconst(Type::I64, u128::from(id)))
            }
            "by_reference" => {
                let class = matches!(type_argument(0), Ty::Adt(def, _) if self.map.is_class(def));
                Some(self.b.iconst(Type::I8, u128::from(class)))
            }
            "class_of_word" => {
                // Only a class is read; the written body faults for the rest.
                if !matches!(type_argument(0), Ty::Adt(def, _) if self.map.is_class(def)) {
                    return false;
                }
                let value = self.argument(0);
                let slot = self.new_slot(Ty::Int(IntTy::USize));
                self.store_to(slot, Ty::Int(IntTy::USize), value);
                self.load_from(slot, type_argument(0))
            }
            "closure_destroy_of" => {
                Some(self.destroy_of("mem", "closure_destroy", type_argument(0)))
            }
            "closure_free_of" => Some(self.destroy_of("mem", "closure_free", type_argument(0))),
            // Every such value begins with the address of its object.
            "object_address" => {
                let value = self.argument(0);
                let ty = type_argument(0);
                let slot = self.new_slot(ty);
                self.store_to(slot, ty, value);
                self.load_from(slot, Ty::Int(IntTy::USize))
            }
            "first_word" => {
                let value = self.argument(0);
                let ty = type_argument(0);
                let slot = self.new_slot(ty);
                self.store_to(slot, ty, value);
                self.load_from(slot, Ty::Int(IntTy::USize))
            }
            "drop_value_of" => Some(self.destroy_of("mem", "drop_value", type_argument(0))),
            "class_drop" => {
                let object = self.argument(0);
                if self.tracks_leaks() {
                    self.call_runtime("rt.leaks", "forget", &[], vec![object]);
                }
                self.class_drop(type_argument(0), object);
                None
            }
            "trace_of" => Some(self.destroy_of("mem", "class_trace", type_argument(0))),
            "class_trace" => {
                let object = self.argument(0);
                self.class_trace(type_argument(0), object);
                None
            }
            "trace_value" => {
                let at = self.argument(0);
                let address = self.pointer_of(at);
                self.trace_at(Some(address), type_argument(0));
                None
            }
            "payload_size" | "payload_alignment" => {
                let (size, align) = self.types.payload_size(type_argument(0));
                let bytes = if *name == "payload_size" { size } else { align };
                let ty = self.address_type();
                Some(self.b.iconst(ty, u128::from(bytes)))
            }
            "list_destroy_of" => Some(self.destroy_of("list", "list_destroy", type_argument(0))),
            "empty_object" => Some(self.empty_object()),
            "observable" => {
                let shows = observable_drop(self.cx, &self.map, type_argument(0));
                Some(self.b.iconst(Type::I8, u128::from(shows)))
            }
            "run_glue" => {
                self.run_glue();
                None
            }
            "duplicate" => {
                let at = self.argument(0);
                let ty = type_argument(0);
                let value = self.load_from(at, ty);
                if needs_drop(self.cx, &self.map, ty) {
                    self.retain_at(Some(at), ty);
                }
                value
            }
            "store" | "store_unaligned" => {
                let at = self.argument(0);
                let value = self.moved(1);
                if let Some(value) = value {
                    let aligned = *name == "store";
                    self.store_at(at, type_argument(0), value, aligned);
                }
                None
            }
            "check_aligned" => {
                let at = self.argument(0);
                self.check_alignment(at, type_argument(0));
                None
            }
            // A `var` parameter is the address of the caller's value.
            "place" => Some(self.argument_address(0)),
            "volatile_load8" => Some(self.volatile_load(Intrinsic::VolatileLoad8, Type::I8)),
            "volatile_load16" => Some(self.volatile_load(Intrinsic::VolatileLoad16, Type::I16)),
            "volatile_load32" => Some(self.volatile_load(Intrinsic::VolatileLoad32, Type::I32)),
            "volatile_load64" => Some(self.volatile_load(Intrinsic::VolatileLoad64, Type::I64)),
            "volatile_store8" => self.volatile_store(Intrinsic::VolatileStore8),
            "volatile_store16" => self.volatile_store(Intrinsic::VolatileStore16),
            "volatile_store32" => self.volatile_store(Intrinsic::VolatileStore32),
            "volatile_store64" => self.volatile_store(Intrinsic::VolatileStore64),
            "offset" => {
                let (at, bytes) = (self.argument(0), self.argument(1));
                let width = self.address_type();
                let offset = self.convert_int(bytes, Type::I64, true, width);
                let op = Op::PtrAdd {
                    ptr: at,
                    offset,
                    inbounds: true,
                };
                Some(self.b.emit1(op, Type::Ptr, None))
            }
            "distance_bytes" => {
                let (from, to) = (self.argument(0), self.argument(1));
                let op = Op::Call {
                    callee: Callee::Intrinsic(Intrinsic::PtrDistance),
                    args: vec![from, to],
                };
                Some(self.b.emit1(op, Type::I64, None))
            }
            "below" => {
                let (a, b) = (self.argument(0), self.argument(1));
                let below = self.b.icmp(IntPred::Ult, a, b);
                Some(self.b.emit1(Op::Cast(CastOp::Zext, below), Type::I8, None))
            }
            "page_map" => {
                let size = self.length(0);
                self.page_call(Intrinsic::PageMap, vec![size], Some(Type::Ptr))
            }
            "page_unmap" | "page_decommit" => {
                let args = vec![self.argument(0), self.length(1)];
                let call = if *name == "page_unmap" {
                    Intrinsic::PageUnmap
                } else {
                    Intrinsic::PageDecommit
                };
                self.page_call(call, args, None)
            }
            "page_commit" => {
                let args = vec![self.argument(0), self.length(1)];
                let done = self.page_call(Intrinsic::PageCommit, args, Some(Type::I64));
                done.map(|done| {
                    let zero = self.b.iconst(Type::I64, 0);
                    let done = self.b.icmp(IntPred::Ne, done, zero);
                    self.b.emit1(Op::Cast(CastOp::Zext, done), Type::I8, None)
                })
            }
            "page_size" => Some(self.page_size()),
            "milliseconds" => self.page_call(Intrinsic::Clock, Vec::new(), Some(Type::I64)),
            "entropy" => self.page_call(Intrinsic::Entropy, Vec::new(), Some(Type::I64)),
            "seed_variable" => {
                let args = vec![self.argument(0), self.argument(1)];
                self.page_call(Intrinsic::SeedVariable, args, Some(Type::I64))
            }
            "atomic_add32" => {
                let args = vec![self.argument(0), self.argument(1)];
                self.page_call(Intrinsic::AtomicAdd32, args, Some(Type::I32))
            }
            "state" => self.page_call(Intrinsic::HeapState, Vec::new(), Some(Type::Ptr)),
            "interpreted" => {
                let comptime = self.refs.is_some();
                Some(self.b.iconst(Type::I8, u128::from(comptime)))
            }
            // Only a build that registers objects has code that reports them.
            "reporter" => Some(if self.tracks_leaks() {
                self.glue_of("rt.leaks", "report_glue", TyList::EMPTY)
            } else {
                let none = self.b.emit1(Op::Null, Type::Ptr, None);
                self.number_of(none)
            }),
            "tracking" | "denied" | "as_json" => {
                let config = build_config(self.cx);
                let set = match *name {
                    "tracking" => self.tracks_leaks(),
                    "denied" => config.deny_leaks,
                    _ => config.leak_json,
                };
                Some(self.b.iconst(Type::I8, u128::from(set)))
            }
            "checked" => {
                // The interpreter checks every access itself.
                let checked = self.checks_unsafe() && self.refs.is_none();
                Some(self.b.iconst(Type::I8, u128::from(checked)))
            }
            "is_null" => {
                let at = self.argument(0);
                let null = self.b.emit1(Op::Null, Type::Ptr, None);
                let is = self.b.icmp(IntPred::Eq, at, null);
                Some(self.b.emit1(Op::Cast(CastOp::Zext, is), Type::I8, None))
            }
            "arena_ref" => {
                let at = self.argument(0);
                Some(self.pointer_of(at))
            }
            "typed" => Some(self.argument(0)),
            "slice_data" | "text_data" => {
                let items = self.argument(0);
                Some(self.parts(items).1)
            }
            "slice_at" | "mut_slice_at" => {
                let (data, len) = (self.argument(0), self.argument(1));
                Some(self.make_slice(len, data))
            }
            "valid_bytes" => {
                let bytes = self.argument(0);
                let data = self.parts(bytes).1;
                Some(self.valid_at(data, type_argument(0)))
            }
            "misalignment" => {
                let args = vec![self.argument(0), self.length(1)];
                let past = self.page_call(Intrinsic::Misalignment, args, Some(Type::I64));
                let width = self.address_type();
                past.map(|past| self.convert_int(past, Type::I64, false, width))
            }
            "forget_bytes" => {
                let args = vec![self.argument(0), self.length(1)];
                self.page_call(Intrinsic::MarkUninit, args, None)
            }
            "uninit" => {
                let ty = type_argument(0);
                let slot = self.new_slot(ty);
                let bytes = self.types.layout(ty).size;
                if bytes != 0 {
                    let bytes = self.b.iconst(Type::I64, u128::from(bytes));
                    self.page_call(Intrinsic::MarkUninit, vec![slot, bytes], None);
                }
                self.load_from(slot, ty)
            }
            "transmute"
                if self.types.layout(type_argument(0)).size
                    != self.types.layout(type_argument(1)).size =>
            {
                // The caller reports the sizes.
                self.b.emit(Op::Unreachable, &[], None);
                return true;
            }
            "transmute" => {
                let (from, to) = (declared[0].1, type_argument(1));
                self.transmuted(from, to)
            }
            _ => mote_base::ice!("`{name}` has no body"),
        };
        self.clean_scopes(0);
        let values = value.into_iter().collect();
        self.b.emit(Op::Ret(values), &[], None);
        true
    }

    /// The address of the object that lists without elements share: a header
    /// that says it stays, then a length and a capacity of zero.
    fn empty_object(&mut self) -> ValueId {
        // The immortal flag is the second bit of the upper half of word 0.
        let mut bytes = (1u64 << 33).to_le_bytes().to_vec();
        bytes.resize(32, 0);
        let global = self.data_global(bytes);
        self.b.emit1(Op::GlobalAddr(global), Type::Ptr, None)
    }

    /// The address of the function `destroy` of `module` for values of `held`.
    fn destroy_of(&mut self, module: &str, destroy: &str, held: Ty) -> ValueId {
        self.glue_of(module, destroy, TyList::new(&[held]))
    }

    /// The address of the glue function `destroy` of `module` at `args`.
    fn glue_of(&mut self, module: &str, destroy: &str, args: TyList) -> ValueId {
        let Some(function) = self.map.std_item(module, destroy) else {
            mote_base::ice!("`std.{module}` has no `{destroy}`");
        };
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, function, args);
        self.refer(name.clone(), Ref::Function((function, args)));
        let glue = CalleeRef {
            name,
            sig: self.glue_signature(),
            suspends: false,
        };
        let code = self.b.emit1(Op::FuncAddr(glue), Type::Ptr, None);
        self.number_of(code)
    }

    /// An address as a `USize`.
    pub(super) fn number_of(&mut self, address: ValueId) -> ValueId {
        let width = Ty::Int(IntTy::USize);
        let slot = self.new_slot(width);
        self.store_to(slot, width, address);
        let Some(number) = self.load_from(slot, width) else {
            mote_base::ice!("`USize` has a value");
        };
        number
    }

    /// The body of `run_glue`: a call of the function at an address.
    fn run_glue(&mut self) {
        let (glue, object) = (self.argument(0), self.argument(1));
        let slot = self.new_slot(Ty::Int(IntTy::USize));
        self.store_to(slot, Ty::Int(IntTy::USize), glue);
        let load = Op::Load {
            ptr: slot,
            align: 1,
        };
        let code = self.b.emit1(load, Type::Ptr, None);
        let callee = Callee::Indirect(self.glue_signature());
        let op = Op::Call {
            callee,
            args: vec![code, object],
        };
        self.b.emit(op, &[], None);
    }

    /// The signature of a function that destroys an object.
    fn glue_signature(&mut self) -> Signature {
        let object = (Convention::Read, Ty::Int(IntTy::USize));
        self.signature_of(&[object], Ty::Null)
    }

    /// Reports what a call of `std.mem` asks of the layout of its types: one
    /// size for `transmute` and `bitcast` (E4206), and no padding or a size
    /// for the bytes of a value and a view of them (E4205).
    pub(super) fn check_layouts(
        &mut self,
        def: DefId,
        types: TyList,
        span: Span,
    ) -> Result<(), Diverged> {
        // A function of `std` is checked where the program calls it.
        let caller = self.map.def(self.body_instance.0);
        if caller.is_some_and(|data| self.map.is_std(data.module)) {
            return Ok(());
        }
        let Some(data) = self.map.def(def) else {
            return Ok(());
        };
        if self.map.module_path(data.module) != "std.mem" {
            return Ok(());
        }
        let name = data.name.as_str();
        // A volatile access is one of plain data of at most a pointer.
        if matches!(name, "read_volatile" | "write_volatile" | "at")
            && let Some(&ty) = types.as_slice().first()
        {
            let size = self.types.layout(ty).size;
            let plain = Marker::Pod
                .goal(&self.map, ty)
                .is_some_and(|goal| holds(self.cx, &[], &goal));
            if !plain || size > self.types.spec().pointer_bytes() {
                return self.refuse_layout(
                    Code::E4207,
                    span,
                    format!("`{name}` is for plain data of at most a pointer"),
                    "A volatile access is one of a `Pod` type of at most pointer size.",
                    "access the parts one at a time",
                );
            }
            return Ok(());
        }
        // A pointer reads and writes a type of any layout.
        let is_unsafe = item_signature(self.cx, def)
            .as_fn()
            .is_some_and(|signature| signature.is_unsafe);
        if is_unsafe && name != "transmute" {
            return Ok(());
        }
        let Some(&first) = types.as_slice().first() else {
            return Ok(());
        };
        let sizes = matches!(name, "transmute" | "bitcast" | "try_bitcast");
        let whole = matches!(
            name,
            "bitcast"
                | "try_bitcast"
                | "as_bytes"
                | "as_bytes_mut"
                | "write_unaligned"
                | "view_as_mut"
                | "view_prefix_mut"
        );
        let element = name.starts_with("view_") || name.starts_with("try_view_");
        let layout = self.types.layout(first);
        if sizes && let Some(&second) = types.as_slice().get(1) {
            let target = self.types.layout(second).size;
            if layout.size != target {
                let message = format!("`{name}` reads {} bytes as a type of {target}", layout.size);
                return self.refuse_layout(
                    Code::E4206,
                    span,
                    message,
                    "A value is read as a type of its own size.",
                    "use types of the same size",
                );
            }
        }
        if whole && let Some(gap) = layout.padding.first() {
            let message = format!(
                "`{name}` reads the bytes of a type with padding at bytes {}..{}",
                gap.start, gap.end
            );
            return self.refuse_layout(
                Code::E4205,
                span,
                message,
                "The bytes of an `IntoBytes` value are all initialized.",
                "order or add fields so that the type has no padding",
            );
        }
        if element && layout.size == 0 {
            return self.refuse_layout(
                Code::E4205,
                span,
                format!("`{name}` views bytes as elements of size 0"),
                "An element of a view of bytes has a size.",
                "use an element type with a size",
            );
        }
        Ok(())
    }

    fn refuse_layout(
        &mut self,
        code: Code,
        span: Span,
        message: String,
        rule: &str,
        help: &str,
    ) -> Result<(), Diverged> {
        let at = Span::new(span.file, span.lo() + self.offset, span.hi() + self.offset);
        let diag = Diag::error(code, message)
            .primary(at, "for these types")
            .rule(rule)
            .help(help);
        self.diags.push(diag);
        self.failed = true;
        Err(Diverged)
    }

    /// Whether the bytes at `at` form a value of `ty`, as a `Bool`.
    fn valid_at(&mut self, at: ValueId, ty: Ty) -> ValueId {
        match ty {
            Ty::Bool => {
                let byte = self.bytes_at(at, Type::I8);
                let two = self.b.iconst(Type::I8, 2);
                self.holds(IntPred::Ult, byte, two)
            }
            Ty::Char => {
                // A scalar value is below 0x110000 and no surrogate.
                let code = self.bytes_at(at, Type::I32);
                let surrogates = self.b.iconst(Type::I32, 0xD800);
                let low = self.holds(IntPred::Ult, code, surrogates);
                let past = self.b.iconst(Type::I32, 0xE000);
                let above = self
                    .b
                    .emit1(Op::Binary(BinOp::Sub, code, past), Type::I32, None);
                let room = self.b.iconst(Type::I32, 0x11_0000 - 0xE000);
                let high = self.holds(IntPred::Ult, above, room);
                self.both(BinOp::Or, low, high)
            }
            _ => {
                if let Some((element, length)) = self.types.array(ty) {
                    return self.valid_elements(at, element, length);
                }
                match ty {
                    Ty::Adt(def, args) => self.valid_variants(at, ty, (def, args)),
                    _ => self.yes(),
                }
            }
        }
    }

    fn valid_elements(&mut self, at: ValueId, element: Ty, length: u64) -> ValueId {
        let stride = self.types.layout(element).size;
        if stride == 0 || matches!(element, Ty::Int(_) | Ty::Float(_)) {
            return self.yes();
        }
        let width = self.address_type();
        let head = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        let index = self.b.f.add_param(head, width);
        let so_far = self.b.f.add_param(head, Type::I8);
        let all = self.b.f.add_param(done, Type::I8);
        let zero = self.b.iconst(width, 0);
        let start = self.yes();
        self.b.br(head, &[zero, start]);
        self.b.switch_to(head);
        let length = self.b.iconst(width, u128::from(length));
        let more = self.b.icmp(IntPred::Ult, index, length);
        let out = self.b.create_block();
        self.b.cond_br(more, body, out);
        self.b.seal(body);
        self.b.seal(out);
        self.b.switch_to(out);
        self.b.br(done, &[so_far]);
        self.b.seal(done);
        self.b.switch_to(body);
        let stride = self.b.iconst(width, u128::from(stride));
        let offset = self
            .b
            .emit1(Op::Binary(BinOp::Mul, index, stride), width, None);
        let item = self.part_at(at, offset);
        let item = self.valid_at(item, element);
        let so_far = self.both(BinOp::And, so_far, item);
        let one = self.b.iconst(width, 1);
        let next = self
            .b
            .emit1(Op::Binary(BinOp::Add, index, one), width, None);
        self.b.br(head, &[next, so_far]);
        self.b.seal(head);
        self.b.switch_to(done);
        all
    }

    /// The fields of the variant that the tag names, or of a struct.
    fn valid_variants(&mut self, at: ValueId, ty: Ty, of: (DefId, TyList)) -> ValueId {
        let (Some(agg), Some(adt)) = (self.types.agg(&mut self.b.f, ty), adt_instance(self.cx, of))
        else {
            return self.yes();
        };
        let layout = self.b.f.agg(agg).clone();
        let mut fields = Vec::new();
        for (variant, declared) in adt.variants.iter().enumerate() {
            let mut valid = self.yes();
            for (field, declared) in declared.fields.iter().enumerate() {
                let offset = layout.variants[variant].fields[field].offset;
                let width = self.address_type();
                let offset = self.b.iconst(width, u128::from(offset));
                let part = self.part_at(at, offset);
                let part = self.valid_at(part, declared.ty);
                valid = self.both(BinOp::And, valid, part);
            }
            fields.push(valid);
        }
        match &layout.tag {
            Tag::None => fields.first().copied().unwrap_or_else(|| self.yes()),
            Tag::Tagged { ty, marks } => {
                let tag = self.bytes_at(at, *ty);
                let mut any = self.b.iconst(Type::I8, 0);
                for (&mark, &valid) in marks.iter().zip(&fields) {
                    let mark = self.b.iconst(*ty, mark);
                    let named = self.holds(IntPred::Eq, tag, mark);
                    let named = self.both(BinOp::And, named, valid);
                    any = self.both(BinOp::Or, any, named);
                }
                any
            }
            Tag::Niche {
                offset,
                ty,
                untagged,
                marks,
            } => {
                let width = self.address_type();
                let offset = self.b.iconst(width, u128::from(*offset));
                let niche = self.part_at(at, offset);
                let niche = self.bytes_at(niche, *ty);
                let mut any = self.b.iconst(Type::I8, 0);
                let mut marked = self.b.iconst(Type::I8, 0);
                for (&mark, &valid) in marks.iter().zip(&fields) {
                    let Some(mark) = mark else {
                        continue;
                    };
                    let mark = self.b.iconst(*ty, mark);
                    let named = self.holds(IntPred::Eq, niche, mark);
                    marked = self.both(BinOp::Or, marked, named);
                    let named = self.both(BinOp::And, named, valid);
                    any = self.both(BinOp::Or, any, named);
                }
                let one = self.b.iconst(Type::I8, 1);
                let unmarked = self.both(BinOp::Xor, marked, one);
                let itself = self.both(BinOp::And, unmarked, fields[*untagged as usize]);
                self.both(BinOp::Or, any, itself)
            }
        }
    }

    fn yes(&mut self) -> ValueId {
        self.b.iconst(Type::I8, 1)
    }

    fn part_at(&mut self, at: ValueId, offset: ValueId) -> ValueId {
        let op = Op::PtrAdd {
            ptr: at,
            offset,
            inbounds: true,
        };
        self.b.emit1(op, Type::Ptr, None)
    }

    fn bytes_at(&mut self, at: ValueId, ty: Type) -> ValueId {
        self.b.emit1(Op::Load { ptr: at, align: 1 }, ty, None)
    }

    fn holds(&mut self, predicate: IntPred, a: ValueId, b: ValueId) -> ValueId {
        let holds = self.b.icmp(predicate, a, b);
        self.b.emit1(Op::Cast(CastOp::Zext, holds), Type::I8, None)
    }

    fn both(&mut self, op: BinOp, a: ValueId, b: ValueId) -> ValueId {
        self.b.emit1(Op::Binary(op, a, b), Type::I8, None)
    }

    /// Whether the code being written checks unsafe accesses while it runs.
    fn checks_unsafe(&self) -> bool {
        self.refs.is_none() && build_config(self.cx).checks_unsafe()
    }

    /// Faults in a checked program when `at` is not aligned for `ty`.
    fn check_alignment(&mut self, at: ValueId, ty: Ty) {
        let align = self.types.layout(ty).align;
        if align <= 1 || !self.checks_unsafe() {
            return;
        }
        let width = Type::I64;
        let args = vec![at, self.b.iconst(width, u128::from(align))];
        let Some(past) = self.page_call(Intrinsic::Misalignment, args, Some(width)) else {
            return;
        };
        let zero = self.b.iconst(width, 0);
        let off = self.b.icmp(IntPred::Ne, past, zero);
        let loc = self.loc(self.body.typed.expr(self.body.typed.root).span);
        self.fault_if(off, FaultKind::Misaligned, loc, &[]);
    }

    /// The bytes of a page on the target.
    pub(super) fn page_size(&mut self) -> ValueId {
        let ty = self.address_type();
        let bytes = if ty == Type::I32 { 1 << 16 } else { 1 << 12 };
        self.b.iconst(ty, bytes)
    }

    /// A `USize` parameter as the 64 bits a page call takes.
    fn length(&mut self, at: usize) -> ValueId {
        let (value, width) = (self.argument(at), self.address_type());
        self.convert_int(value, width, false, Type::I64)
    }

    /// The address that the `var` parameter at `at` holds.
    pub(super) fn argument_address(&mut self, at: usize) -> ValueId {
        let local = self.body.typed.params[at];
        match self.locals[local as usize] {
            super::Storage::Ref(var) => self.b.use_var(var),
            super::Storage::Slot(address) | super::Storage::Indirect(address) => address,
            super::Storage::Var(_) | super::Storage::Zst => self.b.emit1(Op::Null, Type::Ptr, None),
        }
    }

    fn volatile_load(&mut self, call: Intrinsic, ty: Type) -> ValueId {
        let at = self.argument(0);
        let op = Op::Call {
            callee: Callee::Intrinsic(call),
            args: vec![at],
        };
        self.b.emit1(op, ty, None)
    }

    fn volatile_store(&mut self, call: Intrinsic) -> Val {
        let args = vec![self.argument(0), self.argument(1)];
        self.page_call(call, args, None)
    }

    fn page_call(&mut self, call: Intrinsic, args: Vec<ValueId>, ret: Option<Type>) -> Val {
        let op = Op::Call {
            callee: Callee::Intrinsic(call),
            args,
        };
        match ret {
            Some(ty) => Some(self.b.emit1(op, ty, None)),
            None => {
                self.b.emit(op, &[], None);
                None
            }
        }
    }

    /// The type of a `USize`.
    pub(super) fn address_type(&mut self) -> Type {
        let Some(ty) = self.value_type(Ty::Int(IntTy::USize)) else {
            mote_base::ice!("`USize` has a value");
        };
        ty
    }

    /// The value of a parameter that has one.
    fn argument(&mut self, at: usize) -> ValueId {
        let local = self.body.typed.params[at];
        let Some(value) = self.read_local(local) else {
            mote_base::ice!("a parameter without a value");
        };
        value
    }

    /// The value of a `move` parameter that goes elsewhere, so it is not
    /// dropped.
    fn moved(&mut self, at: usize) -> Val {
        let local = self.body.typed.params[at];
        let value = self.read_local(local);
        self.set_flag(local, &[], false);
        value
    }

    fn load_at(&mut self, at: ValueId, ty: Ty, aligned: bool) -> Val {
        let value_type = self.value_type(ty)?;
        if aligned {
            self.check_alignment(at, ty);
        }
        if aligned || matches!(value_type, Type::Agg(_)) {
            return self.load_from(at, ty);
        }
        let op = Op::Load { ptr: at, align: 1 };
        Some(self.b.emit1(op, value_type, None))
    }

    pub(super) fn store_at(&mut self, at: ValueId, ty: Ty, value: ValueId, aligned: bool) {
        if aligned {
            self.check_alignment(at, ty);
        }
        if aligned || matches!(self.b.ty(value), Type::Agg(_)) {
            self.store_to(at, ty, value);
        } else {
            let op = Op::Store {
                value,
                ptr: at,
                align: 1,
            };
            self.b.emit(op, &[], None);
        }
    }

    /// The bytes of the first parameter, of type `from`, read as a `to`.
    fn transmuted(&mut self, from: Ty, to: Ty) -> Val {
        let value = self.moved(0);
        let (source, target) = (self.types.layout(from), self.types.layout(to));
        // The slot is as aligned as both types need.
        let slot = self.new_slot(if source.align >= target.align {
            from
        } else {
            to
        });
        self.store_to(slot, from, value?);
        self.load_from(slot, to)
    }
}
