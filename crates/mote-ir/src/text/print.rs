//! Prints a function in the text form.

use std::fmt::Write;

use super::names::{
    BINARY, CASTS, FLOAT_PREDS, INT_PREDS, OVERFLOW, UNARY, fault_name, name_of, scalar_name,
};
use crate::ir::{
    Address, AggClass, Callee, Edge, FieldKind, Function, GlobalKind, InstId, Op, Signature, Tag,
    Type, ValueId,
};
use crate::module::Module;

/// A module: its functions in the order of their names.
pub fn print_module(module: &Module) -> String {
    let mut out = String::new();
    for (at, function) in module.functions().iter().enumerate() {
        if at > 0 {
            out.push('\n');
        }
        out.push_str(&print_function(function));
    }
    out
}

pub fn print_function(f: &Function) -> String {
    let mut p = Printer {
        f,
        out: String::new(),
    };
    p.function();
    p.out
}

struct Printer<'a> {
    f: &'a Function,
    out: String,
}

fn ty_name(ty: Type) -> String {
    match ty {
        Type::Agg(id) => format!("a{}", id.0),
        Type::Vec(lane, lanes) => format!("{}x{lanes}", lane.name()),
        other => scalar_name(other).unwrap_or("?").to_string(),
    }
}

fn rets_text(sig: &Signature) -> String {
    let text = match (sig.rets.as_slice(), sig.noreturn) {
        (_, true) => "noreturn".to_string(),
        ([], false) => "()".to_string(),
        ([one], false) => ty_name(*one),
        (many, false) => {
            let list: Vec<String> = many.iter().map(|t| ty_name(*t)).collect();
            format!("({})", list.join(", "))
        }
    };
    match sig.memory_ret {
        Some((size, align)) => format!("{text} memory({size}, {align})"),
        None => text,
    }
}

fn types_text(types: &[Type]) -> String {
    let list: Vec<String> = types.iter().map(|t| ty_name(*t)).collect();
    list.join(", ")
}

impl Printer<'_> {
    fn line(&mut self, text: &str) {
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn value(&self, v: ValueId) -> String {
        format!("%{}", v.0)
    }

    fn values(&self, vs: &[ValueId]) -> String {
        let list: Vec<String> = vs.iter().map(|&v| self.value(v)).collect();
        list.join(", ")
    }

    fn edge(&self, edge: &Edge) -> String {
        format!("b{}({})", edge.block.0, self.values(&edge.args))
    }

    fn function(&mut self) {
        let f = self.f;
        let header = format!(
            "func @{}({}) -> {} level={} ptr={}{}{} {{",
            f.name,
            types_text(&f.sig.params),
            rets_text(&f.sig),
            f.level,
            f.pointer_bits,
            if f.suspends { " suspends" } else { "" },
            if f.abi_lowered { " abi" } else { "" }
        );
        self.line(&header);
        for (at, agg) in f.aggs.iter().enumerate() {
            let class = match &agg.class {
                AggClass::Zst => "zst".to_string(),
                AggClass::Memory => "memory".to_string(),
                AggClass::Regs(parts) => {
                    let list: Vec<String> = parts
                        .iter()
                        .map(|(offset, ty)| format!("{offset}:{}", ty_name(*ty)))
                        .collect();
                    format!("regs({})", list.join(", "))
                }
            };
            let tag = match &agg.tag {
                Tag::None => "none".to_string(),
                Tag::Tagged { ty, marks } => {
                    let list: Vec<String> = marks.iter().map(u128::to_string).collect();
                    format!("tagged({}, [{}])", ty_name(*ty), list.join(", "))
                }
                Tag::Niche {
                    offset,
                    ty,
                    untagged,
                    marks,
                } => {
                    let list: Vec<String> = marks
                        .iter()
                        .map(|m| m.map_or("_".to_string(), |m| m.to_string()))
                        .collect();
                    format!(
                        "niche({offset}:{} untagged={untagged}, [{}])",
                        ty_name(*ty),
                        list.join(", ")
                    )
                }
            };
            let variants: Vec<String> = agg
                .variants
                .iter()
                .map(|v| {
                    let fields: Vec<String> = v
                        .fields
                        .iter()
                        .map(|field| {
                            let kind = match field.kind {
                                FieldKind::Zst => "zst".to_string(),
                                FieldKind::Scalar(t) => ty_name(t),
                                FieldKind::Agg(a) => format!("a{}", a.0),
                            };
                            format!("{}:{kind}", field.offset)
                        })
                        .collect();
                    format!("[{}]", fields.join(", "))
                })
                .collect();
            let text = format!(
                "  agg a{at} {:?} size={} align={} {class} {tag} [{}]",
                agg.name,
                agg.size,
                agg.align,
                variants.join(" ")
            );
            self.line(&text);
        }
        for (at, global) in f.globals.iter().enumerate() {
            let mut hex = String::new();
            for byte in &global.bytes {
                let _ = write!(hex, "{byte:02x}");
            }
            let kind = match global.kind {
                GlobalKind::StringLiteral => "string",
                GlobalKind::Vtable => "table",
            };
            let text = format!(
                "  global g{at} {:?} {kind} align={} bytes=\"{hex}\"",
                global.symbol, global.align
            );
            self.line(&text);
            for reloc in &global.relocs {
                let target = match &reloc.target {
                    Address::Function(target) => format!(
                        "func_addr @{} : ({}) -> {}{}",
                        target.name,
                        types_text(&target.sig.params),
                        rets_text(&target.sig),
                        if target.suspends { " suspends" } else { "" }
                    ),
                    Address::Global(symbol) => format!("global_named {symbol:?}"),
                };
                let text = format!("  reloc g{at} offset={} {target}", reloc.offset);
                self.line(&text);
            }
        }
        for (at, slot) in f.slots.iter().enumerate() {
            self.line(&format!(
                "  slot s{at} size={} align={}",
                slot.size, slot.align
            ));
        }
        for (at, loc) in f.locs.iter().enumerate() {
            self.line(&format!("  loc l{at} = {}:{}", loc.file, loc.offset));
        }
        for (at, block) in f.blocks.iter().enumerate() {
            let params: Vec<String> = block
                .params
                .iter()
                .map(|&p| format!("{}: {}", self.value(p), ty_name(f.ty(p))))
                .collect();
            let cold = if block.cold { " cold" } else { "" };
            self.line(&format!("b{at}({}){cold}:", params.join(", ")));
            for id in block.insts.iter().copied().chain(block.term) {
                self.inst(id);
            }
        }
        self.line("}");
    }

    fn inst(&mut self, id: InstId) {
        let f = self.f;
        let inst = f.inst(id);
        let results: Vec<String> = inst
            .results
            .iter()
            .map(|&r| format!("{}: {}", self.value(r), ty_name(f.ty(r))))
            .collect();
        let body = self.op(&inst.op);
        let mut text = String::from("  ");
        if !results.is_empty() {
            text.push_str(&results.join(", "));
            text.push_str(" = ");
        }
        text.push_str(&body);
        if let Some(loc) = inst.loc {
            let _ = write!(text, " !loc l{}", loc.0);
        }
        self.line(&text);
    }

    fn op(&self, op: &Op) -> String {
        let v = |x: &ValueId| self.value(*x);
        match op {
            Op::Iconst(value) => format!("iconst {value}"),
            Op::Fconst(bits) => format!("fconst 0x{bits:x}"),
            Op::Null => "null".to_string(),
            Op::FuncAddr(target) => format!(
                "func_addr @{} : ({}) -> {}{}",
                target.name,
                types_text(&target.sig.params),
                rets_text(&target.sig),
                if target.suspends { " suspends" } else { "" }
            ),
            Op::GlobalAddr(g) => format!("global_addr g{}", g.0),
            Op::Slot(s) => format!("slot s{}", s.0),
            Op::Unary(o, a) => format!("{} {}", name_of(UNARY, *o), v(a)),
            Op::Binary(o, a, b) => format!("{} {}, {}", name_of(BINARY, *o), v(a), v(b)),
            Op::Overflow(o, a, b) => format!("{} {}, {}", name_of(OVERFLOW, *o), v(a), v(b)),
            Op::ICmp(p, a, b) => format!("icmp {} {}, {}", name_of(INT_PREDS, *p), v(a), v(b)),
            Op::FCmp(p, a, b) => format!("fcmp {} {}, {}", name_of(FLOAT_PREDS, *p), v(a), v(b)),
            Op::Select(c, a, b) => format!("select {}, {}, {}", v(c), v(a), v(b)),
            Op::Cast(o, a) => format!("{} {}", name_of(CASTS, *o), v(a)),
            Op::Load { ptr, align } => format!("load {}, align {align}", v(ptr)),
            Op::Store { value, ptr, align } => {
                format!("store {}, {}, align {align}", v(value), v(ptr))
            }
            Op::LoadAgg { ptr } => format!("load_agg {}", v(ptr)),
            Op::StoreAgg { value, ptr } => format!("store_agg {}, {}", v(value), v(ptr)),
            Op::PtrAdd {
                ptr,
                offset,
                inbounds,
            } => {
                let flag = if *inbounds { " inbounds" } else { "" };
                format!("ptr_add{flag} {}, {}", v(ptr), v(offset))
            }
            Op::FieldAddr {
                agg,
                ptr,
                variant,
                field,
            } => format!("field_addr a{}, {}, {variant}, {field}", agg.0, v(ptr)),
            Op::Memcpy { dst, src, size } => format!("memcpy {}, {}, {size}", v(dst), v(src)),
            Op::Make { agg, fields } => format!("make a{}({})", agg.0, self.values(fields)),
            Op::VariantMake {
                agg,
                variant,
                fields,
            } => format!(
                "variant_make a{}, {variant}({})",
                agg.0,
                self.values(fields)
            ),
            Op::Extract { agg, index } => format!("extract {}, {index}", v(agg)),
            Op::Insert { agg, index, value } => {
                format!("insert {}, {index}, {}", v(agg), v(value))
            }
            Op::TagOf(a) => format!("tag_of {}", v(a)),
            Op::VariantField {
                agg,
                variant,
                index,
            } => format!("variant_field {}, {variant}, {index}", v(agg)),
            Op::Call { callee, args } => match callee {
                Callee::Direct(target) => format!(
                    "call @{}({}) : ({}) -> {}{}",
                    target.name,
                    self.values(args),
                    types_text(&target.sig.params),
                    rets_text(&target.sig),
                    if target.suspends { " suspends" } else { "" }
                ),
                Callee::Intrinsic(i) => format!("call {}({})", i.name(), self.values(args)),
                Callee::Indirect(sig) => format!(
                    "call_indirect({}) : ({}) -> {}",
                    self.values(args),
                    types_text(&sig.params),
                    rets_text(sig),
                ),
            },
            Op::Own { cell, owned } => {
                format!("{} {cell}", if *owned { "own" } else { "disown" })
            }
            Op::Retain { ptr, glue } => format!(
                "retain @{}({}) : ({}) -> {}",
                glue.name,
                v(ptr),
                types_text(&glue.sig.params),
                rets_text(&glue.sig),
            ),
            Op::DropValue { ptr, glue, cells } => {
                let mut text = format!(
                    "drop_value @{}({}) : ({}) -> {}",
                    glue.name,
                    v(ptr),
                    types_text(&glue.sig.params),
                    rets_text(&glue.sig),
                );
                for cell in cells {
                    let _ = write!(text, " if {cell}");
                }
                text
            }
            Op::Br(edge) => format!("br {}", self.edge(edge)),
            Op::CondBr { cond, then, other } => {
                format!(
                    "cond_br {}, {}, {}",
                    v(cond),
                    self.edge(then),
                    self.edge(other)
                )
            }
            Op::Switch {
                value,
                default,
                cases,
            } => {
                let mut text = format!("switch {}, default {}", v(value), self.edge(default));
                for (case, edge) in cases {
                    let _ = write!(text, ", case {case} {}", self.edge(edge));
                }
                text
            }
            Op::Ret(values) => {
                if values.is_empty() {
                    "ret".to_string()
                } else {
                    format!("ret {}", self.values(values))
                }
            }
            Op::Fault { kind, operands } => {
                if operands.is_empty() {
                    format!("fault {}", fault_name(*kind))
                } else {
                    format!("fault {} {}", fault_name(*kind), self.values(operands))
                }
            }
            Op::Unreachable => "unreachable".to_string(),
        }
    }
}
