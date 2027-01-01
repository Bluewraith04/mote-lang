//! The interpreter: compile time code, lowered to the IR and run here.

mod machine;
mod memory;
mod value;

use std::sync::Arc;

use mote_base::{Code, Diag, FxHashSet, Span, StableHash, StableHasher, Target};
use mote_db::{Cx, Participant, query};
use mote_types::Ty;
use mote_types::comptime::{ConstValue, Outcome, Request, const_value, one};
use mote_types::config::build_config;

use crate::ir::Function;
use crate::lower::{Lowering, Ref, lower_for_comptime, lower_thunk};
use crate::mono::Instance;
use crate::ownership::InsertOwnership;
use crate::pass::{check, run_pipeline};

pub(crate) use value::string_object;

use machine::{Loader, Memory, V};
use memory::Blob;
use value::Codec;

/// A function as compile time code runs it.
#[derive(Debug, PartialEq, Eq)]
pub struct ComptimeIr {
    pub function: Option<Arc<Function>>,
    pub refs: Vec<(String, Ref)>,
}

impl StableHash for ComptimeIr {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        format!("{self:?}").stable_hash(hasher);
    }
}

query! {
    /// A function at level L1, lowered for compile time.
    pub struct ComptimeIrOf as fn comptime_ir(cx, key: (Instance, Target)) -> Arc<ComptimeIr>,
    recover = ir_cycle
    {
        let ((def, args), target) = key;
        let (lowering, refs) = lower_for_comptime(cx, def, args, target);
        let (function, diags) = owned(lowering);
        cx.diags(|sink| {
            for diag in diags {
                diag.emit(sink);
            }
        });
        Arc::new(ComptimeIr {
            function: function.map(Arc::new),
            refs,
        })
    }
}

/// The body that closes the cycle reports it.
fn ir_cycle(_: &Cx<'_>, _: (Instance, Target), _: &[Participant]) -> Arc<ComptimeIr> {
    Arc::new(ComptimeIr {
        function: None,
        refs: Vec::new(),
    })
}

/// The lowered function at level L1, verified.
fn owned(lowering: Lowering) -> (Option<Function>, Vec<Diag>) {
    let Lowering {
        function,
        mut diags,
    } = lowering;
    let function = function.and_then(|mut f| {
        let done = check(&f, "lowering")
            .and_then(|()| run_pipeline(&[&InsertOwnership], &mut f, |_, _| {}));
        match done {
            Ok(()) => Some(f),
            Err(error) => {
                diags.push(error.diag(mote_base::DUMMY_SPAN));
                None
            }
        }
    });
    (function, diags)
}

struct Functions<'a, 'cx> {
    cx: &'a Cx<'cx>,
    target: Target,
    refs: Vec<(String, Ref)>,
    /// What the constants that failed reported.
    failed: Vec<mote_base::Diagnostic>,
}

impl Loader for Functions<'_, '_> {
    fn load(&mut self, name: &str) -> Option<machine::Target> {
        let found = self
            .refs
            .iter()
            .find(|(known, _)| known == name)
            .map(|(_, to)| to.clone());
        let Some(to) = found else {
            mote_base::ice!("a call of `{name}`, which lowering did not record");
        };
        match to {
            Ref::Function(instance) => {
                let ir = comptime_ir(self.cx, (instance, self.target));
                for (name, to) in &ir.refs {
                    if !self.refs.iter().any(|(known, _)| known == name) {
                        self.refs.push((name.clone(), to.clone()));
                    }
                }
                ir.function.clone().map(machine::Target::Function)
            }
            Ref::Operation(op) => Some(machine::Target::Operation(op)),
            Ref::Value(value, ty) => Some(machine::Target::Value(value, ty)),
            Ref::Constant(instance, ty) => match &const_value(self.cx, instance).0 {
                Ok(value) => Some(machine::Target::Value(value.clone(), ty)),
                Err(diags) => {
                    // Those of a generic constant are only known here.
                    if !instance.1.is_empty() {
                        self.failed.extend(diags.iter().cloned());
                    }
                    None
                }
            },
        }
    }

    fn make(&mut self, value: &ConstValue, ty: Ty, memory: &mut Memory) -> Option<V> {
        let codec = Codec {
            cx: self.cx,
            target: self.target,
        };
        let blob = codec.encode(value, ty, memory)?;
        if !memory.given.is_empty() {
            let mut known: FxHashSet<String> =
                self.refs.iter().map(|(name, _)| name.clone()).collect();
            for (name, instance) in memory.given.drain(..) {
                if known.insert(name.clone()) {
                    self.refs.push((name, Ref::Function(instance)));
                }
            }
        }
        Some(
            if matches!(ty, Ty::Adt(..) | Ty::StrSlice | Ty::Fn(..) | Ty::Dyn(..)) {
                V::Agg(std::rc::Rc::new(blob))
            } else if let Some(&ptr) = blob.ptrs.get(&0) {
                V::Ptr(ptr)
            } else {
                V::Int(blob.int(0, blob.bytes.len() as u64))
            },
        )
    }
}

/// Evaluates an expression: the [`mote_types::comptime::Engine`].
pub fn engine(cx: &Cx<'_>, request: &Request) -> Outcome {
    let target = build_config(cx).target;
    let timer = mote_base::trace::span("comptime", "lower");
    let (lowering, refs) = lower_thunk(cx, request, target);
    let (function, diags) = owned(lowering);
    let Some(function) = function else {
        return Err(diags.into_iter().flat_map(one).collect());
    };
    let root = request.body.expr(request.body.root);
    let at = Span::new(
        root.span.file,
        root.span.lo() + request.base.lo(),
        root.span.hi() + request.base.lo(),
    );
    let mut loader = Functions {
        cx,
        target,
        refs,
        failed: Vec::new(),
    };
    drop(timer);
    let _timer = mote_base::trace::span("comptime", "interpret");
    let ran = machine::run(cx, &mut loader, Arc::new(function), at);
    let (value, mut memory) = match ran {
        Ok(done) => done,
        Err(diag) => {
            let mut all = loader.failed;
            all.extend(diag.map(|d| one(*d)).into_iter().flatten());
            return Err(all);
        }
    };
    for (name, to) in loader.refs {
        if let Ref::Function(instance) = to {
            memory.instances.insert(name, instance);
        }
    }
    decode(cx, target, value, root.ty, &memory).ok_or_else(|| {
        one(
            Diag::error(Code::E6030, "this value cannot exist at run time")
                .primary(at, "evaluated here")
                .rule("A value leaves compile time only when the program can hold it.")
                .help(
                    "compute a value made of numbers, strings, structs, enums, arrays \
             and functions that capture nothing",
                ),
        )
    })
}

fn decode(
    cx: &Cx<'_>,
    target: Target,
    value: Option<V>,
    ty: Ty,
    memory: &Memory,
) -> Option<ConstValue> {
    let codec = Codec { cx, target };
    let Some(value) = value else {
        return Some(ConstValue::Null);
    };
    let size = codec.layout(ty)?.size;
    let blob = match value {
        V::Int(v) => {
            let mut blob = Blob::zeroed(size);
            blob.set_int(0, size, v);
            blob
        }
        V::Ptr(p) => {
            let mut blob = Blob::zeroed(size);
            blob.set_ptr(0, size, p);
            blob
        }
        V::Agg(blob) => (*blob).clone(),
    };
    codec.decode(&blob, ty, memory)
}
