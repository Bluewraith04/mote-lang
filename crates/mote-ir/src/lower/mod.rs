//! Lowering of a checked function body to a function at level L0.

mod array;
pub(crate) mod assert;
mod call;
mod closure;
mod constant;
mod drop;
mod dyns;
mod expr;
mod intrinsic;
mod memory;
mod ops;
mod pat;
mod slice;
mod start;

pub(crate) use closure::held_type;
pub(crate) use drop::drop_methods;
pub(crate) use dyns::{discards, is_virtual, parameters, vtable};
pub use start::{START, Test, lower_start, lower_tests};

use std::sync::Arc;

use mote_base::FxHashMap;
use mote_base::{Code, Diag, Span, Target};
use mote_db::Cx;
use mote_types::body::{ExprId, ExprKind, LocalId, LoopId, PatId, PatKind};
use mote_types::callable;
use mote_types::comptime::{CompileOp, ConstValue, Request};
use mote_types::dyns::entry_of;
use mote_types::sig::{Convention, FnSig, SigKind};
use mote_types::traits::conformance;
use mote_types::ty::{DefId, DefKind};
use mote_types::{
    CheckedBody, DefMap, Ty, TyList, argument_names, def_map, generics_of, instance_body,
    item_signature, normalize_concrete, symbol_arguments,
};

use crate::builder::{Builder, Variable};
use crate::ir::{
    BlockId, FaultKind, Function, GlobalId, Level, LocId, Op, Signature, Type, ValueId,
};
use crate::layouts::Types;
use crate::mono::Instance;

/// The code after this point cannot run.
pub(crate) struct Diverged;

/// The value of an expression: `None` when it takes no bytes.
pub(crate) type Val = Option<ValueId>;

pub(crate) type Lowered = Result<Val, Diverged>;

/// Where a local lives.
#[derive(Clone, Copy)]
enum Storage {
    /// Takes no bytes.
    Zst,
    /// A value that changes by new assignments.
    Var(Variable),
    /// A stack slot, at this address.
    Slot(ValueId),
    /// Memory owned by the caller, at the address the parameter holds.
    Indirect(ValueId),
    /// A `var` binding of `match var`: part of the matched value, at the
    /// address the variable holds.
    Ref(Variable),
}

struct LoopCtx {
    id: LoopId,
    /// Where `continue` goes.
    cont: BlockId,
    exit: BlockId,
    /// Where the scopes stood when the loop started.
    mark: drop::Mark,
}

pub(crate) struct Lowerer<'a, 'cx> {
    /// What the names called by compile time code stand for; `None` in code
    /// for run time.
    refs: Option<Vec<(String, Ref)>>,
    /// The instance whose body is being lowered.
    body_instance: (DefId, TyList),
    cx: &'a Cx<'cx>,
    map: Arc<DefMap>,
    types: Types<'a, 'cx>,
    b: Builder,
    body: Arc<CheckedBody>,
    file: u32,
    offset: u32,
    locals: Vec<Storage>,
    loops: Vec<LoopCtx>,
    faults: FxHashMap<(FaultKind, LocId), BlockId>,
    strings: FxHashMap<Arc<str>, u32>,
    /// The vtables of the function, by symbol.
    vtables: FxHashMap<String, GlobalId>,
    /// What the body drops, if it drops anything.
    drops: Option<Box<drop::Drops>>,
    /// Whether the glue being written adds references and drops nothing.
    retaining: bool,
    /// Whether the walk over a value states its references instead of dropping.
    tracing: bool,
    /// A default value is being lowered, in the body of the callee.
    in_default: bool,
    /// A construct that cannot be lowered was reported.
    failed: bool,
    diags: Vec<Diag>,
}

/// The name of a function in the IR: its module, its type and its name.
pub fn qualified_name(map: &DefMap, def: DefId) -> String {
    let Some(data) = map.def(def) else {
        mote_base::ice!("the name of a definition that does not exist was asked for");
    };
    map.path(data)
}

/// What came of lowering one function.
pub struct Lowering {
    pub function: Option<Function>,
    pub diags: Vec<Diag>,
}

/// What a name called by compile time code stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ref {
    Function(Instance),
    /// A named constant of this type.
    Constant(Instance, Ty),
    /// An operation of the interpreter, on elements of this type.
    Operation(CompileOp),
    /// A value of this type that only compile time has.
    Value(ConstValue, Ty),
}

impl<'a, 'cx> Lowerer<'a, 'cx> {
    /// A lowerer for a body whose spans are relative to `at`.
    fn new(
        cx: &'a Cx<'cx>,
        target: Target,
        name: &str,
        body: Arc<CheckedBody>,
        body_instance: Instance,
        at: Span,
    ) -> Self {
        let skeleton = Function::new(
            name,
            Level::L0,
            target.spec().pointer_width,
            Signature::default(),
        );
        Lowerer {
            cx,
            map: def_map(cx, ()),
            types: Types::new(cx, target),
            b: Builder::new(skeleton),
            refs: None,
            body_instance,
            body,
            file: at.file.index(),
            offset: at.lo(),
            locals: Vec::new(),
            loops: Vec::new(),
            faults: FxHashMap::default(),
            strings: FxHashMap::default(),
            vtables: FxHashMap::default(),
            drops: None,
            retaining: false,
            tracing: false,
            in_default: false,
            failed: false,
            diags: Vec::new(),
        }
    }

    /// The function, unless something in it could not be lowered.
    fn finish(mut self) -> (Lowering, Vec<(String, Ref)>) {
        let failed = self.failed || self.types.too_large;
        let diags = std::mem::take(&mut self.diags);
        let refs = self.refs.take().unwrap_or_default();
        let function = (!failed).then(|| self.b.finish());
        (Lowering { function, diags }, refs)
    }

    pub(crate) fn refer(&mut self, name: String, to: Ref) {
        if let Some(refs) = &mut self.refs
            && !refs.iter().any(|(known, _)| *known == name)
        {
            refs.push((name, to));
        }
    }
}

/// The name of an instance: that of its function, with its type arguments.
pub fn instance_name(cx: &Cx<'_>, map: &DefMap, def: DefId, args: TyList) -> String {
    if let Some(around) = callable::enclosing(cx, def) {
        let index = cx.lookup(def).disambiguator;
        return format!("{}.cl{index}", instance_name(cx, map, around, args));
    }
    if let Some(method) = entry_of(cx, def) {
        let method = instance_name(cx, map, method, args);
        return format!("{method}{}", crate::mangle::ENTRY_SUFFIX);
    }
    if let Some(name) = trait_method_name(cx, map, def, args) {
        return name;
    }
    let args = symbol_arguments(&generics_of(cx, def), args);
    qualified_name(map, def) + &argument_names(map, args)
}

/// `type|trait|method<arguments>` for a method a conformance or a trait gives,
/// with the arguments of the type, of the trait and of the method.
fn trait_method_name(cx: &Cx<'_>, map: &DefMap, def: DefId, args: TyList) -> Option<String> {
    let data = map.def(def)?;
    let owner = map.def(data.owner?)?;
    let (trait_, self_ty, mut of, own) = match owner.kind {
        DefKind::Extend => {
            let header = conformance(cx, owner.def)?;
            let count = generics_of(cx, owner.def).params.len();
            let (of_block, own) = args.as_slice().split_at(count);
            let concrete = |t: &Ty| normalize_concrete(cx, t.substitute(of_block));
            let mut header_args = header.args.as_slice().iter().map(concrete);
            let self_ty = header_args.next()?;
            (header.trait_, self_ty, header_args.collect::<Vec<_>>(), own)
        }
        DefKind::Trait => {
            let count = generics_of(cx, owner.def).params.len();
            let (of_trait, own) = args.as_slice().split_at(count);
            let (&self_ty, rest) = of_trait.split_first()?;
            (owner.def, self_ty, rest.to_vec(), own)
        }
        _ => return None,
    };
    let trait_ = map.def(trait_)?;
    let (path, mut arguments) = match self_ty {
        Ty::Adt(adt, of_type) => {
            let adt = map.def(adt)?;
            let path = qualified_name(map, adt.def);
            (path, of_type.as_slice().to_vec())
        }
        other => (format!("std.{}", other.builtin_name()?), Vec::new()),
    };
    arguments.append(&mut of);
    arguments.extend_from_slice(own);
    Some(format!(
        "{path}|{}|{}{}",
        qualified_name(map, trait_.def),
        data.name,
        argument_names(map, TyList::new(&arguments)),
    ))
}

/// A signature with its associated types replaced.
fn concrete(cx: &Cx<'_>, mut sig: FnSig) -> FnSig {
    if let Some((_, ty)) = &mut sig.receiver {
        *ty = normalize_concrete(cx, *ty);
    }
    for param in &mut sig.params {
        param.ty = normalize_concrete(cx, param.ty);
    }
    sig.ret = normalize_concrete(cx, sig.ret);
    sig
}

/// Lowers one instance of a function to level L0.
///
/// Gives no function when the body has errors or uses a construct that is not
/// lowered; those are reported in the diagnostics.
pub fn lower_function(cx: &Cx<'_>, def: DefId, args: TyList, target: Target) -> Lowering {
    let empty = Lowering {
        function: None,
        diags: Vec::new(),
    };
    if let Some(around) = callable::enclosing(cx, def) {
        return closure::lower_closure(cx, (def, args), around, target, false).0;
    }
    if let Some(method) = entry_of(cx, def) {
        return dyns::lower_entry(cx, (def, args), method, target, false).0;
    }
    let map = def_map(cx, ());
    let Some(data) = map.def(def) else {
        return empty;
    };
    if !data.kind.has_body() {
        return empty;
    }
    let signature = item_signature(cx, def);
    let SigKind::Fn(sig) = &signature.kind else {
        return empty;
    };
    let body = instance_body(cx, (def, args));
    if body
        .diags
        .iter()
        .any(|d| d.code.info().severity == mote_base::Severity::Error)
    {
        return empty;
    }
    let Some((file, offset)) = mote_types::sig::declaration_site(cx, &map, def) else {
        return empty;
    };
    let name = instance_name(cx, &map, def, args);
    let at = Span::new(file, offset, offset);
    let mut lowerer = Lowerer::new(cx, target, &name, body, (def, args), at);
    let sig = concrete(cx, sig.substitute(args.as_slice()));
    lowerer.run(&declared_params(&sig), sig.ret, None);
    lowerer.finish().0
}

/// Lowers one instance of a function as compile time code runs it, with what
/// each name it calls stands for.
pub fn lower_for_comptime(
    cx: &Cx<'_>,
    def: DefId,
    args: TyList,
    target: Target,
) -> (Lowering, Vec<(String, Ref)>) {
    let empty = || {
        (
            Lowering {
                function: None,
                diags: Vec::new(),
            },
            Vec::new(),
        )
    };
    if let Some(around) = callable::enclosing(cx, def) {
        return closure::lower_closure(cx, (def, args), around, target, true);
    }
    if let Some(method) = entry_of(cx, def) {
        return dyns::lower_entry(cx, (def, args), method, target, true);
    }
    let map = def_map(cx, ());
    let Some(data) = map.def(def) else {
        return empty();
    };
    if !data.kind.has_body() {
        return empty();
    }
    let signature = item_signature(cx, def);
    let SigKind::Fn(sig) = &signature.kind else {
        return empty();
    };
    let body = instance_body(cx, (def, args));
    if mote_types::comptime::broken(&body) {
        return empty();
    }
    let Some((file, offset)) = mote_types::sig::declaration_site(cx, &map, def) else {
        return empty();
    };
    let name = instance_name(cx, &map, def, args);
    let at = Span::new(file, offset, offset);
    let mut lowerer = Lowerer::new(cx, target, &name, body, (def, args), at);
    lowerer.refs = Some(Vec::new());
    let sig = concrete(cx, sig.substitute(args.as_slice()));
    lowerer.run(&declared_params(&sig), sig.ret, None);
    lowerer.finish()
}

/// Lowers an expression to a function that computes it.
pub fn lower_thunk(
    cx: &Cx<'_>,
    request: &Request,
    target: Target,
) -> (Lowering, Vec<(String, Ref)>) {
    let body = Arc::new(CheckedBody {
        typed: (*request.body).clone(),
        imports: Vec::new(),
        diags: Vec::new(),
        placed: Vec::new(),
    });
    let ret = body.typed.expr(body.typed.root).ty;
    let map = def_map(cx, ());
    let name = format!("comptime|{}", qualified_name(&map, request.def));
    let mut lowerer = Lowerer::new(
        cx,
        target,
        &name,
        body,
        (request.def, request.args),
        request.base,
    );
    lowerer.refs = Some(Vec::new());
    lowerer.run(&[], ret, None);
    lowerer.finish()
}

impl Lowerer<'_, '_> {
    pub(crate) fn typed(&self) -> Arc<CheckedBody> {
        Arc::clone(&self.body)
    }

    fn ty_of(&self, expr: ExprId) -> Ty {
        self.body.typed.expr(expr).ty
    }

    /// The IR type of a source type, `None` for one without a value.
    pub(crate) fn value_type(&mut self, ty: Ty) -> Option<Type> {
        self.types.value_type(&mut self.b.f, ty)
    }

    pub(crate) fn loc(&mut self, span: Span) -> LocId {
        self.b.f.new_loc(self.file, self.offset + span.lo())
    }

    /// Reports a construct that is not lowered.
    pub(crate) fn unsupported(&mut self, span: Span, what: &str) {
        self.failed = true;
        let at = Span::new(span.file, span.lo() + self.offset, span.hi() + self.offset);
        let diag = Diag::error(
            Code::E8775,
            format!("this compiler does not support {what}"),
        )
        .primary(at, "not supported here")
        .rule("A construct that is not implemented is rejected, never ignored.")
        .help("remove it or write it with the supported constructs");
        self.diags.push(diag);
    }

    /// The signature of a function as the IR sees it.
    pub(crate) fn ir_signature(&mut self, sig: &FnSig) -> Signature {
        self.signature_of(&declared_params(sig), sig.ret)
    }

    fn signature_of(&mut self, declared: &[(Convention, Ty)], ret: Ty) -> Signature {
        let mut params = Vec::new();
        for (convention, ty) in self.effective(declared, ret) {
            if let Some(ty) = self.param_type(convention, ty) {
                params.push(ty);
            }
        }
        let rets = self.value_type(ret).into_iter().collect();
        Signature {
            params,
            rets,
            noreturn: ret == Ty::Never,
            memory_ret: None,
        }
    }

    /// A parameter that is not read-only is passed as an address.
    fn param_type(&mut self, convention: Convention, ty: Ty) -> Option<Type> {
        match convention {
            Convention::Var => Some(Type::Ptr),
            _ => self.value_type(ty),
        }
    }

    /// Lowers the body as a function of `declared`. The body of a closure has
    /// `captures` and whether it owns them, and takes the address of its
    /// environment before its parameters.
    fn run(
        &mut self,
        declared: &[(Convention, Ty)],
        ret: Ty,
        captures: Option<(&[LocalId], bool)>,
    ) {
        let declared = &self.effective(declared, ret)[..];
        let typed = self.typed();
        let mut ir_sig = self.signature_of(declared, ret);
        if captures.is_some() {
            ir_sig.params.insert(0, Type::Ptr);
        }
        self.b.f.sig = ir_sig;
        let entry = self.b.create_block();
        self.b.seal(entry);
        self.b.switch_to(entry);
        let env = captures.map(|_| self.b.f.add_param(entry, Type::Ptr));
        let mut incoming = Vec::new();
        for &(convention, ty) in declared {
            let value = self
                .param_type(convention, ty)
                .map(|t| self.b.f.add_param(entry, t));
            incoming.push(value);
        }
        let slotted = self.address_taken();
        self.prepare_drops();
        let in_place = in_place_bindings(&typed.typed);
        self.locals = vec![Storage::Zst; typed.typed.locals.len()];
        // Storage for every local; slots first so they dominate every use.
        for (at, local) in typed.typed.locals.iter().enumerate() {
            let is_param = typed.typed.params.iter().position(|&p| p as usize == at);
            let convention = is_param.map(|i| declared[i].0);
            if convention == Some(Convention::Var) {
                self.locals[at] = match incoming[is_param.unwrap_or(0)] {
                    Some(ptr) => Storage::Indirect(ptr),
                    None => Storage::Zst,
                };
                continue;
            }
            let Some(ty) = self.value_type(local.ty) else {
                continue;
            };
            if in_place[at] {
                self.locals[at] = Storage::Ref(self.b.declare_var(Type::Ptr));
            } else if slotted[at] || self.droppable(local.ty) {
                self.locals[at] = Storage::Slot(self.new_slot(local.ty));
            } else {
                self.locals[at] = Storage::Var(self.b.declare_var(ty));
            }
        }
        for (position, &local) in typed.typed.params.iter().enumerate() {
            let Some(value) = incoming[position] else {
                continue;
            };
            if declared[position].0 != Convention::Var {
                self.write_local(local, Some(value));
            }
        }
        if let Some((env, (captures, owning))) = env.zip(captures) {
            self.bind_captures(env, captures, owning);
        }
        // The callee owns a `move` argument.
        for (position, &local) in typed.typed.params.iter().enumerate() {
            if declared[position].0 == Convention::Move {
                self.own(local, true);
            }
        }
        let root = typed.typed.root;
        let written = Some(self.body_instance.0);
        if self.map.std_item("mem", "replace") == written {
            self.replace(declared);
        } else if self.map.std_item("mem", "get") == written {
            self.get(declared);
        } else if self.map.std_item("mem", "set") == written {
            self.set(declared);
        } else if self.map.std_item("list", "place") == written {
            let at = self.argument_address(0);
            self.ret(Some(at));
        } else if self.memory_body(declared) {
        } else if self.map.std_item("list", "element") == written
            || self.map.std_item("list", "element_ref") == written
        {
            self.element();
        } else if let Ok(value) = self.lower_expr(root) {
            let values: Vec<ValueId> = value.into_iter().collect();
            if self.b.current().is_some() {
                self.take(root);
                self.drop_temps(0);
                self.clean_scopes(0);
            }
            if self.b.current().is_some() {
                if self.b.f.sig.noreturn {
                    self.b.emit(Op::Unreachable, &[], None);
                } else {
                    self.b.emit(Op::Ret(values), &[], None);
                }
            }
        }
        let limit = 1usize << 24;
        if self.b.f.insts.len() > limit {
            self.failed = true;
            let at = typed.typed.expr(root).span;
            let at = Span::new(at.file, at.lo() + self.offset, at.hi() + self.offset);
            let diag = Diag::error(
                Code::E9063,
                format!("`{}` has more than {limit} instructions", self.b.f.name),
            )
            .primary(at, "this function is too large")
            .rule("a function lowers to at most 16777216 instructions")
            .help("split the function into smaller functions");
            self.diags.push(diag);
        }
    }

    /// Whether each local has its address passed on.
    fn address_taken(&mut self) -> Vec<bool> {
        let typed = self.typed();
        let mut taken = vec![false; typed.typed.locals.len()];
        // Bindings made in place are parts of the matched value.
        for (value, _) in typed.typed.in_place_matches() {
            mark_root(&typed.typed, value, &mut taken);
        }
        // A closure holds the addresses of what it captures.
        for &local in typed.typed.closures.iter().flat_map(|c| &c.captures) {
            taken[local as usize] = true;
        }
        // The rest of a matched array is a slice of it where it is.
        for (value, pat) in typed.typed.matches() {
            if typed.typed.names_rest(pat) {
                mark_root(&typed.typed, value, &mut taken);
            }
        }
        for expr in &typed.typed.exprs {
            // Elements are reached through the address of the array.
            if let ExprKind::Index { base, .. } | ExprKind::Slice { base, .. } = expr.kind {
                mark_root(&typed.typed, base, &mut taken);
            }
            if let ExprKind::CallValue {
                callee,
                ref args,
                spread: false,
            } = expr.kind
            {
                let callee = typed.typed.expr(callee).ty;
                for (at, &arg) in args.iter().enumerate() {
                    if closure::changes(callee, at) {
                        mark_root(&typed.typed, arg, &mut taken);
                    }
                }
            }
            let ExprKind::Call {
                callee: mote_types::body::Callee::Function(def, _),
                receiver,
                args,
            } = &expr.kind
            else {
                continue;
            };
            let signature = item_signature(self.cx, *def);
            let SigKind::Fn(callee) = &signature.kind else {
                continue;
            };
            let declared = self.effective(&declared_params(callee), callee.ret);
            if let Some(receiver) = receiver
                && callee.receiver.is_some()
                && declared[0].0 == Convention::Var
            {
                mark_root(&typed.typed, *receiver, &mut taken);
            }
            for &(param, arg) in args {
                let at = param as usize + usize::from(receiver.is_some());
                if declared[at].0 == Convention::Var {
                    mark_root(&typed.typed, arg, &mut taken);
                }
            }
        }
        taken
    }

    fn new_slot(&mut self, ty: Ty) -> ValueId {
        let layout = self.types.layout(ty);
        let slot = self.b.f.new_slot(layout.size, layout.align);
        let entry = BlockId(0);
        self.b.f.push(entry, Op::Slot(slot), &[Type::Ptr], None)[0]
    }

    /// Stores a value in a local, as a new assignment.
    pub(crate) fn write_local(&mut self, local: LocalId, value: Val) {
        let ty = self.body.typed.local(local).ty;
        match (self.locals[local as usize], value) {
            (Storage::Var(var), Some(value)) => self.b.def_var(var, value),
            (Storage::Slot(addr) | Storage::Indirect(addr), Some(value)) => {
                self.store_to(addr, ty, value);
            }
            (Storage::Ref(var), Some(value)) => {
                let addr = self.b.use_var(var);
                self.store_to(addr, ty, value);
            }
            _ => {}
        }
    }

    /// The branch to the fault block of a kind and place, with its operands.
    pub(crate) fn fault_block(
        &mut self,
        kind: FaultKind,
        loc: LocId,
        operands: &[Type],
    ) -> BlockId {
        let key = (kind, loc);
        if let Some(&block) = self.faults.get(&key) {
            return block;
        }
        let saved = self.b.current();
        let block = self.b.create_block();
        let params: Vec<ValueId> = operands
            .iter()
            .map(|&t| self.b.f.add_param(block, t))
            .collect();
        self.b.f.blocks[block.index()].cold = true;
        self.b.switch_to(block);
        self.b.emit(
            Op::Fault {
                kind,
                operands: params,
            },
            &[],
            Some(loc),
        );
        self.b.seal(block);
        if let Some(saved) = saved {
            self.b.switch_to(saved);
        }
        self.faults.insert(key, block);
        block
    }
}

fn declared_params(sig: &FnSig) -> Vec<(Convention, Ty)> {
    sig.receiver
        .iter()
        .copied()
        .chain(sig.params.iter().map(|p| (p.convention, p.ty)))
        .collect()
}

/// Marks the local at the root of a place expression.
/// The locals that a `var` binding of a `match var` arm names.
fn in_place_bindings(body: &mote_types::body::TypedBody) -> Vec<bool> {
    fn visit(body: &mote_types::body::TypedBody, pat: PatId, found: &mut [bool]) {
        let mut inner = |pats: &[PatId]| {
            for &pat in pats {
                mote_base::stack_guard(|| visit(body, pat, found));
            }
        };
        match &body.pat(pat).kind {
            PatKind::Binding { local, sub } => {
                inner(sub.as_slice());
                found[*local as usize] |= body.local(*local).mutable;
            }
            PatKind::Variant { fields, .. } => inner(fields),
            PatKind::Array {
                prefix,
                named,
                suffix,
                ..
            } => {
                inner(prefix);
                inner(named.as_slice());
                inner(suffix);
            }
            PatKind::Or(alternatives) => inner(alternatives),
            _ => {}
        }
    }
    let mut found = vec![false; body.locals.len()];
    body.in_place_matches()
        .for_each(|(_, pat)| visit(body, pat, &mut found));
    // What is bound behind a `MutRef` names the value it refers to.
    for pat in &body.pats {
        if let PatKind::Deref(inner) = pat.kind
            && let PatKind::Binding { local, .. } = body.pat(inner).kind
        {
            found[local as usize] = true;
        }
    }
    found
}

fn mark_root(body: &mote_types::body::TypedBody, expr: ExprId, taken: &mut [bool]) {
    match body.expr(expr).kind {
        ExprKind::Local(local) => taken[local as usize] = true,
        ExprKind::Field { base, .. }
        | ExprKind::Payload { base, .. }
        | ExprKind::Index { base, .. } => mark_root(body, base, taken),
        _ => {}
    }
}
