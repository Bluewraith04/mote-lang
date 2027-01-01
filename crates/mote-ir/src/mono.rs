//! The instances of functions that a package runs.

use std::sync::Arc;

use mote_base::{ChainStep, Code, Diag, Note, Report, Span, StableHash, StableHasher};
use mote_base::{FxHashMap, FxHashSet};
use mote_db::{Cx, query};
use mote_types::body::{Callee, ExprKind, Literal, TypedBody};
use mote_types::callable;
use mote_types::comptime::{Evaluated, compile_op, comptime_values, const_value, default_value};
use mote_types::config::build_config;
use mote_types::copy::{is_box, is_list};
use mote_types::dyns::{entry_of, is_call};
use mote_types::entry::{MainForm, leak_report, main_form, main_function, test_functions};
use mote_types::sig::{Convention, declaration_site};
use mote_types::ty::DefKind;
use mote_types::{
    DefId, DefMap, Ty, TyList, adt_instance, def_map, generics_of, instance_body, item_signature,
    normalize_concrete, type_name,
};

use crate::lower::{discards, held_type, instance_name, is_virtual, parameters, vtable};
use crate::mangle::type_id;

/// A function and its type arguments.
pub type Instance = (DefId, TyList);

/// The most types one list of type arguments writes out.
const MAX_ARGUMENT_SIZE: u32 = 4096;

/// The most instances searched for what only compile time has.
const MAX_SEARCH: usize = 4096;

fn hash_instance((def, args): Instance, hasher: &mut StableHasher) {
    Ty::Adt(def, args).stable_hash(hasher);
}

/// The calls of one instance, with spans relative to its function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Callees(pub Vec<(Instance, Span)>);

impl StableHash for Callees {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.0.len() as u64);
        for (instance, span) in &self.0 {
            hash_instance(*instance, hasher);
            hasher.write_u64(u64::from(span.lo()));
            hasher.write_u64(u64::from(span.hi()));
        }
    }
}

/// The instances reached from the functions without type parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instances(pub Vec<Instance>);

impl StableHash for Instances {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.0.len() as u64);
        for &instance in &self.0 {
            hash_instance(instance, hasher);
        }
    }
}

query! {
    /// The instances one instance calls, each once.
    pub struct InstanceCallees as fn instance_callees(cx, key: (DefId, TyList)) -> Arc<Callees> {
        let map = def_map(cx, ());
        if let Some(method) = entry_of(cx, key.0) {
            return Arc::new(Callees(entry_callees(cx, &map, (method, key.1))));
        }
        // The body a closure is written in names what the closure calls.
        // A constant or a type has no code, so its closures name their own.
        let in_code = |around| {
            map.def(around).is_some_and(|d| d.kind == DefKind::Function)
        };
        if callable::enclosing(cx, key.0).is_some_and(in_code) {
            return Arc::new(Callees(Vec::new()));
        }
        let body = instance_body(cx, key);
        let mut seen = FxHashSet::default();
        // A named constant is computed while compiling.
        let constant = |def| map.def(def).is_some_and(|d| d.kind == DefKind::Const);
        let staged = |at: usize| {
            let at = at as u32;
            body.typed.staged.iter().any(|&(from, to)| from <= at && at < to)
        };
        // What drops also calls the `drop` methods of its types.
        // A literal that is only viewed as a slice makes no `String`.
        let viewed: FxHashSet<u32> = body
            .typed
            .exprs
            .iter()
            .filter_map(|e| match e.kind {
                ExprKind::Slice { base, .. } => {
                    let literal = matches!(
                        body.typed.expr(base).kind,
                        ExprKind::Literal(Literal::String(_))
                    );
                    literal.then_some(base)
                }
                _ => None,
            })
            .collect();
        let types = body
            .typed
            .exprs
            .iter()
            .enumerate()
            .filter(|(at, _)| !viewed.contains(&(*at as u32)))
            .map(|(_, e)| (e.ty, e.span));
        let types = types.chain(body.typed.locals.iter().map(|l| (l.ty, l.span)));
        // A body the compiler writes may name a type only as its argument.
        let at = body.typed.expr(body.typed.root).span;
        let types = types.chain(key.1.as_slice().iter().map(|&ty| (ty, at)));
        let mut known = FxHashSet::default();
        let mut drops = Vec::new();
        for (ty, span) in types {
            let mut methods = Vec::new();
            crate::lower::drop_methods(cx, &map, ty, &mut known, &mut methods);
            drops.extend(methods.into_iter().map(|method| (method, span)));
        }
        let run = body.typed.exprs.iter().enumerate().filter(|&(at, _)| !staged(at));
        let calls = run.filter_map(|(_, expr)| match expr.kind {
            ExprKind::Call {
                callee: Callee::Function(def, args),
                ..
            } if !constant(def)
                && compile_op(&map, def).is_none()
                && !is_virtual(cx, &map, def, args) =>
            {
                // A direct call of an assertion calls its check.
                let def = crate::lower::assert::check_of(&map, def).unwrap_or(def);
                Some(((def, args), expr.span))
            }
            ExprKind::Closure { index } => {
                let closure = &body.typed.closures[index as usize];
                Some(((closure.def, key.1), expr.span))
            }
            _ => None,
        });
        // A slice whose bounds are checked calls what says they failed.
        let checked = body.typed.exprs.iter().find(|e| match e.kind {
            ExprKind::Slice { start, end, .. } => start.is_some() || end.is_some(),
            ExprKind::Index { base, .. } => match body.typed.expr(base).ty {
                Ty::Adt(def, _) if is_list(&map, def) => true,
                ty => map.slice_element(ty).is_some(),
            },
            _ => false,
        });
        let faults = checked.into_iter().flat_map(|e| {
            let helpers = ["index_fault", "range_fault", "boundary_fault"];
            helpers.into_iter().filter_map(|name| {
                let def = map.std_item("list", name)?;
                Some(((def, TyList::new(&[])), e.span))
            })
        });
        // The compiler writes these, which take the address of another.
        let glue = [
            ("drop_value_of", "drop_value"),
            ("destroy_of", "box_destroy"),
            ("class_destroy_of", "class_destroy"),
        ]
        .into_iter()
        .find(|&(of, _)| map.std_item("mem", of) == Some(key.0))
        .and_then(|(_, named)| map.std_item("mem", named))
        .map(|def| ((def, key.1), at));
        let traced = if build_config(cx).tracks_leaks() {
            tracing_callees(cx, &map, key, &body.typed, at)
        } else {
            Vec::new()
        };
        let held = constant_functions(cx, &map, key, &body.typed, &staged);
        let tables = vtable_callees(cx, &map, &body.typed, &staged);
        let calls = calls.chain(drops).chain(faults).chain(glue).chain(traced).chain(held);
        let calls = calls.chain(tables);
        Arc::new(Callees(calls.filter(|&(callee, _)| seen.insert(callee)).collect()))
    }
}

/// What the vtables of the `dyn` values a body makes name.
fn vtable_callees(
    cx: &Cx<'_>,
    map: &DefMap,
    body: &TypedBody,
    staged: &dyn Fn(usize) -> bool,
) -> Vec<(Instance, Span)> {
    let mut out = Vec::new();
    for (at, expr) in body.exprs.iter().enumerate() {
        let ExprKind::Dyn(inner) = expr.kind else {
            continue;
        };
        let held = body.expr(inner).ty;
        if staged(at) || matches!(held, Ty::Dyn(..)) {
            continue;
        }
        if !matches!(held, Ty::Adt(def, _) if map.is_class(def))
            && let Some(cell) = map.std_item("mem", "dyn_cell")
        {
            out.push(((cell, TyList::new(&[held])), expr.span));
        }
        let mut tables = vec![expr.ty];
        let mut seen = FxHashSet::default();
        while let Some(own) = tables.pop() {
            if !seen.insert(own) {
                continue;
            }
            let table = vtable(cx, map, held, own);
            out.extend(table.functions().map(|f| (f, expr.span)));
            tables.extend(table.above);
        }
    }
    out
}

/// What the vtable entry of `method` calls.
fn entry_callees(cx: &Cx<'_>, map: &DefMap, method: Instance) -> Vec<(Instance, Span)> {
    let owner = map.def(method.0).and_then(|d| d.owner);
    if owner.is_some_and(|t| is_call(map, t))
        && let &[held, signature] = method.1.as_slice()
    {
        let Some((file, offset)) = declaration_site(cx, map, method.0) else {
            mote_base::ice!("a method without a declaration");
        };
        let at = Span::new(file, offset, offset);
        let out = function_entry_callees(cx, map, method.0, held, signature);
        return out.into_iter().map(|f| (f, at)).collect();
    }
    let body = instance_body(cx, method);
    let at = body.typed.expr(body.typed.root).span;
    let mut out = vec![(method, at)];
    let signature = item_signature(cx, method.0);
    let receiver = signature.as_fn().and_then(|sig| sig.receiver);
    if let Some((convention, held)) = receiver {
        let held = normalize_concrete(cx, held.substitute(method.1.as_slice()));
        let name = match convention {
            Convention::Read => "dyn_value",
            Convention::Var => "dyn_unshare",
            Convention::Move => "dyn_take",
        };
        if let Some(def) = map.std_item("mem", name) {
            out.push(((def, TyList::new(&[held])), at));
        }
    }
    out
}

/// What the vtable entry of `method` for a function calls.
fn function_entry_callees(
    cx: &Cx<'_>,
    map: &DefMap,
    method: DefId,
    held: Ty,
    signature: Ty,
) -> Vec<Instance> {
    let closure = callable::closure(held);
    let mutates = closure.is_some_and(|c| c.mutates);
    let name = map.def(method).map(|d| d.name.as_str());
    let mut std = vec![if mutates && name != Some("call") {
        ("dyn_unshare", held)
    } else {
        ("dyn_value", held)
    }];
    if name == Some("call_once") {
        std.push(("dyn_done", held));
    }
    let mut out = Vec::new();
    if let Some(closure) = closure {
        let def = callable::closure_def(cx, closure.around, closure.index);
        out.push((def, TyList::new(closure.args)));
        if mutates && closure.owning {
            std.push(("closure_isolate", held_type(map, closure.captures)));
        }
    }
    let (given, _) = parameters(signature);
    let (read, _) = parameters(held);
    for (&given, &(read, _)) in given.iter().zip(&read) {
        if discards(cx, map, given, read) {
            std.push(("dyn_discard", given.1));
        }
    }
    for (name, ty) in std {
        if let Some(def) = map.std_item("mem", name) {
            out.push((def, TyList::new(&[ty])));
        }
    }
    out
}

/// The functions that are part of the constant values a body uses.
fn constant_functions(
    cx: &Cx<'_>,
    map: &DefMap,
    key: Instance,
    body: &TypedBody,
    staged: &dyn Fn(usize) -> bool,
) -> Vec<(Instance, Span)> {
    let mut out = Vec::new();
    let mut add = |value: &Evaluated, span: Span| {
        let mut functions = Vec::new();
        if let Ok(value) = &value.0 {
            value.functions(&mut functions);
        }
        out.extend(functions.into_iter().map(|f| (f, span)));
    };
    let mut computed = false;
    for (at, expr) in body.exprs.iter().enumerate() {
        if staged(at) {
            computed = true;
            continue;
        }
        match expr.kind {
            ExprKind::Call {
                callee: Callee::Function(def, args),
                ..
            } if map.def(def).is_some_and(|d| d.kind == DefKind::Const) => {
                add(&const_value(cx, (def, args)), expr.span);
            }
            ExprKind::Construct {
                adt,
                variant,
                ref fields,
                base: None,
            } => {
                let Ty::Adt(_, args) = expr.ty else {
                    continue;
                };
                let Some(sig) = adt_instance(cx, (adt, args)) else {
                    continue;
                };
                let count = sig.variants[variant as usize].fields.len() as u32;
                for index in 0..count {
                    if !fields.iter().any(|&(given, _)| given == index) {
                        add(&default_value(cx, (adt, (args, index))), expr.span);
                    }
                }
            }
            _ => {}
        }
    }
    if computed {
        let at = body.expr(body.root).span;
        for (_, outcome) in &comptime_values(cx, key).0 {
            let mut functions = Vec::new();
            if let Ok(value) = outcome {
                value.functions(&mut functions);
            }
            out.extend(functions.into_iter().map(|f| (f, at)));
        }
    }
    out
}

/// What the code the compiler writes to register and trace objects calls.
fn tracing_callees(
    cx: &Cx<'_>,
    map: &DefMap,
    key: Instance,
    body: &TypedBody,
    at: Span,
) -> Vec<(Instance, Span)> {
    let none = TyList::EMPTY;
    let one = |ty| TyList::new(&[ty]);
    let of = |module, name, args| map.std_item(module, name).map(|def| ((def, args), at));
    let is = |name| map.std_item("mem", name) == Some(key.0);
    let mut out = Vec::new();
    for expr in &body.exprs {
        let class = matches!(expr.ty, Ty::Adt(def, _) if map.is_class(def));
        if class && matches!(expr.kind, ExprKind::Construct { .. }) {
            out.extend(of("mem", "note_object", one(expr.ty)));
        }
    }
    if is("class_drop") {
        out.extend(of("rt.leaks", "forget", none));
    }
    if map.std_item("rt.leaks", "reporter") == Some(key.0) {
        out.extend(of("rt.leaks", "report_glue", none));
    }
    if is("trace_of") {
        out.extend(of("mem", "class_trace", key.1));
    }
    let traced = key.1.as_slice().first().copied();
    let mut held = Vec::new();
    if let Some(ty) = traced {
        if is("class_trace") {
            out.extend(of("rt.leaks", "label", none));
            if let Ty::Adt(def, args) = ty
                && let Some(sig) = adt_instance(cx, (def, args))
            {
                let fields = sig.variants.iter().flat_map(|v| &v.fields);
                held.extend(fields.map(|f| normalize_concrete(cx, f.ty)));
            }
        } else if is("trace_value") {
            held.push(ty);
        }
    }
    let mut seen = FxHashSet::default();
    while let Some(ty) = held.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if matches!(ty, Ty::Dyn(..)) {
            out.extend(of("rt.leaks", "edge", none));
        }
        let Ty::Adt(def, args) = ty else {
            continue;
        };
        let element = args.as_slice().first().copied();
        if map.is_class(def) {
            out.extend(of("rt.leaks", "edge", none));
        } else if is_box(map, def) {
            out.extend(element.and_then(|e| of("mem", "box_trace", one(e))));
        } else if is_list(map, def) {
            out.extend(element.and_then(|e| of("list", "list_trace", one(e))));
        } else {
            // The elements of an array and the fields of a value.
            held.extend(map.array_def().filter(|&d| d == def).and(element));
            if let Some(sig) = adt_instance(cx, (def, args)) {
                let fields = sig.variants.iter().flat_map(|v| &v.fields);
                held.extend(fields.map(|f| normalize_concrete(cx, f.ty)));
            }
        }
    }
    out
}

query! {
    /// Whether an instance reaches no code that the program can put in: no
    /// call of a function value, and no `drop` of its own.
    pub struct ClosedInstance as fn closed_instance(cx, key: (DefId, TyList)) -> bool {
        let map = def_map(cx, ());
        let mut seen: FxHashSet<Instance> = [key].into_iter().collect();
        let mut waiting = vec![key];
        while let Some(at) = waiting.pop() {
            cx.check_cancelled();
            if opens(cx, &map, at) {
                return false;
            }
            for &(callee, _) in &instance_callees(cx, at).0 {
                if seen.insert(callee) {
                    waiting.push(callee);
                }
            }
            // What is too large to search is not taken to be closed.
            if seen.len() > MAX_SEARCH {
                return false;
            }
        }
        true
    }
}

/// Whether the body of an instance itself runs code that was put in.
fn opens(cx: &Cx<'_>, map: &DefMap, instance: Instance) -> bool {
    let Some(data) = map.def(instance.0) else {
        return false;
    };
    let own = !map.is_std(data.module);
    if own && data.name.as_str() == "drop" {
        return true;
    }
    // The walks of the runtime call what the compiler wrote.
    let runtime = [("rt.object", "dispose"), ("rt.alloc", "obtain")]
        .iter()
        .filter_map(|&(module, name)| map.def(map.std_item(module, name)?))
        .any(|known| known.module == data.module);
    if runtime {
        return false;
    }
    let typed = &instance_body(cx, instance).typed;
    let dispatched = |kind: &ExprKind| match *kind {
        ExprKind::Call {
            callee: Callee::Function(def, args),
            ..
        } => is_virtual(cx, map, def, args),
        _ => false,
    };
    if typed.exprs.iter().any(|e| dispatched(&e.kind)) {
        return true;
    }
    if !typed
        .exprs
        .iter()
        .any(|e| matches!(e.kind, ExprKind::CallValue { .. }))
    {
        return false;
    }
    // `std` calls what it made itself unless the program handed it a function.
    own || typed
        .params
        .iter()
        .map(|&p| typed.local(p).ty)
        .chain(instance.1.as_slice().iter().copied())
        .any(|ty| hands_over(map, ty))
}

/// Whether a value of `ty` can be a function of the program.
fn hands_over(map: &DefMap, ty: Ty) -> bool {
    match ty {
        Ty::Fn(..) => true,
        Ty::Closure(def, args) => {
            map.def(def).is_some_and(|d| !map.is_std(d.module))
                // Its signature is one of its arguments.
                || args
                    .as_slice()
                    .iter()
                    .any(|&a| !matches!(a, Ty::Fn(..)) && hands_over(map, a))
        }
        Ty::Adt(_, args) => args
            .as_slice()
            .iter()
            .any(|&a| mote_base::stack_guard(|| hands_over(map, a))),
        _ => false,
    }
}

/// One function on the way from a root, and how far its calls are walked.
struct Frame {
    instance: Instance,
    callees: Arc<Callees>,
    next: usize,
}

impl Frame {
    fn new(cx: &Cx<'_>, instance: Instance) -> Frame {
        Frame {
            instance,
            callees: instance_callees(cx, instance),
            next: 0,
        }
    }
}

query! {
    /// Every instance to compile, in the order they are first called.
    pub struct MonoSet as fn mono_set(cx, key: ()) -> Arc<Instances> {
        let () = key;
        let map = def_map(cx, ());
        let roots: Vec<Instance> = map
            .defs
            .iter()
            // Those of `std` are compiled when something calls them.
            .filter(|d| d.kind == DefKind::Function && !map.is_std(d.module))
            .filter(|d| generics_of(cx, d.def).params.is_empty())
            .map(|d| (d.def, TyList::EMPTY))
            .collect();
        // A function that only compile time code can run has no code of its
        // own.
        let roots: Vec<Instance> = roots
            .into_iter()
            .filter(|&root| main_function(&map) == Some(root.0) || !compile_only(cx, &map, root))
            .collect();
        let mut roots: Vec<Instance> = roots;
        // A `main` that returns a `Result` also needs what reports it.
        if let Some(main) = main_function(&map)
            && let MainForm::Reports { finish, error } = main_form(cx, main)
        {
            roots.push((finish, TyList::new(&[error])));
        }
        if main_function(&map).is_some()
            && let Some(report) = leak_report(cx)
        {
            roots.push((report, TyList::EMPTY));
        }
        if build_config(cx).test {
            roots.extend(test_roots(cx, &map));
        }
        let mut seen: FxHashSet<Instance> = roots.iter().copied().collect();
        let mut found = roots.clone();
        for root in roots {
            let mut stack = vec![Frame::new(cx, root)];
            // The frames of the stack that have type arguments.
            let mut depth = u32::from(!root.1.is_empty());
            while let Some(frame) = stack.last_mut() {
                cx.check_cancelled();
                let Some(&(callee, _)) = frame.callees.0.get(frame.next) else {
                    depth -= u32::from(!frame.instance.1.is_empty());
                    stack.pop();
                    continue;
                };
                frame.next += 1;
                if !seen.insert(callee) {
                    continue;
                }
                let generic = !callee.1.is_empty();
                if generic
                    && (depth >= cx.limits().instantiation_depth
                        || callee.1.size() > MAX_ARGUMENT_SIZE)
                {
                    report(cx, &map, &stack, callee);
                    return Arc::new(Instances(found));
                }
                depth += u32::from(generic);
                found.push(callee);
                stack.push(Frame::new(cx, callee));
            }
        }
        check_type_ids(cx, &map, &found);
        Arc::new(Instances(found))
    }
}

/// What the start of a test build calls besides the tests; a test of a wrong
/// signature is reported.
fn test_roots(cx: &Cx<'_>, map: &DefMap) -> Vec<Instance> {
    let std = |name| map.std_item("test", name);
    let mut roots: Vec<Instance> = ["begin", "end", "summary"]
        .into_iter()
        .filter_map(std)
        .map(|def| (def, TyList::EMPTY))
        .collect();
    for test in test_functions(cx) {
        let plain = map.def(test).is_some_and(|d| d.owner.is_none())
            && generics_of(cx, test).params.is_empty();
        match main_form(cx, test) {
            MainForm::Unit if plain => {}
            MainForm::Reports { error, .. } if plain => {
                roots.extend(std("returned_ok").map(|def| (def, TyList::new(&[error]))));
            }
            _ => {
                let Some((file, offset)) = declaration_site(cx, map, test) else {
                    continue;
                };
                let diag = Diag::error(Code::E8780, "this function cannot be a test")
                    .primary(Span::new(file, offset, offset), "declared `@test` here")
                    .rule(
                        "A test takes no parameters and gives nothing or a \
                         `Result<Null, E>` of an error.",
                    )
                    .help("write `@test fn name()`");
                cx.diags(|sink| {
                    diag.emit(sink);
                });
            }
        }
    }
    roots
}

/// Reports two types of the program that one type word stands for.
fn check_type_ids(cx: &Cx<'_>, map: &DefMap, instances: &[Instance]) {
    // What destroys a cell or an object, and what names a type, has its type
    // as the only argument.
    let naming: FxHashSet<DefId> = ["type_word", "box_destroy", "class_destroy"]
        .iter()
        .filter_map(|name| map.std_item("mem", name))
        .collect();
    let named = instances
        .iter()
        .filter(|(def, _)| naming.contains(def))
        .filter_map(|(_, args)| args.as_slice().first())
        .map(|&ty| {
            let name = type_name(map, ty);
            (type_id(map, ty), name)
        });
    let Some((first, second)) = collision(named) else {
        return;
    };
    let site = main_function(map).and_then(|main| declaration_site(cx, map, main));
    let Some((file, offset)) = site else {
        return;
    };
    let diag = Diag::error(
        Code::E7300,
        format!("`{first}` and `{second}` have the same type id"),
    )
    .primary(Span::new(file, offset, offset), "in this program")
    .rule("Each type of a program has its own id.")
    .help("rename one of the types");
    cx.diags(|sink| {
        diag.emit(sink);
    });
}

/// Two different names that come with the same word.
fn collision(named: impl Iterator<Item = (u64, String)>) -> Option<(String, String)> {
    let mut seen: FxHashMap<u64, String> = FxHashMap::default();
    for (word, name) in named {
        match seen.get(&word) {
            Some(other) if *other != name => return Some((other.clone(), name)),
            Some(_) => {}
            None => {
                seen.insert(word, name);
            }
        }
    }
    None
}

/// Gives each error in the body of an instance the calls that instantiate it,
/// outermost first, in place of the note naming its type arguments.
pub fn note_instantiations(cx: &Cx<'_>, report: &mut Report) {
    let named = |note: &Note| note.text.starts_with("in the instance with ");
    if !report.diagnostics.iter().any(|d| d.notes.iter().any(named)) {
        return;
    }
    let map = def_map(cx, ());
    let (instances, callers) = every_call(cx, &map);
    for diag in &mut report.diagnostics {
        let holds = |&&instance: &&Instance| {
            !instance.1.is_empty()
                && diag.notes.iter().any(named)
                && instance_body(cx, instance).diags.iter().any(|found| {
                    found.code == diag.code
                        && found.primary.span == diag.primary.span
                        && found.message == diag.message
                })
        };
        let Some(&(mut at)) = instances.iter().find(holds) else {
            continue;
        };
        let mut chain = Vec::new();
        while let Some(&(caller, span)) = callers.get(&at) {
            let params = &generics_of(cx, at.0).params;
            let given: Vec<String> = params
                .iter()
                .zip(at.1.as_slice())
                .map(|(param, &ty)| format!("{} = {}", param.name.as_str(), type_name(&map, ty)))
                .collect();
            chain.push(ChainStep {
                span: placed(cx, &map, caller, span),
                text: format!("instantiated here with `{}`", given.join(", ")),
            });
            at = caller;
        }
        if chain.is_empty() {
            continue;
        }
        chain.reverse();
        chain.append(&mut diag.chain);
        diag.chain = chain;
        diag.notes.retain(|note| !named(note));
    }
}

/// The instances reached by any call, those only compile time runs included,
/// and the call that first reaches each one with type arguments.
fn every_call(cx: &Cx<'_>, map: &DefMap) -> (Vec<Instance>, FxHashMap<Instance, (Instance, Span)>) {
    let mut found: Vec<Instance> = map
        .defs
        .iter()
        .filter(|d| matches!(d.kind, DefKind::Function | DefKind::Const))
        .filter(|d| !map.is_std(d.module) && generics_of(cx, d.def).params.is_empty())
        .map(|d| (d.def, TyList::EMPTY))
        .collect();
    let mut seen: FxHashSet<Instance> = found.iter().copied().collect();
    let mut callers = FxHashMap::default();
    // Breadth first, so that each caller is nearer a root than what it calls.
    let mut next = 0;
    while next < found.len().min(MAX_SEARCH) {
        cx.check_cancelled();
        let caller = found[next];
        next += 1;
        // The body a closure is written in names what the closure calls.
        if callable::enclosing(cx, caller.0).is_some() {
            continue;
        }
        for expr in &instance_body(cx, caller).typed.exprs {
            let ExprKind::Call {
                callee: Callee::Function(def, args),
                ..
            } = expr.kind
            else {
                continue;
            };
            let callee = (def, args);
            if args.size() <= MAX_ARGUMENT_SIZE && seen.insert(callee) {
                found.push(callee);
                if !args.is_empty() {
                    callers.insert(callee, (caller, expr.span));
                }
            }
        }
    }
    (found, callers)
}

/// A span of the body of `instance`, at its place in the file.
fn placed(cx: &Cx<'_>, map: &DefMap, instance: Instance, span: Span) -> Span {
    let Some((_, offset)) = declaration_site(cx, map, instance.0) else {
        mote_base::ice!("a function that calls has no declaration");
    };
    Span::new(span.file, span.lo() + offset, span.hi() + offset)
}

/// Reports a chain of instances that passes a limit, at its first call.
fn report(cx: &Cx<'_>, map: &DefMap, stack: &[Frame], callee: Instance) {
    // Where the call a frame is walking is written.
    let call = |frame: &Frame| -> Span {
        let (_, span) = frame.callees.0[frame.next - 1];
        placed(cx, map, frame.instance, span)
    };
    let Some(first) = stack.first() else {
        mote_base::ice!("an instantiation chain without a root");
    };
    let grows = stack.iter().any(|frame| frame.instance.0 == callee.0);
    let mut diag = if grows {
        let name = map.def(callee.0).map_or("?", |d| d.name.as_str());
        Diag::error(Code::E3021, format!("instantiating `{name}` does not end"))
            .primary(call(first), "this call starts the chain")
            .rule("A generic function does not call itself with growing type arguments.")
            .help("recurse with the same type arguments")
    } else {
        cx.limits().instantiation_error(call(first))
    };
    // The calls that show how the arguments change.
    for pair in stack.windows(2).skip(1).take(3) {
        let called = instance_name(cx, map, pair[1].instance.0, pair[1].instance.1);
        diag = diag.chain_step(call(&pair[0]), format!("then `{called}` is called"));
    }
    cx.diags(|sink| {
        diag.emit(sink);
    });
}

/// Whether an instance reaches an operation that only compile time has.
fn compile_only(cx: &Cx<'_>, map: &DefMap, root: Instance) -> bool {
    let mut seen = FxHashSet::default();
    let mut open = vec![root];
    while let Some(instance) = open.pop() {
        cx.check_cancelled();
        if !seen.insert(instance) {
            continue;
        }
        // Instances that grow without end are reported by the walk that
        // compiles them.
        if seen.len() > MAX_SEARCH || instance.1.size() > MAX_ARGUMENT_SIZE {
            return false;
        }
        let body = instance_body(cx, instance);
        // Operations inside `comptime` run in any function.
        if !only_computed_uses(map, &body.typed) {
            return true;
        }
        open.extend(
            instance_callees(cx, instance)
                .0
                .iter()
                .map(|&(callee, _)| callee),
        );
    }
    false
}

/// Whether every operation a body names is in code that only compile time
/// runs.
fn only_computed_uses(map: &DefMap, body: &TypedBody) -> bool {
    body.exprs.iter().enumerate().all(|(at, expr)| {
        let at = at as u32;
        !matches!(expr.kind, ExprKind::Call { callee: Callee::Function(def, _), .. }
            if compile_op(map, def).is_some())
            || body.staged.iter().any(|&(from, to)| from <= at && at < to)
    })
}

#[cfg(test)]
mod tests {
    use super::collision;

    #[test]
    fn a_word_that_two_names_share_is_a_collision() {
        let named = |list: &[(u64, &str)]| {
            let list = list.iter().map(|&(w, n)| (w, n.to_string()));
            collision(list.collect::<Vec<_>>().into_iter())
        };
        assert_eq!(named(&[(1, "A"), (2, "B"), (1, "A")]), None);
        assert_eq!(named(&[(1, "A"), (1, "B")]), Some(("A".into(), "B".into())));
    }
}
