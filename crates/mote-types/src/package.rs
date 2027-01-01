//! Checks that look at the whole package: types that hold themselves, names
//! shared by fields and methods, and imports nothing uses.

use mote_base::{Code, FileId, Span, Symbol};
use mote_base::{FxHashMap, FxHashSet};
use mote_db::syntax::ast_node;
use mote_db::{Cx, query};
use mote_syntax::ast::{self, AstNode};

use crate::collect::{alias_of, name_ref};
use crate::defs::{DefMap, Entity, Vis, def_map};
use crate::generics::{Site, Written, generics_of, headers_unify, projected_default};
use crate::report::{error, warning};
use crate::sig::{alias_type, emit_all, item_signature, name_span};
use crate::traits::{conformance, predicates_of};
use crate::ty::{DefId, DefKind, Ty};
use crate::typecheck::{field_defaults, typecheck_body};

/// Which parameters each struct and enum holds directly in its values.
type Holds = FxHashMap<DefId, FxHashSet<u32>>;

/// Adds the structs, enums and parameters a value of `ty` holds directly.
fn holds_of(ty: Ty, holds: &Holds, defs: &mut Vec<DefId>, params: &mut FxHashSet<u32>) {
    match ty {
        Ty::Param(at) => {
            params.insert(at);
        }
        Ty::Adt(def, args) => {
            defs.push(def);
            for (at, &arg) in args.as_slice().iter().enumerate() {
                if holds.get(&def).is_some_and(|h| h.contains(&(at as u32))) {
                    mote_base::stack_guard(|| holds_of(arg, holds, defs, params));
                }
            }
        }
        _ => {}
    }
}

/// The structs, enums and parameters a value of `def` holds directly.
fn held(cx: &Cx<'_>, def: DefId, holds: &Holds) -> (Vec<DefId>, FxHashSet<u32>) {
    // An array holds its elements and declares no field.
    if def_map(cx, ()).array_def() == Some(def) {
        return (Vec::new(), [0].into_iter().collect());
    }
    let signature = item_signature(cx, def);
    let (mut defs, mut params) = (Vec::new(), FxHashSet::default());
    if let Some(adt) = signature.as_adt() {
        for field in adt.variants.iter().flat_map(|v| &v.fields) {
            let ty = crate::solve::normalize_concrete(cx, field.ty);
            holds_of(ty, holds, &mut defs, &mut params);
        }
    }
    (defs, params)
}

/// The parameters held by every struct and enum, grown until nothing changes.
fn held_params(cx: &Cx<'_>, map: &DefMap) -> Holds {
    let mut holds = Holds::default();
    loop {
        let mut changed = false;
        for data in &map.defs {
            if !matches!(data.kind, DefKind::Struct | DefKind::Class | DefKind::Enum) {
                continue;
            }
            let (_, params) = held(cx, data.def, &holds);
            let known = holds.entry(data.def).or_default();
            if params.len() > known.len() {
                *known = params;
                changed = true;
            }
        }
        if !changed {
            return holds;
        }
    }
}

/// E2017: each cycle is reported at the first of its types.
fn recursive_types(cx: &Cx<'_>, map: &DefMap) {
    let holds = held_params(cx, map);
    for (at, data) in map.defs.iter().enumerate() {
        if !matches!(data.kind, DefKind::Struct | DefKind::Enum) {
            continue;
        }
        let mut pending = held(cx, data.def, &holds).0;
        let mut seen = FxHashSet::default();
        let mut cycle = false;
        while let Some(next) = pending.pop() {
            if next == data.def {
                cycle = true;
                break;
            }
            // A cycle through an earlier type was reported there.
            let later = map.index.get(&next).is_some_and(|&i| i as usize > at);
            if later && !map.is_class(next) && seen.insert(next) {
                pending.extend(held(cx, next, &holds).0);
            }
        }
        if let Some(span) = name_span(cx, map, data.def).filter(|_| cycle) {
            let diag = error(
                Code::E2017,
                span,
                format!("`{}` holds itself and would have no size", data.name),
                "A value holds its fields directly.",
                "break the cycle, for example with an index into a collection",
            );
            cx.diags(|sink| {
                diag.emit(sink);
            });
        }
    }
}

/// E1003: functions of one name on one type extend different instances.
fn overlapping_methods(cx: &Cx<'_>, map: &DefMap) {
    for data in &map.defs {
        let mut named: FxHashMap<Symbol, Vec<DefId>> = FxHashMap::default();
        for &(name, method) in &data.methods {
            let earlier = named.entry(name).or_default();
            let clashes = !earlier.is_empty() && {
                let later = generics_of(cx, method);
                earlier
                    .iter()
                    .any(|&other| headers_unify(&generics_of(cx, other), &later))
            };
            earlier.push(method);
            if clashes && let Some(span) = name_span(cx, map, method) {
                let diag = error(
                    Code::E1003,
                    span,
                    format!("`{name}` is declared twice for one type"),
                    "`extend` blocks share a function name only for different instances.",
                    "rename one of the two",
                );
                cx.diags(|sink| {
                    diag.emit(sink);
                });
            }
        }
    }
}

/// E2555: `value.name` must mean one thing.
fn shared_names(cx: &Cx<'_>, map: &DefMap) {
    for data in &map.defs {
        if !matches!(data.kind, DefKind::Struct | DefKind::Class) || data.methods.is_empty() {
            continue;
        }
        let signature = item_signature(cx, data.def);
        let Some(adt) = signature.as_adt() else {
            continue;
        };
        for &(name, method) in &data.methods {
            let field = adt.variants.iter().flat_map(|v| &v.fields);
            if !field.into_iter().any(|f| f.name == name) {
                continue;
            }
            if let Some(span) = name_span(cx, map, method) {
                let diag = error(
                    Code::E2555,
                    span,
                    format!("`{name}` is both a field and a method of `{}`", data.name),
                    "A field and a method of one type have different names.",
                    "rename one of the two",
                );
                cx.diags(|sink| {
                    diag.emit(sink);
                });
            }
        }
    }
}

/// Reports what is wrong in the headers of the `extend` blocks and gives the
/// imports their types go through.
fn extend_headers(cx: &Cx<'_>, map: &DefMap) -> Vec<u32> {
    let (mut imports, mut diags) = (Vec::new(), Vec::new());
    for &(module, ast) in &map.extends {
        let Some(item) = ast_node(cx, ast).and_then(ast::ExtendItem::cast) else {
            continue;
        };
        let around = map.modules[module].of.map(|of| generics_of(cx, of));
        let outer = around.map_or_else(Vec::new, |g| g.params.clone());
        Site {
            cx,
            map,
            module,
            file: map.modules[module].file,
            imports: &mut imports,
            diags: &mut diags,
            def: None,
            trait_member: false,
        }
        .extend_header(&item, outer);
    }
    emit_all(cx, diags);
    imports
}

/// The span of the name that the `wanted`th leaf of an import binds, counted
/// as the resolver counts them.
fn leaf_span(
    file: FileId,
    tree: &ast::ImportTree,
    prefix: Option<Span>,
    wanted: u32,
    leaf: &mut u32,
) -> Option<Span> {
    let last = tree
        .path()
        .and_then(|p| p.segments().filter_map(|s| name_ref(file, &s)).last())
        .map(|(_, span): (Symbol, Span)| span)
        .or(prefix);
    match tree.list() {
        Some(list) => list.trees().find_map(|inner| {
            mote_base::stack_guard(|| leaf_span(file, &inner, last, wanted, leaf))
        }),
        None => {
            let span = last?;
            if *leaf == wanted {
                return Some(alias_of(file, tree).map_or(span, |(_, s)| s));
            }
            *leaf += 1;
            None
        }
    }
}

/// W1002: a private import that no path goes through.
fn unused_imports(cx: &Cx<'_>, map: &DefMap, extends: Vec<u32>) {
    let mut used: FxHashSet<u32> = map.used.iter().copied().collect();
    // The imports of `std` are not reported, so its bodies are not read.
    for data in map.defs.iter().filter(|d| !map.is_std(d.module)) {
        for (at, param) in generics_of(cx, data.def).params.iter().enumerate() {
            if param.default == Some(Written::Associated) {
                used.extend(projected_default(cx, (data.def, at as u32)).imports);
            }
        }
        match data.kind {
            DefKind::Alias => used.extend(alias_type(cx, data.def).imports),
            DefKind::Struct | DefKind::Class | DefKind::Enum => {
                used.extend(&item_signature(cx, data.def).imports);
                used.extend(&field_defaults(cx, data.def).imports);
            }
            DefKind::Function | DefKind::Const => {
                used.extend(&item_signature(cx, data.def).imports);
                used.extend(&typecheck_body(cx, data.def).imports);
            }
            DefKind::Trait => used.extend(&predicates_of(cx, data.def).imports),
            DefKind::Extend => {
                used.extend(&predicates_of(cx, data.def).imports);
                if let Some(header) = conformance(cx, data.def) {
                    used.extend(&header.imports);
                }
            }
            DefKind::Module | DefKind::AssocType | DefKind::Closure | DefKind::Entry => {}
        }
        if matches!(data.kind, DefKind::Struct | DefKind::Class | DefKind::Enum) {
            used.extend(&predicates_of(cx, data.def).imports);
        }
    }
    used.extend(extends);
    for (at, import) in map.imports.iter().enumerate() {
        if map.is_std(import.module) {
            continue;
        }
        let at = at as u32;
        let module = &map.modules[import.module];
        let bound = module
            .names
            .get(&import.name)
            .filter(|b| b.import == Some(at));
        // An `as _` import binds no name.
        let checked = map.unnamed.iter().any(|&(.., import)| import == at)
            || bound.is_some_and(|b| !matches!(b.entity, Entity::Error | Entity::Unsupported));
        if !checked || import.vis != Vis::Private || used.contains(&at) {
            continue;
        }
        let span = ast_node(cx, import.ast)
            .and_then(ast::ImportItem::cast)
            .and_then(|item| item.tree())
            .and_then(|tree| leaf_span(module.file, &tree, None, import.leaf, &mut 0));
        if let Some(span) = span {
            let diag = warning(
                Code::W1002,
                span,
                format!("the import `{}` is not used", import.name),
                "An import is there to be used.",
                "remove it",
            );
            cx.diags(|sink| diag.emit_warning(sink));
        }
    }
}

query! {
    /// The checks over the declarations of `std`.
    pub struct StdChecks as fn std_checks(cx, key: ()) -> () {
        let () = key;
        crate::coherence::check_std(cx, &def_map(cx, ()));
    }
}

query! {
    /// The checks over every declaration and body together.
    pub struct PackageChecks as fn package_checks(cx, key: ()) -> () {
        let () = key;
        let map = def_map(cx, ());
        recursive_types(cx, &map);
        shared_names(cx, &map);
        overlapping_methods(cx, &map);
        crate::check::unsafety::missing_safety_docs(cx, &map);
        crate::derive::check_fields(cx);
        crate::coherence::check(cx, &map);
        let imports = extend_headers(cx, &map);
        unused_imports(cx, &map, imports);
    }
}
