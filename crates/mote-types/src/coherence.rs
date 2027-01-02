//! What holds for the traits and conformances of the whole package: overlap,
//! the members of each conformance and the bounds that signatures name.

use mote_base::{Code, Diag, Span, Symbol};
use mote_db::Cx;
use mote_syntax::ast::{self, AstNode, HasBody};

use crate::constcode::{has_no_value, no_value};
use crate::copy::{declared_move_only, declared_unsafe, is_move_only, refused_arguments};
use crate::defs::{DefData, DefMap, Entity};
use crate::generics::{default_at, generics_of, mentions};
use crate::infer::{InferTable, VarKind};
use crate::lang::Lang;
use crate::lower::TypeScope;
use crate::report::{error, node_span, refusal, unsupported, warning};
use crate::sig::{FnSig, declaration, emit_all, item_signature, name_span};
use crate::solve::{Solver, holds};
use crate::traits::{
    Conformance, Predicate, assoc_info, conformance, elaborate, implementation, impls_of,
    predicates_of, requires, segment_name, supertrait_cycle,
};
use crate::ty::{DefId, DefKind, Ty, TyList};

/// Reports what is wrong with traits, conformances and the bounds of items.
///
/// The declarations of `std` are the same in every package and are left to
/// [`check_std`]; overlap is between any two conformances.
pub(crate) fn check(cx: &Cx<'_>, map: &DefMap) {
    let mut diags = Vec::new();
    declarations(cx, map, false, &mut diags);
    overlaps(cx, map, &mut diags);
    emit_all(cx, diags);
}

/// Reports what is wrong with the declarations of `std`.
pub(crate) fn check_std(cx: &Cx<'_>, map: &DefMap) {
    let mut diags = Vec::new();
    declarations(cx, map, true, &mut diags);
    emit_all(cx, diags);
}

fn declarations(cx: &Cx<'_>, map: &DefMap, std: bool, diags: &mut Vec<Diag>) {
    for data in map.defs.iter().filter(|d| map.is_std(d.module) == std) {
        alias_bounds(cx, map, data, diags);
        if !matches!(data.kind, DefKind::Function | DefKind::Extend) {
            constraints(cx, map, data, diags);
        }
        // A default is checked whether or not an argument is ever omitted.
        for at in 0..generics_of(cx, data.def).params.len() {
            default_at(cx, data.def, at);
        }
        match data.kind {
            DefKind::Trait => trait_item(cx, map, data, diags),
            DefKind::Extend => members(cx, map, data, diags),
            DefKind::Function => signature(cx, map, data, diags),
            DefKind::Struct | DefKind::Class | DefKind::Enum => fields(cx, map, data, diags),
            DefKind::Alias
            | DefKind::Const
            | DefKind::AssocType
            | DefKind::Module
            | DefKind::Closure
            | DefKind::Entry => {}
        }
        if matches!(
            data.kind,
            DefKind::Function | DefKind::Struct | DefKind::Class | DefKind::Enum | DefKind::Extend
        ) {
            vacuous(cx, map, data, diags);
        }
    }
}

fn trait_item(cx: &Cx<'_>, map: &DefMap, data: &DefData, diags: &mut Vec<Diag>) {
    if starts_cycle(cx, map, data.def)
        && let Some(span) = name_span(cx, map, data.def)
    {
        diags.push(error(
            Code::E3070,
            span,
            format!("`{}` is its own supertrait", data.name),
            "A trait cannot require itself.",
            "remove one of the supertraits",
        ));
    }
}

/// E3010: a type alias is written only with arguments that meet its bounds.
fn alias_bounds(cx: &Cx<'_>, map: &DefMap, data: &DefData, diags: &mut Vec<Diag>) {
    let Some((file, node)) = declaration(cx, map, data.def) else {
        return;
    };
    // The members of a block are definitions of their own.
    let holds_members = matches!(data.kind, DefKind::Trait | DefKind::Extend);
    let paths = node.descendants().filter(|n| {
        !holds_members
            || !n
                .ancestors()
                .any(|outer| ast::FnItem::cast(outer).is_some())
    });
    for path in paths.filter_map(ast::PathType::cast) {
        let segments: Vec<Symbol> = path
            .segments()
            .filter_map(|s| segment_name(file, &s))
            .collect();
        let Some(Ok(Entity::Def(alias))) = (!segments.is_empty()).then(|| {
            map.resolve(data.module, &segments, &mut |_| {})
                .map(|binding| binding.entity)
        }) else {
            continue;
        };
        // Those of a block are bounds on the type before the name.
        if map
            .def(alias)
            .is_none_or(|d| d.kind != DefKind::Alias || d.owner.is_some())
        {
            continue;
        }
        let bounds = predicates_of(cx, alias);
        if bounds.list.is_empty() {
            continue;
        }
        let generics = generics_of(cx, data.def);
        let (mut used, mut unused) = (Vec::new(), Vec::new());
        let mut scope = TypeScope {
            cx,
            map,
            module: data.module,
            file,
            context: Some(data.def),
            owner: Some(data.def),
            self_ty: generics.self_ty,
            params: &generics.params,
            used: &mut used,
            // What is wrong with the path itself is reported where it is read.
            diags: &mut unused,
            projecting: 0,
        };
        let written = path.segments().last().and_then(|s| s.generic_args());
        let mut args: Vec<Ty> = written
            .iter()
            .flat_map(|list| list.args())
            .map(|a| scope.argument(&a))
            .collect();
        let params = &generics_of(cx, alias).params;
        if args.len() > params.len() {
            continue;
        }
        for (at, param) in params.iter().enumerate().skip(args.len()) {
            if param.default.is_none() {
                break;
            }
            args.push(default_at(cx, alias, at).substitute(&args));
        }
        if args.len() < params.len() {
            continue;
        }
        let env = elaborate(cx, &predicates_of(cx, data.def).list);
        let span = node_span(file, path.syntax());
        for bound in &bounds.list {
            if !holds(cx, &env, &bound.substitute(&args)) {
                diags.push(error(
                    Code::E3010,
                    span,
                    "the arguments do not meet the bounds of the type alias",
                    "A type is named only at arguments that meet its bounds.",
                    "add the bound or use another type",
                ));
                break;
            }
        }
    }
}

/// Whether a trait is the first declared of a cycle of supertraits.
fn starts_cycle(cx: &Cx<'_>, map: &DefMap, trait_: DefId) -> bool {
    if !supertrait_cycle(cx, trait_) {
        return false;
    }
    let earlier = map.defs.iter().take_while(|d| d.def != trait_);
    !earlier
        .filter(|d| d.kind == DefKind::Trait)
        .any(|d| requires(cx, trait_, d.def) && requires(cx, d.def, trait_))
}

/// Where the header of a conformance names its trait.
fn header_span(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Option<Span> {
    if let Some(derived) = map.body_derive(def) {
        return Some(derived.at);
    }
    let (file, node) = declaration(cx, map, def)?;
    let written = ast::ExtendItem::cast(node)?.trait_type()?;
    Some(node_span(file, written.syntax()))
}

/// E3051: no two conformances of a trait fit the same types.
fn overlaps(cx: &Cx<'_>, map: &DefMap, diags: &mut Vec<Diag>) {
    for data in &map.defs {
        if data.kind != DefKind::Trait {
            continue;
        }
        let blocks = impls_of(cx, data.def);
        for (at, &later) in blocks.0.iter().enumerate() {
            let first = blocks.0[..at].iter().find(|&&first| {
                unify(cx, first, later) && !apart_by_next(cx, map, data.def, first, later)
            });
            let Some(&first) = first else {
                continue;
            };
            let (Some(span), Some(other)) =
                (header_span(cx, map, later), header_span(cx, map, first))
            else {
                continue;
            };
            diags.push(
                error(
                    Code::E3051,
                    span,
                    format!("two `extend` blocks give `{}` to the same type", data.name),
                    "A type has one conformance to a trait, whatever the bounds say.",
                    "remove one of the blocks",
                )
                .secondary(other, "the other block"),
            );
        }
    }
}

/// Whether one block is the `IntoIter` of every `Iter` and the other covers
/// types with no `Iter` block.
fn apart_by_next(cx: &Cx<'_>, map: &DefMap, trait_: DefId, a: DefId, b: DefId) -> bool {
    if map.lang.get(&Lang::IntoIter) != Some(&trait_) {
        return false;
    }
    let (Some(x), Some(y)) = (conformance(cx, a), conformance(cx, b)) else {
        return false;
    };
    let other = match (x.self_ty(), y.self_ty()) {
        (Ty::Param(_), ty) | (ty, Ty::Param(_)) if !matches!(ty, Ty::Param(_)) => {
            if matches!(x.self_ty(), Ty::Param(_)) {
                b
            } else {
                a
            }
        }
        _ => return false,
    };
    let Some(&iter) = map.lang.get(&Lang::Iter) else {
        return false;
    };
    let blocks = impls_of(cx, iter);
    !blocks
        .0
        .iter()
        .any(|&block| self_types_unify(cx, block, other))
}

/// Whether some type is the implementing type of both conformances.
fn self_types_unify(cx: &Cx<'_>, a: DefId, b: DefId) -> bool {
    let (Some(x), Some(y)) = (conformance(cx, a), conformance(cx, b)) else {
        return false;
    };
    let mut table = InferTable::new(u32::MAX);
    let mut open = |def: DefId, ty: Ty| {
        let count = generics_of(cx, def).params.len();
        let vars: Vec<Ty> = (0..count).map(|_| table.fresh(VarKind::Any)).collect();
        ty.substitute(&vars)
    };
    let (x, y) = (open(a, x.self_ty()), open(b, y.self_ty()));
    table.unify(x, y)
}

/// Whether some types are covered by both conformances.
fn unify(cx: &Cx<'_>, a: DefId, b: DefId) -> bool {
    let (Some(x), Some(y)) = (conformance(cx, a), conformance(cx, b)) else {
        return false;
    };
    let mut table = InferTable::new(u32::MAX);
    let mut open = |def: DefId, args: TyList| {
        let count = generics_of(cx, def).params.len();
        let vars: Vec<Ty> = (0..count).map(|_| table.fresh(VarKind::Any)).collect();
        args.substitute(&vars)
    };
    let (x, y) = (open(a, x.args), open(b, y.args));
    let pairs = x.as_slice().iter().zip(y.as_slice());
    pairs.fold(true, |same, (&x, &y)| same && table.unify(x, y))
}

/// E3030, E3033, E3041, E3042, E3046 and the bounds of associated types.
fn members(cx: &Cx<'_>, map: &DefMap, block: &DefData, diags: &mut Vec<Diag>) {
    let Some(header) = conformance(cx, block.def) else {
        return;
    };
    let (Some(trait_), Some(span)) = (map.def(header.trait_), header_span(cx, map, block.def))
    else {
        return;
    };
    crate::markers::check_block(cx, map, block, &header, span, diags);
    let needs = declared_unsafe(cx, header.trait_);
    // A derive writes no `unsafe`; only markers of `std` are derived so.
    let derived = map.body_derive(block.def).is_some();
    if !derived && needs != declared_unsafe(cx, block.def) {
        diags.push(if needs {
            error(
                Code::E4203,
                span,
                format!("`{}` is an `unsafe trait`", trait_.name),
                "A conformance to an `unsafe trait` is written `unsafe extend`.",
                "write `unsafe` in front",
            )
        } else {
            crate::report::misplaced_unsafe(span)
        });
    }
    let generics = generics_of(cx, block.def);
    for (at, param) in generics.params.iter().enumerate() {
        let used = header.args.as_slice().iter();
        if !used.clone().any(|&ty| mentions(ty, at as u32)) {
            diags.push(error(
                Code::E3046,
                span,
                format!("the parameter `{}` is not part of the header", param.name),
                "Every parameter of a conformance is part of its type or trait.",
                "use the parameter or remove it",
            ));
        }
    }

    if map.lang_of(header.trait_) == Some(Lang::Drop)
        && !matches!(header.self_ty(), Ty::Adt(def, _) if map.is_class(def) || declared_move_only(cx, def))
    {
        diags.push(error(
            Code::E3082,
            span,
            "`Drop` is on a type that is copied",
            "Only a class or a `@move_only` type has `Drop`; a copy would drop twice.",
            "add `@move_only` to the type",
        ));
    }
    // A walk over places gives each `MutRef` once, alone or in a tuple.
    let is_place =
        |ty| matches!(ty, Ty::Adt(def, _) if map.std_item("list", "MutRef") == Some(def));
    let of_place = |ty| match ty {
        Ty::Adt(def, elements) if map.is_tuple(def) => elements
            .as_slice()
            .iter()
            .all(|&e| is_place(e) || !is_move_only(cx, map, &generics.params, e)),
        _ => is_place(ty),
    };
    if header
        .types
        .iter()
        .any(|&(_, ty)| !of_place(ty) && is_move_only(cx, map, &generics.params, ty))
    {
        diags.push(error(
            Code::E3010,
            span,
            "an associated type is a type that is moved",
            "The type a conformance gives an associated type is copied.",
            "name a type that is copied",
        ));
    }

    let mut missing = Vec::new();
    for &(name, required) in &trait_.methods {
        // A `@derivable` body stands only in a derived block.
        let given = has_body(cx, map, required)
            && (crate::derive::takes_bodies(cx, map, block.def)
                || !is_derivable(cx, map, required));
        if implementation(map, block.def, name).is_none() && !given {
            missing.push(format!("fn {name}"));
        }
    }
    for &(name, assoc) in &trait_.assoc {
        let kind = map.def(assoc).map(|d| d.kind);
        if implementation(map, block.def, name).is_some() {
            continue;
        }
        if kind == Some(DefKind::Const) && !has_body(cx, map, assoc) {
            missing.push(format!("const {name}"));
        } else if kind == Some(DefKind::AssocType) && assoc_info(cx, assoc).default.is_none() {
            diags.push(error(
                Code::E3033,
                span,
                format!("the associated type `{name}` is not given"),
                "A conformance names each associated type that has no default.",
                format!("add `type {name} = ..`"),
            ));
        }
    }
    if !missing.is_empty() {
        diags.push(error(
            Code::E3041,
            span,
            format!("this block lacks `{}`", missing.join("`, `")),
            "A conformance has every member of the trait that has no default.",
            "add them",
        ));
    }

    let fills = trait_.methods.iter().any(|&(name, required)| {
        implementation(map, block.def, name).is_none() && is_derivable(cx, map, required)
    });
    let written = map.body_derive(block.def).is_none();
    if written
        && fills
        && crate::derive::takes_bodies(cx, map, block.def)
        && let Some(&self_ty) = header.args.as_slice().first()
        && let Some(reason) = cannot_fill(cx, map, block, self_ty)
    {
        diags.push(error(
            Code::E3110,
            span,
            format!("`{}` cannot be derived here: {reason}", trait_.name),
            "A derived method sees every field of its type.",
            "write the methods, or derive where the type is declared",
        ));
    }

    if written && fills && crate::derive::takes_bodies(cx, map, block.def) {
        let args = header.args.as_slice();
        if let Some(diag) = crate::derive::refused_block(cx, map, block.def, args, span) {
            diags.push(diag);
        }
    }

    let own = block.methods.iter().chain(&block.assoc);
    for &(name, member) in own {
        let declared = trait_
            .methods
            .iter()
            .chain(&trait_.assoc)
            .find(|(n, _)| *n == name)
            .and_then(|&(_, def)| map.def(def));
        let kind = map.def(member).map(|d| d.kind);
        match declared {
            Some(declared) if Some(declared.kind) == kind => {
                if declared.kind != DefKind::AssocType {
                    compare(cx, map, block, &header, declared.def, member, diags);
                }
            }
            _ => {
                if let Some(span) = name_span(cx, map, member) {
                    diags.push(error(
                        Code::E3042,
                        span,
                        format!("`{}` has no such member `{name}`", trait_.name),
                        "A conformance holds only members of its trait.",
                        "move it to an `extend` block without a trait",
                    ));
                }
            }
        }
    }
    requirements(cx, map, block, &header, span, diags);
}

/// The supertraits and associated type bounds a conformance has to meet.
fn requirements(
    cx: &Cx<'_>,
    map: &DefMap,
    block: &DefData,
    header: &Conformance,
    span: Span,
    diags: &mut Vec<Diag>,
) {
    let env = elaborate(cx, &predicates_of(cx, block.def).list);
    let ty = shown(map, cx, block.def, header.self_ty());
    for above in &predicates_of(cx, header.trait_).list {
        let goal = above.substitute(header.args.as_slice());
        if !holds(cx, &env, &goal) {
            let needed = map.def(goal.trait_).map_or("?", |d| d.name.as_str());
            diags.push(error(
                Code::E3030,
                span,
                format!("`{ty}` does not implement the supertrait `{needed}`"),
                "A type with a trait also has its supertraits.",
                format!("write `extend {ty}: {needed}`"),
            ));
        }
    }
    for &(assoc, written) in &header.types {
        let projection = Ty::Proj(assoc, header.args);
        let mut solver = Solver::new(cx, &env);
        let mut table = InferTable::new(u32::MAX);
        solver.normalize(&mut table, projection);
        let name = map.def(assoc).map_or("?", |d| d.name.as_str());
        if solver.cycled {
            diags.push(error(
                Code::E3013,
                span,
                format!("the associated type `{name}` is defined by itself"),
                "An associated type ends in a type.",
                "name a type that does not lead back here",
            ));
            continue;
        }
        for bound in &assoc_info(cx, assoc).bounds {
            let goal = bound.substitute(header.args.as_slice());
            if !holds(cx, &env, &goal) {
                let needed = map.def(goal.trait_).map_or("?", |d| d.name.as_str());
                let written = shown(map, cx, block.def, written);
                diags.push(error(
                    Code::E3010,
                    span,
                    format!("`{written}` does not implement `{needed}`"),
                    "An associated type meets the bounds its trait declares for it.",
                    format!("give `{name}` a type that implements `{needed}`"),
                ));
            }
        }
    }
}

/// A type as a message names it inside the item `def`.
pub(crate) fn shown(map: &DefMap, cx: &Cx<'_>, def: DefId, ty: Ty) -> String {
    let name_of = |def: DefId| map.def(def).map_or("?", |d| d.name.as_str());
    match ty {
        Ty::Closure(..) => "a closure".into(),
        Ty::Dyn(..) => crate::generics::type_name(map, ty),
        Ty::Param(at) => generics_of(cx, def)
            .params
            .get(at as usize)
            .map_or_else(|| "?".into(), |p| p.name.to_string()),
        Ty::Adt(adt, args) => {
            let inner: Vec<String> = args
                .as_slice()
                .iter()
                .map(|&t| mote_base::stack_guard(|| shown(map, cx, def, t)))
                .collect();
            if inner.is_empty() {
                name_of(adt).to_string()
            } else {
                format!("{}<{}>", name_of(adt), inner.join(", "))
            }
        }
        Ty::Proj(assoc, args) => {
            let subject = args.as_slice().first().copied().unwrap_or(Ty::Error);
            let subject = mote_base::stack_guard(|| shown(map, cx, def, subject));
            format!("{subject}.{}", name_of(assoc))
        }
        other => other.builtin_name().unwrap_or("?").to_string(),
    }
}

/// Whether a member of a trait is provided.
fn has_body(cx: &Cx<'_>, map: &DefMap, def: DefId) -> bool {
    let Some((_, node)) = declaration(cx, map, def) else {
        return false;
    };
    ast::FnItem::cast(node.clone()).is_some_and(|f| f.body().is_some())
        || ast::AssocConst::cast(node).is_some_and(|c| c.value().is_some())
}

/// Why `@derive extend` cannot give `@derivable` bodies to `self_ty`.
fn cannot_fill(cx: &Cx<'_>, map: &DefMap, block: &DefData, self_ty: Ty) -> Option<String> {
    let def = match self_ty {
        Ty::Adt(def, _) => def,
        Ty::Param(_) => return Some("the block names no type".to_string()),
        _ => return None,
    };
    let home = map.def(def)?.module;
    let signature = crate::sig::item_signature(cx, def);
    let mut fields = signature.as_adt()?.variants.iter().flat_map(|v| &v.fields);
    let hidden = fields.find(|f| !map.visible(f.vis, home, block.module))?;
    Some(format!("the field `{}` is not visible", hidden.name))
}

fn is_derivable(cx: &Cx<'_>, map: &DefMap, def: DefId) -> bool {
    declaration(cx, map, def).is_some_and(|(_, node)| crate::derive::marked_derivable(&node))
}

/// The declaration of a function up to its body.
fn header_text(cx: &Cx<'_>, map: &DefMap, def: DefId) -> String {
    let Some((_, node)) = declaration(cx, map, def) else {
        return String::new();
    };
    let mut text = node.text();
    if let Some(body) = ast::FnItem::cast(node.clone()).and_then(|f| f.body()) {
        let end = body.syntax().text_range().start - node.text_range().start;
        text.truncate(end as usize);
    }
    let code = text
        .lines()
        .filter(|line| !line.trim_start().starts_with("//"));
    let words: Vec<&str> = code.flat_map(str::split_whitespace).collect();
    words.join(" ")
}

/// E3043: a member has the signature the trait declares for it.
fn compare(
    cx: &Cx<'_>,
    map: &DefMap,
    block: &DefData,
    header: &Conformance,
    declared: DefId,
    member: DefId,
    diags: &mut Vec<Diag>,
) {
    let (theirs, mine) = (item_signature(cx, declared), item_signature(cx, member));
    let (Some(expected), Some(found)) = (theirs.as_fn(), mine.as_fn()) else {
        return;
    };
    let trait_count = theirs.generics.inherited;
    let block_count = mine.generics.inherited;
    let own = theirs.generics.params.len().saturating_sub(trait_count);
    let mut args = header.args.as_slice().to_vec();
    args.extend((0..own as u32).map(|at| Ty::Param(block_count as u32 + at)));

    let env = elaborate(cx, &predicates_of(cx, member).list);
    let normal = |ty: Ty| {
        let mut table = InferTable::new(u32::MAX);
        let found = Solver::new(cx, &env).normalize(&mut table, ty);
        table.zonk(found)
    };
    let same = |a: Ty, b: Ty| normal(a.substitute(&args)) == normal(b);

    let outer = 1 + predicates_of(cx, header.trait_).list.len();
    let bounds = |list: &[Predicate]| -> Vec<(DefId, TyList)> {
        let mut found: Vec<(DefId, TyList)> = list.iter().map(|p| (p.trait_, p.args)).collect();
        found.sort_unstable_by_key(|&(t, a)| (t.index(), format!("{a:?}")));
        found
    };
    let asked: Vec<Predicate> = predicates_of(cx, declared)
        .list
        .iter()
        .skip(outer)
        .map(|p| p.substitute(&args))
        .collect();
    let written = predicates_of(cx, member);
    let inherited = predicates_of(cx, block.def).list.len();

    let receivers = |sig: &FnSig| sig.receiver.map(|(convention, _)| convention);
    let problem = if mine.generics.params.len() - block_count != own {
        Some("the number of type parameters")
    } else if expected.is_unsafe != found.is_unsafe {
        Some("`unsafe`")
    } else if receivers(expected) != receivers(found) {
        Some("the receiver")
    } else if expected.params.len() != found.params.len() {
        Some("the number of parameters")
    } else if found.params.iter().any(|p| p.has_default) {
        Some("a default, which only the trait declares")
    } else if (expected.params.iter().zip(&found.params)).any(|(a, b)| a.name != b.name) {
        Some("a parameter name")
    } else if (expected.params.iter().zip(&found.params)).any(|(a, b)| a.convention != b.convention)
    {
        Some("a parameter convention")
    } else if (expected.params.iter().zip(&found.params)).any(|(a, b)| !same(a.ty, b.ty)) {
        Some("a parameter type")
    } else if !same(expected.ret, found.ret) {
        Some("the return type")
    } else if bounds(&asked) != bounds(written.list.get(inherited..).unwrap_or(&[])) {
        Some("the bounds")
    } else {
        None
    };
    if let Some(problem) = problem
        && let Some(span) = name_span(cx, map, member)
    {
        let mut diag = error(
            Code::E3043,
            span,
            format!("this differs from the trait in {problem}"),
            "A member of a conformance has the signature the trait declares.",
            format!("write `{}`", header_text(cx, map, declared)),
        )
        .note(format!("here: `{}`", header_text(cx, map, member)));
        if let Some(at) = name_span(cx, map, declared) {
            diag = diag.secondary(at, "declared here");
        }
        diags.push(diag);
    }
}

/// The bounds the types of a signature ask for.
struct WellFormed<'a, 'db> {
    cx: &'a Cx<'db>,
    map: &'a DefMap,
    def: DefId,
    env: Vec<Predicate>,
}

impl WellFormed<'_, '_> {
    fn check(&self, ty: Ty, span: Span, diags: &mut Vec<Diag>) {
        if has_no_value(self.cx, ty) {
            let name = shown(self.map, self.cx, self.def, ty);
            diags.push(no_value(&format!("`{name}`"), span));
            return;
        }
        let Some(list) = ty.arguments() else {
            return;
        };
        if let Ty::Adt(def, args) = ty {
            let params = &generics_of(self.cx, self.def).params;
            if let Some((param, moved)) = refused_arguments(self.cx, self.map, params, def, args) {
                let moved = shown(self.map, self.cx, self.def, moved);
                diags.push(refusal(param, &moved, span));
                return;
            }
        }
        for &inner in list.as_slice() {
            mote_base::stack_guard(|| self.check(inner, span, diags));
        }
        let (asked, code): (Vec<Predicate>, Code) = match ty {
            Ty::Adt(def, args) => {
                let predicates = predicates_of(self.cx, def);
                let list = predicates.list.iter();
                (
                    list.map(|p| p.substitute(args.as_slice())).collect(),
                    Code::E3010,
                )
            }
            Ty::Proj(assoc, args) => {
                let owner = self.map.def(assoc).and_then(|d| d.owner);
                let goal = owner.map(|trait_| Predicate {
                    trait_,
                    args,
                    bindings: Vec::new(),
                    shape: None,
                });
                (goal.into_iter().collect(), Code::E3120)
            }
            _ => return,
        };
        for goal in asked {
            if holds(self.cx, &self.env, &goal) {
                continue;
            }
            let subject = shown(self.map, self.cx, self.def, goal.self_ty());
            let needed = self.map.def(goal.trait_).map_or("?", |d| d.name.as_str());
            diags.push(error(
                code,
                span,
                format!("`{subject}` does not implement `{needed}`"),
                "A type is named only at arguments that meet its bounds.",
                "add the bound or use another type",
            ));
        }
    }
}

fn well_formed<'a, 'db>(cx: &'a Cx<'db>, map: &'a DefMap, def: DefId) -> WellFormed<'a, 'db> {
    WellFormed {
        cx,
        map,
        def,
        env: elaborate(cx, &predicates_of(cx, def).list),
    }
}

fn signature(cx: &Cx<'_>, map: &DefMap, data: &DefData, diags: &mut Vec<Diag>) {
    let item = item_signature(cx, data.def);
    let Some(signature) = item.as_fn() else {
        return;
    };
    let Some((file, node)) = declaration(cx, map, data.def) else {
        return;
    };
    let Some(function) = ast::FnItem::cast(node) else {
        return;
    };
    let wf = well_formed(cx, map, data.def);
    let written = function.params().into_iter().flat_map(|l| l.params());
    for (param, sig) in written.zip(&signature.params) {
        wf.check(sig.ty, node_span(file, param.syntax()), diags);
    }
    if let Some(ret) = function.ret_type() {
        wf.check(signature.ret, node_span(file, ret.syntax()), diags);
    }
}

fn fields(cx: &Cx<'_>, map: &DefMap, data: &DefData, diags: &mut Vec<Diag>) {
    let item = item_signature(cx, data.def);
    let (Some(adt), Some(span)) = (item.as_adt(), name_span(cx, map, data.def)) else {
        return;
    };
    let wf = well_formed(cx, map, data.def);
    for field in adt.variants.iter().flat_map(|v| &v.fields) {
        wf.check(field.ty, span, diags);
    }
}

/// W3001: a bound on types without parameters that does not hold.
fn vacuous(cx: &Cx<'_>, map: &DefMap, data: &DefData, diags: &mut Vec<Diag>) {
    // The bounds of an enclosing block or trait are reported there.
    let outer = data
        .owner
        .map_or(0, |owner| predicates_of(cx, owner).list.len());
    let predicates = predicates_of(cx, data.def);
    for goal in predicates.list.iter().skip(outer) {
        let generic = (0..generics_of(cx, data.def).params.len() as u32)
            .any(|at| goal.args.as_slice().iter().any(|&t| mentions(t, at)));
        let projects = goal.args.has_projections();
        if generic || projects || holds(cx, &[], goal) {
            continue;
        }
        let Some(span) = name_span(cx, map, data.def).or_else(|| header_span(cx, map, data.def))
        else {
            continue;
        };
        let subject = shown(map, cx, data.def, goal.self_ty());
        let needed: Symbol = map
            .def(goal.trait_)
            .map_or_else(|| mote_base::intern("?"), |d| d.name);
        diags.push(warning(
            Code::W3001,
            span,
            format!("`{subject}` never implements `{needed}`"),
            "An item with a bound that cannot hold is never used.",
            "remove the bound",
        ));
    }
}

/// Refuses a `where` condition on const parameters, which only a function has.
fn constraints(cx: &Cx<'_>, map: &DefMap, data: &DefData, diags: &mut Vec<Diag>) {
    let Some((file, node)) = declaration(cx, map, data.def) else {
        return;
    };
    let clauses = node.children().filter_map(ast::WhereClause::cast);
    for value in clauses.flat_map(|c| c.predicates().filter_map(|p| p.value())) {
        diags.push(unsupported(
            node_span(file, value.syntax()),
            "a `where` condition outside a function",
        ));
    }
}
