//! Traits, the bounds of items and the conformances that `extend` blocks
//! declare.

use std::sync::Arc;

use mote_base::FxHashSet;
use mote_base::{Code, Diag, FileId, StableHash, StableHasher, Symbol};
use mote_db::{Cx, Participant, query};
use mote_syntax::SyntaxNode;
use mote_syntax::ast::{self, *};

use crate::collect::{name_of, name_ref};
use crate::defs::{DefData, DefMap, Entity, PathError, def_map};
use crate::generics::{generics_of, item_around};
use crate::lang::Lang;
use crate::lower::TypeScope;
use crate::report::{error, first_token, node_span, unsupported};
use crate::sig::{declaration, emit_all};
use crate::ty::{DefId, DefKind, Ty, TyList};

/// The requirement that a type implements a trait.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Predicate {
    pub trait_: DefId,
    /// The implementing type, then the arguments of the trait.
    pub args: TyList,
    /// The associated types that are fixed, as `Item = Int`.
    pub bindings: Vec<(DefId, Ty)>,
    /// The parameter conventions of a callable trait, where a bound or a
    /// call says them.
    pub shape: Option<u64>,
}

impl Predicate {
    pub fn new(trait_: DefId, args: &[Ty]) -> Predicate {
        Predicate {
            trait_,
            args: TyList::new(args),
            bindings: Vec::new(),
            shape: None,
        }
    }

    pub fn self_ty(&self) -> Ty {
        self.args.as_slice().first().copied().unwrap_or(Ty::Error)
    }

    pub fn substitute(&self, args: &[Ty]) -> Predicate {
        let bindings = self.bindings.iter();
        Predicate {
            trait_: self.trait_,
            args: self.args.substitute(args),
            bindings: bindings.map(|&(a, t)| (a, t.substitute(args))).collect(),
            shape: self.shape,
        }
    }
}

impl StableHash for Predicate {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u32(self.trait_.index());
        self.args.stable_hash(hasher);
        hasher.write_u64(self.bindings.len() as u64);
        for (assoc, ty) in &self.bindings {
            hasher.write_u32(assoc.index());
            ty.stable_hash(hasher);
        }
        hasher.write_u8(u8::from(self.shape.is_some()));
        hasher.write_u64(self.shape.unwrap_or(0));
    }
}

/// The bounds of an item, those of the block or trait around it first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Predicates {
    pub list: Vec<Predicate>,
    /// The imports the written bounds went through.
    pub imports: Vec<u32>,
}

impl StableHash for Predicates {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.list.len() as u64);
        self.list.iter().for_each(|p| p.stable_hash(hasher));
        self.imports.stable_hash(hasher);
    }
}

/// A bound as written, with what it bounds.
pub(crate) enum Subject {
    /// A parameter named where it is declared.
    Param(Symbol),
    /// The left side of a `where` predicate.
    Written(ast::Type),
}

/// The bounds that name a trait and those written as a function type.
pub(crate) type WrittenBounds = (
    Vec<(Subject, ast::Bound)>,
    Vec<(Subject, ast::CallableBound)>,
);

/// The bounds written on the parameters and in the `where` clause of a node:
/// those that name a trait and those written as a function type.
pub(crate) fn written_bounds(file: FileId, node: &SyntaxNode) -> WrittenBounds {
    let mut bounds = Vec::new();
    let mut callables = Vec::new();
    let mut add = |subject: &dyn Fn() -> Option<Subject>, list: Option<ast::BoundList>| {
        if let Some(list) = list {
            for callable in list.callables() {
                if let Some(subject) = subject() {
                    callables.push((subject, callable));
                }
            }
            for bound in list.bounds() {
                if let Some(subject) = subject() {
                    bounds.push((subject, bound));
                }
            }
        }
    };
    for child in node.children() {
        if let Some(list) = ast::GenericParamList::cast(child.clone()) {
            for param in list.params() {
                let name = name_of(file, &param).map(|(name, _)| name);
                add(&|| name.map(Subject::Param), param.bounds());
            }
        } else if let Some(clause) = ast::WhereClause::cast(child) {
            for predicate in clause.predicates() {
                let ty = predicate.ty();
                add(&|| ty.clone().map(Subject::Written), predicate.bounds());
            }
        }
    }
    (bounds, callables)
}

/// The parameters whose values `node` may be given moved: those it bounds by
/// `?Copyable` or as a `move fn`.
pub(crate) fn moved_parameters(file: FileId, node: &SyntaxNode) -> Vec<Symbol> {
    let (bounds, callables) = written_bounds(file, node);
    let named = |subject: Subject| match subject {
        Subject::Param(name) => Some(name),
        Subject::Written(ast::Type::PathType(path)) => {
            path.segments().last().and_then(|s| segment_name(file, &s))
        }
        Subject::Written(_) => None,
    };
    let moved = |(subject, bound): (Subject, ast::Bound)| {
        let asks = first_token(bound.syntax()).is_some_and(|t| t.text() == "?");
        let name = bound.ty()?.segments().last();
        let name = name.and_then(|s| segment_name(file, &s))?;
        if !asks || name.as_str() != "Copyable" {
            return None;
        }
        named(subject)
    };
    let once = |(subject, bound): (Subject, ast::CallableBound)| {
        bound.move_token().and_then(|_| named(subject))
    };
    let asked = bounds.into_iter().filter_map(moved);
    asked
        .chain(callables.into_iter().filter_map(once))
        .collect()
}

/// The nodes whose bounds are in scope in a definition: the block or trait
/// around it, then its own.
pub(crate) fn scopes_of(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Vec<(DefId, SyntaxNode)> {
    let mut found = Vec::new();
    if let Some((_, node)) = declaration(cx, map, def) {
        let outer = std::iter::successors(node.parent(), SyntaxNode::parent)
            .find(|n| ast::ExtendItem::cast(n.clone()).is_some() || is_trait(n));
        if let Some(outer) = outer {
            let owner = map.def(def).and_then(|d| d.owner).unwrap_or(def);
            found.push((owner, outer));
        }
        found.push((def, node));
    }
    found
}

fn is_trait(node: &SyntaxNode) -> bool {
    ast::TraitItem::cast(node.clone()).is_some()
}

fn compute_predicates(cx: &Cx<'_>, def: DefId) -> Predicates {
    let map = def_map(cx, ());
    let Some(data) = map.def(def) else {
        return Predicates::default();
    };
    let Some((file, node)) = declaration(cx, &map, def) else {
        return Predicates::default();
    };
    let generics = generics_of(cx, def);
    let mut list = Vec::new();
    let mut imports = Vec::new();
    let mut diags = Vec::new();

    // A local definition has the bounds of the parameters it takes on. A member
    // of a block or trait has them from its owner.
    let from_owner = data
        .owner
        .and_then(|o| map.def(o))
        .is_some_and(|o| matches!(o.kind, DefKind::Trait | DefKind::Extend));
    if generics.outer > 0
        && !from_owner
        && let Some(around) = item_around(cx, &map, def)
    {
        let around = predicates_of(cx, around);
        // `Self` of a trait moves the parameters up by one.
        let by = generics.outer_at as u32;
        let moved: Vec<Ty> = (0..generics.outer as u32)
            .map(|at| Ty::Param(at + by))
            .collect();
        list.extend(around.list.iter().map(|p| p.substitute(&moved)));
        imports.extend(&around.imports);
    }
    let outer = scopes_of(cx, &map, def);
    let outer = outer
        .iter()
        .find(|(_, n)| *n != node && data.owner.is_some());
    let owner = data.owner.and_then(|o| map.def(o));
    match (owner.map(|o| (o.def, o.kind)), outer) {
        (Some((owner, DefKind::Trait)), _) => {
            let trait_generics = generics_of(cx, owner);
            let args: Vec<Ty> = (0..trait_generics.params.len() as u32)
                .map(Ty::Param)
                .collect();
            list.push(Predicate::new(owner, &args));
            list.extend(predicates_of(cx, owner).list.iter().cloned());
        }
        (Some((owner, DefKind::Extend)), _) => {
            list.extend(predicates_of(cx, owner).list.iter().cloned());
        }
        // An inherent block has no definition of its own, so its header is
        // read with each of its functions and reported once elsewhere.
        (_, Some((_, block))) => {
            let mut unused = Vec::new();
            let mut scope = TypeScope {
                cx,
                map: &map,
                module: data.module,
                file,
                context: Some(def),
                owner: Some(def),
                self_ty: generics.self_ty,
                params: &generics.params[..generics.inherited],
                used: &mut imports,
                diags: &mut unused,
                projecting: 0,
            };
            scope.bounds(block, &mut list);
        }
        _ => {}
    }
    let mut scope = TypeScope {
        cx,
        map: &map,
        module: data.module,
        file,
        context: Some(def),
        owner: Some(def),
        self_ty: generics.self_ty,
        params: &generics.params,
        used: &mut imports,
        diags: &mut diags,
        projecting: 0,
    };
    if data.kind == DefKind::Trait {
        scope.supertraits(&node, &mut list);
    }
    scope.bounds(&node, &mut list);
    emit_all(cx, diags);
    // A derive also bounds each parameter that a field names.
    if let Some(derived) = map.body_derive(def)
        && let Some(trait_) = derived.body
    {
        let params = &generics_of(cx, derived.of).params;
        let types = field_parameters(cx, derived.of).into_iter();
        for at in types.filter(|&at| params[at as usize].constant.is_none()) {
            if let Some(args) = derived_arguments(cx, trait_, Ty::Param(at)) {
                list.push(Predicate::new(trait_, &args));
            }
        }
    }
    imports.sort_unstable();
    imports.dedup();
    Predicates { list, imports }
}

/// The parameters of a struct or enum that the types of its fields name.
fn field_parameters(cx: &Cx<'_>, def: DefId) -> Vec<u32> {
    fn named(ty: Ty, found: &mut Vec<u32>) {
        if let Ty::Param(at) = ty
            && !found.contains(&at)
        {
            found.push(at);
        }
        for &inner in ty.arguments().iter().flat_map(|list| list.as_slice()) {
            named(inner, found);
        }
    }
    let mut found = Vec::new();
    if let crate::sig::SigKind::Adt(adt) = &crate::sig::item_signature(cx, def).kind {
        let fields = adt.variants.iter().flat_map(|v| &v.fields);
        fields.for_each(|f| named(f.ty, &mut found));
    }
    found.sort_unstable();
    found
}

/// The arguments of a derived conformance of `trait_` to `self_ty`: the other
/// parameters of the trait take their defaults. `None` if one has none.
pub(crate) fn derived_arguments(cx: &Cx<'_>, trait_: DefId, self_ty: Ty) -> Option<Vec<Ty>> {
    let mut args = vec![self_ty];
    for param in generics_of(cx, trait_).params.iter().skip(1) {
        let Some(crate::generics::Written::Type(default)) = param.default else {
            return None;
        };
        args.push(default.substitute(&args));
    }
    Some(args)
}

/// The header of a block that a derive adds from `@derivable` bodies.
fn derived_conformance(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Option<Conformance> {
    let derived = map.body_derive(def)?;
    let trait_ = derived.body?;
    let self_ty = generics_of(cx, def).self_ty?;
    let args = derived_arguments(cx, trait_, self_ty)?;
    let declared = map.def(trait_).map_or(&[][..], |d| &d.assoc);
    let types = declared
        .iter()
        .filter_map(|&(_, assoc)| {
            let default = assoc_info(cx, assoc).default?;
            Some((assoc, default.substitute(&args)))
        })
        .collect();
    Some(Conformance {
        trait_,
        args: TyList::new(&args),
        types,
        imports: Vec::new(),
    })
}

fn predicate_cycle(_: &Cx<'_>, _: DefId, _: &[Participant]) -> Arc<Predicates> {
    Arc::default()
}

query! {
    /// The bounds in scope in an item.
    pub struct PredicatesOf as fn predicates_of(cx, def: DefId) -> Arc<Predicates>,
    recover = predicate_cycle
    {
        Arc::new(compute_predicates(cx, def))
    }
}

/// `predicate` and the supertraits it brings, each once.
pub fn elaborate(cx: &Cx<'_>, predicates: &[Predicate]) -> Vec<Predicate> {
    let mut found: Vec<Predicate> = Vec::new();
    let mut seen = FxHashSet::default();
    let mut pending: Vec<Predicate> = predicates.iter().rev().cloned().collect();
    while let Some(predicate) = pending.pop() {
        if !seen.insert((predicate.trait_, predicate.args)) {
            // A later mention may fix more associated types.
            if let Some(known) = found
                .iter_mut()
                .find(|p| p.trait_ == predicate.trait_ && p.args == predicate.args)
            {
                known.bindings.extend(predicate.bindings);
                known.shape = known.shape.or(predicate.shape);
            }
            continue;
        }
        for above in &predicates_of(cx, predicate.trait_).list {
            // A bound on `Self` is a supertrait.
            if above.self_ty() == Ty::Param(0) {
                let mut above = above.substitute(predicate.args.as_slice());
                // What the bound fixes of a supertrait is passed up to it.
                let inherited = predicate
                    .bindings
                    .iter()
                    .filter(|&&(assoc, _)| owner(cx, assoc) != Some(predicate.trait_));
                above.bindings.extend(inherited.copied());
                above.shape = above.shape.or(predicate.shape);
                if above.args.size() < crate::infer::MAX_TYPE_SIZE {
                    pending.push(above);
                }
            }
        }
        found.push(predicate);
    }
    for predicate in &mut found {
        let of = Some(predicate.trait_);
        predicate
            .bindings
            .retain(|&(assoc, _)| owner(cx, assoc) == of);
    }
    found
}

/// The trait that declares an associated type.
fn owner(cx: &Cx<'_>, assoc: DefId) -> Option<DefId> {
    def_map(cx, ()).def(assoc)?.owner
}

/// Whether a trait is one of its own supertraits.
pub fn supertrait_cycle(cx: &Cx<'_>, trait_: DefId) -> bool {
    requires(cx, trait_, trait_)
}

/// Whether `above_it` is a direct or indirect supertrait of `trait_`.
pub fn requires(cx: &Cx<'_>, trait_: DefId, above_it: DefId) -> bool {
    let above = |of: DefId| -> Vec<DefId> {
        let predicates = predicates_of(cx, of);
        let supers = predicates
            .list
            .iter()
            .filter(|p| p.self_ty() == Ty::Param(0));
        supers.map(|p| p.trait_).collect()
    };
    let mut seen = FxHashSet::default();
    let mut pending = above(trait_);
    while let Some(next) = pending.pop() {
        if next == above_it {
            return true;
        }
        if seen.insert(next) {
            pending.extend(above(next));
        }
    }
    false
}

/// The associated type or constant, or the function, a trait declares.
pub fn trait_member(map: &DefMap, trait_: DefId, name: Symbol) -> Option<&DefData> {
    let data = map.def(trait_)?;
    let mut members = data.methods.iter().chain(&data.assoc);
    let &(_, def) = members.find(|(n, _)| *n == name)?;
    map.def(def)
}

/// What a trait says about one of its associated types.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AssocInfo {
    /// Bounds on the type itself, a projection of the trait's parameters.
    pub bounds: Vec<Predicate>,
    pub default: Option<Ty>,
}

impl StableHash for AssocInfo {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.bounds.len() as u64);
        self.bounds.iter().for_each(|p| p.stable_hash(hasher));
        self.default.stable_hash(hasher);
    }
}

fn assoc_cycle(_: &Cx<'_>, _: DefId, _: &[Participant]) -> Arc<AssocInfo> {
    Arc::default()
}

query! {
    /// The bounds and default of an associated type of a trait.
    pub struct AssocInfoOf as fn assoc_info(cx, def: DefId) -> Arc<AssocInfo>,
    recover = assoc_cycle
    {
        let map = def_map(cx, ());
        let mut info = AssocInfo::default();
        let (Some(data), Some((file, node))) = (map.def(def), declaration(cx, &map, def)) else {
            return Arc::new(info);
        };
        let (Some(trait_), Some(item)) = (data.owner, ast::AssocType::cast(node)) else {
            return Arc::new(info);
        };
        let generics = generics_of(cx, trait_);
        let (mut imports, mut diags) = (Vec::new(), Vec::new());
        let mut scope = TypeScope {
            cx,
            map: &map,
            module: data.module,
            file,
            context: Some(trait_),
            owner: Some(trait_),
            self_ty: generics.self_ty,
            params: &generics.params,
            used: &mut imports,
            diags: &mut diags,
            projecting: 0,
        };
        let args: Vec<Ty> = (0..generics.params.len() as u32).map(Ty::Param).collect();
        let this = Ty::Proj(def, TyList::new(&args));
        for bound in item.bounds().into_iter().flat_map(|l| l.bounds()) {
            scope.bound(this, &bound, &mut info.bounds);
        }
        info.default = item.ty().map(|written| scope.lower(&written));
        emit_all(cx, diags);
        Arc::new(info)
    }
}

/// What an `extend` block that names a trait declares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conformance {
    pub trait_: DefId,
    /// The implementing type, then the arguments of the trait.
    pub args: TyList,
    /// The associated types of the trait, written or defaulted.
    pub types: Vec<(DefId, Ty)>,
    pub imports: Vec<u32>,
}

impl Conformance {
    pub fn self_ty(&self) -> Ty {
        self.args.as_slice().first().copied().unwrap_or(Ty::Error)
    }
}

impl StableHash for Conformance {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u32(self.trait_.index());
        self.args.stable_hash(hasher);
        hasher.write_u64(self.types.len() as u64);
        for (assoc, ty) in &self.types {
            hasher.write_u32(assoc.index());
            ty.stable_hash(hasher);
        }
        self.imports.stable_hash(hasher);
    }
}

fn mentions_error(ty: Ty) -> bool {
    ty == Ty::Error
        || ty.arguments().is_some_and(|list| {
            list.as_slice()
                .iter()
                .any(|&t| mote_base::stack_guard(|| mentions_error(t)))
        })
}

/// Traits of `std` that only the compiler gives to a type.
const BY_HAND_NEVER: [&str; 5] = ["Copyable", "Send", "Call", "CallMut", "CallOnce"];

/// Reports a conformance to a trait of `std`, and says whether it is one.
fn std_trait(
    map: &DefMap,
    module: usize,
    file: FileId,
    self_ty: Ty,
    written: &ast::PathType,
) -> Option<Diag> {
    let segments: Vec<Symbol> = written
        .segments()
        .filter_map(|s| segment_name(file, &s))
        .collect();
    let name = *segments.last()?;
    let found = map.resolve(module, &segments, &mut |_| {});
    let by_hand_never = BY_HAND_NEVER.contains(&name.as_str());
    let called = matches!(&found, Ok(binding) if matches!(
        binding.entity,
        Entity::Def(def) if matches!(
            map.lang_of(def),
            Some(Lang::Call | Lang::CallMut | Lang::CallOnce)
        )
    ));
    let std = match found {
        Ok(binding) => binding.entity == Entity::Unsupported,
        Err((_, problem)) => matches!(problem, PathError::Unsupported),
    };
    if !std && !called {
        return None;
    }
    let span = node_span(file, written.syntax());
    Some(if by_hand_never {
        error(
            Code::E3052,
            span,
            format!("`{name}` cannot be implemented by hand"),
            "The compiler decides which types have this trait.",
            "remove the block",
        )
    } else if !matches!(self_ty, Ty::Adt(..)) {
        error(
            Code::E3050,
            span,
            format!("neither `{name}` nor the type is declared in this package"),
            "A conformance is written where the trait or the type is declared.",
            "wrap the type in a struct of this package",
        )
    } else {
        unsupported(span, &format!("`{name}`, which is part of `std`"))
    })
}

/// Reports a conformance written where neither the trait nor the type is
/// declared.
fn orphan(
    map: &DefMap,
    module: usize,
    file: FileId,
    written: &ast::PathType,
    self_ty: Ty,
    trait_: DefId,
) -> Option<Diag> {
    let in_std = |def| map.def(def).is_some_and(|d| map.is_std(d.module));
    let own_type = matches!(self_ty, Ty::Adt(def, _) if !in_std(def));
    if map.is_std(module) || !in_std(trait_) || own_type {
        return None;
    }
    let name = map.def(trait_)?.name;
    Some(error(
        Code::E3050,
        node_span(file, written.syntax()),
        format!("neither `{name}` nor the type is declared in this package"),
        "A conformance is written where the trait or the type is declared.",
        "wrap the type in a struct of this package",
    ))
}

fn compute_conformance(cx: &Cx<'_>, def: DefId) -> Option<Conformance> {
    let map = def_map(cx, ());
    let data = map.def(def)?;
    let (file, node) = declaration(cx, &map, def)?;
    let Some(item) = ast::ExtendItem::cast(node) else {
        return derived_conformance(cx, &map, def);
    };
    let generics = generics_of(cx, def);
    let self_ty = generics.self_ty?;
    let written = item.trait_type()?;
    if let Some(diag) = std_trait(&map, data.module, file, self_ty, &written) {
        emit_all(cx, vec![diag]);
        return None;
    }
    let mut imports = generics.imports.clone();
    let mut diags = Vec::new();
    let mut scope = TypeScope {
        cx,
        map: &map,
        module: data.module,
        file,
        context: Some(def),
        owner: Some(def),
        self_ty: Some(self_ty),
        params: &generics.params,
        used: &mut imports,
        diags: &mut diags,
        projecting: 0,
    };
    let predicate = scope.trait_ref(self_ty, &written);
    let found = predicate.map(|predicate| {
        if !predicate.bindings.is_empty() {
            scope.misplaced_binding(&written);
        }
        let mut types = Vec::new();
        let declared = map.def(predicate.trait_).map_or(&[][..], |d| &d.assoc);
        for &(name, assoc) in declared {
            if map.def(assoc).is_none_or(|d| d.kind != DefKind::AssocType) {
                continue;
            }
            let bound = data
                .assoc
                .iter()
                .find(|(n, _)| *n == name)
                .and_then(|&(_, member)| declaration(cx, &map, member))
                .and_then(|(_, node)| ast::AssocType::cast(node)?.ty());
            let ty = match bound {
                Some(written) => scope.lower(&written),
                None => match assoc_info(cx, assoc).default {
                    Some(default) => default.substitute(predicate.args.as_slice()),
                    None => continue,
                },
            };
            types.push((assoc, ty));
        }
        (predicate, types)
    });
    emit_all(cx, diags);
    let (predicate, types) = found?;
    if predicate.args.as_slice().iter().any(|&a| mentions_error(a)) {
        return None;
    }
    if let Some(diag) = orphan(&map, data.module, file, &written, self_ty, predicate.trait_) {
        emit_all(cx, vec![diag]);
        return None;
    }
    imports.sort_unstable();
    imports.dedup();
    Some(Conformance {
        trait_: predicate.trait_,
        args: predicate.args,
        types,
        imports,
    })
}

fn conformance_cycle(_: &Cx<'_>, _: DefId, _: &[Participant]) -> Option<Arc<Conformance>> {
    None
}

query! {
    /// The header and associated types of a conformance.
    pub struct ConformanceOf as fn conformance(cx, def: DefId) -> Option<Arc<Conformance>>,
    recover = conformance_cycle
    {
        compute_conformance(cx, def).map(Arc::new)
    }
}

/// The `extend` blocks that give one trait, indexed by the head of the type
/// each gives it to.
#[derive(PartialEq, Eq, Default)]
pub struct Impls(pub Vec<DefId>, Vec<Option<Ty>>);

impl Impls {
    /// The blocks whose header could be a type with this head, in module
    /// order: those of the same head and those for any type.
    pub fn at(&self, head: Ty) -> impl Iterator<Item = DefId> {
        let blocks = self.0.iter().zip(&self.1);
        blocks
            .filter(move |&(_, &of)| of.is_none_or(|of| of == head))
            .map(|(&def, _)| def)
    }
}

impl StableHash for Impls {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.0.len() as u64);
        self.0.iter().for_each(|def| hasher.write_u32(def.index()));
        for head in &self.1 {
            hasher.write_u8(u8::from(head.is_some()));
            if let Some(head) = head {
                head.stable_hash(hasher);
            }
        }
    }
}

/// The constructor of a type, without its arguments; `None` for a type that
/// is not yet one constructor.
pub(crate) fn head(ty: Ty) -> Option<Ty> {
    match ty {
        Ty::Adt(def, _) => Some(Ty::adt(def)),
        Ty::Param(_) | Ty::Proj(..) | Ty::Var(_) | Ty::Error => None,
        other => Some(other),
    }
}

query! {
    /// The conformances of a trait, in module order.
    pub struct ImplsOf as fn impls_of(cx, trait_: DefId) -> Arc<Impls> {
        let map = def_map(cx, ());
        let mut blocks = Vec::new();
        let mut heads = Vec::new();
        for def in map.conformances().map(|d| d.def) {
            let Some(header) = conformance(cx, def) else {
                continue;
            };
            if header.trait_ == trait_ {
                blocks.push(def);
                heads.push(header.args.as_slice().first().and_then(|&ty| head(ty)));
            }
        }
        Arc::new(Impls(blocks, heads))
    }
}

/// The member of a conformance that implements a trait's member.
pub fn implementation(map: &DefMap, extend: DefId, name: Symbol) -> Option<DefId> {
    let data = map.def(extend)?;
    let mut members = data.methods.iter().chain(&data.assoc);
    members.find(|(n, _)| *n == name).map(|&(_, def)| def)
}

/// The name of a path segment.
pub(crate) fn segment_name(file: FileId, segment: &ast::PathSegment) -> Option<Symbol> {
    Some(name_ref(file, &segment.name()?)?.0)
}
