//! The type parameters of items, and the types they give instances.

use std::sync::Arc;

use mote_base::FxHashSet;
use mote_base::{Code, Diag, FileId, StableHash, StableHasher, Symbol};
use mote_db::{Cx, Participant, query};
use mote_syntax::ast::{self, *};
use mote_syntax::{SyntaxKind, SyntaxNode};

use crate::collect::name_of;
use crate::defs::{DefMap, Entity, def_map};
use crate::infer::{InferTable, VarKind};
use crate::lower::TypeScope;
use crate::report::{error, node_span};
use crate::sig::{AdtSig, SigKind, declaration, item_signature, name_span};
use crate::traits::segment_name;
use crate::ty::{DefId, DefKind, Ty, TyList};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenericParam {
    pub name: Symbol,
    /// What an omitted argument in a type stands for.
    pub default: Option<Written>,
    /// The type of a const parameter.
    pub constant: Option<Ty>,
    /// Declared `?Copyable`, so its values are moved.
    pub maybe_copy: bool,
}

/// A default of a type parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Written {
    Type(Ty),
    /// One that names an associated type, which [`default_at`] reads once the
    /// bounds of the item are known.
    Associated,
}

impl StableHash for Written {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        match self {
            Written::Type(ty) => {
                hasher.write_u32(0);
                ty.stable_hash(hasher);
            }
            Written::Associated => hasher.write_u32(1),
        }
    }
}

/// The type parameters an item is declared with.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Generics {
    /// `Self` of a trait, then those of the items around a local definition,
    /// those of the `extend` block or trait, and those of the item.
    pub params: Vec<GenericParam>,
    /// How many of `params` belong to the `extend` block.
    pub inherited: usize,
    /// How many of `params` belong to the items around a local one.
    pub outer: usize,
    /// Where those start: after `Self` in a trait and its members.
    pub outer_at: usize,
    /// The type of `Self`, inside a type or an `extend` block.
    pub self_ty: Option<Ty>,
    /// The imports the written types went through.
    pub imports: Vec<u32>,
}

impl StableHash for Generics {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.params.len() as u64);
        for param in &self.params {
            param.name.stable_hash(hasher);
            param.default.stable_hash(hasher);
            param.constant.stable_hash(hasher);
            hasher.write_u32(u32::from(param.maybe_copy));
        }
        hasher.write_u64(self.inherited as u64);
        hasher.write_u64(self.outer as u64);
        hasher.write_u64(self.outer_at as u64);
        self.self_ty.stable_hash(hasher);
        self.imports.stable_hash(hasher);
    }
}

/// Where the parameter lists of an item are read.
pub(crate) struct Site<'a, 'db> {
    pub cx: &'a Cx<'db>,
    pub map: &'a DefMap,
    pub module: usize,
    pub file: FileId,
    /// The item the lists belong to.
    pub def: Option<DefId>,
    pub imports: &'a mut Vec<u32>,
    pub diags: &'a mut Vec<Diag>,
    /// Whether the list being read is that of a member of a trait.
    pub trait_member: bool,
}

impl<'db> Site<'_, 'db> {
    fn scope<'s>(&'s mut self, params: &'s [GenericParam]) -> TypeScope<'s, 'db> {
        TypeScope {
            cx: self.cx,
            map: self.map,
            module: self.module,
            file: self.file,
            context: None,
            owner: self.def,
            self_ty: None,
            params,
            used: self.imports,
            diags: self.diags,
            projecting: 0,
        }
    }

    /// Adds the parameters of one list to those in scope.
    fn declare(&mut self, list: Option<ast::GenericParamList>, params: &mut Vec<GenericParam>) {
        let Some(list) = list else {
            return;
        };
        let first = params.len();
        for node in list.syntax().children() {
            let Some(param) = ast::GenericParam::cast(node.clone()) else {
                if let Some(constant) = ast::ConstGenericParam::cast(node) {
                    self.declare_constant(&constant, params);
                }
                continue;
            };
            let Some((name, span)) = name_of(self.file, &param) else {
                continue;
            };
            if params.iter().any(|p| p.name == name) {
                self.diags.push(error(
                    Code::E3002,
                    span,
                    format!("the parameter `{name}` is declared twice"),
                    "A parameter name is unique among the parameters in scope.",
                    "rename one of the two",
                ));
            }
            let default = param.default().map(|written| {
                let projects = names_associated(self.file, &written, params);
                if self.trait_member && (projects || self.names_inherent(&written)) {
                    self.diags.push(error(
                        Code::E3031,
                        node_span(self.file, written.syntax()),
                        format!("the default of `{name}` names an associated type"),
                        "A trait member has no default that names an associated type.",
                        "name a type or remove the default",
                    ));
                    return Written::Type(Ty::Error);
                }
                if projects {
                    return Written::Associated;
                }
                let before = params.clone();
                Written::Type(self.scope(&before).lower(&written))
            });
            if default.is_none() && params[first..].iter().any(|p| p.default.is_some()) {
                self.diags.push(error(
                    Code::E3003,
                    span,
                    format!("`{name}` has no default but follows a parameter with one"),
                    "Parameters with defaults come last.",
                    "give it a default or move it forward",
                ));
            }
            params.push(GenericParam {
                name,
                default,
                constant: None,
                maybe_copy: false,
            });
        }
    }

    /// Adds a const parameter to those in scope.
    fn declare_constant(&mut self, param: &ast::ConstGenericParam, params: &mut Vec<GenericParam>) {
        let Some((name, span)) = name_of(self.file, param) else {
            return;
        };
        if params.iter().any(|p| p.name == name) {
            self.diags.push(error(
                Code::E3002,
                span,
                format!("the parameter `{name}` is declared twice"),
                "A parameter name is unique among the parameters in scope.",
                "rename one of the two",
            ));
        }
        let before = params.clone();
        let ty = param
            .ty()
            .map_or(Ty::Error, |written| self.scope(&before).lower(&written));
        let ty = match ty {
            Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Error => ty,
            _ => {
                self.diags.push(error(
                    Code::E3009,
                    span,
                    format!("`{name}` has a type no const parameter can have"),
                    "A const parameter is an integer, a `Bool` or a `Char`.",
                    "write one of those types",
                ));
                Ty::Error
            }
        };
        let default = param.default().map(|written| {
            let block = written.block().map(ast::Expr::Block);
            let value = block.or_else(|| written.literal().map(ast::Expr::Literal));
            Written::Type(match value {
                Some(value) => self.scope(&before).constant_expr(&value, Some(ty)).0,
                None => Ty::Error,
            })
        });
        params.push(GenericParam {
            name,
            default,
            constant: Some(ty),
            maybe_copy: false,
        });
    }

    /// Whether a written type names an associated type of an inherent block.
    fn names_inherent(&self, written: &ast::Type) -> bool {
        paths(written).any(|path| {
            let segments: Vec<Symbol> = path
                .segments()
                .filter_map(|s| segment_name(self.file, &s))
                .collect();
            let Ok(binding) = self.map.resolve(self.module, &segments, &mut |_| {}) else {
                return false;
            };
            matches!(binding.entity, Entity::Def(def)
                if self.map.def(def).is_some_and(|d| d.kind == DefKind::Alias && d.owner.is_some()))
        })
    }

    /// The parameters of an `extend` block and the type it extends.
    pub(crate) fn extend_header(
        &mut self,
        item: &ast::ExtendItem,
        mut params: Vec<GenericParam>,
    ) -> (Vec<GenericParam>, Option<Ty>) {
        let outer = params.len();
        self.declare(item.generic_params(), &mut params);
        let Some(written) = item.self_type() else {
            return (params, None);
        };
        let span = node_span(self.file, written.syntax());
        let ty = self.scope(&params).lower(&written);
        if has_error(ty) {
            return (params, None);
        }
        // The parameters of a conformance may appear in the trait instead.
        if item.trait_type().is_some() {
            return (params, Some(ty));
        }
        if !matches!(ty, Ty::Adt(..)) && self.map.primitive_owner(ty).is_none() {
            return (params, None);
        }
        for (at, param) in params.iter().enumerate().skip(outer) {
            if !mentions(ty, at as u32) {
                self.diags.push(error(
                    Code::E3046,
                    span,
                    format!(
                        "the parameter `{}` does not appear in the extended type",
                        param.name
                    ),
                    "Every parameter of an `extend` block is part of the type it extends.",
                    "use the parameter in the type or remove it",
                ));
            }
        }
        (params, Some(ty))
    }
}

/// The paths a written type is made of.
fn paths(written: &ast::Type) -> impl Iterator<Item = ast::PathType> {
    written
        .syntax()
        .descendants()
        .filter_map(ast::PathType::cast)
}

/// Whether a written type has `Self.Name`, `T.Name` or `(T as Trait).Name` in
/// it.
fn names_associated(file: FileId, written: &ast::Type, params: &[GenericParam]) -> bool {
    let mut nodes = written.syntax().descendants();
    nodes.any(|n| ast::QualPathType::cast(n).is_some())
        || paths(written).any(|path| {
            let mut segments = path.segments().filter_map(|s| segment_name(file, &s));
            let (Some(first), Some(_)) = (segments.next(), segments.next()) else {
                return false;
            };
            first.as_str() == "Self" || params.iter().any(|p| p.name == first)
        })
}

/// A default that names an associated type, and the imports it went through.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Projected {
    pub ty: Ty,
    pub imports: Vec<u32>,
}

impl StableHash for Projected {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.ty.stable_hash(hasher);
        self.imports.stable_hash(hasher);
    }
}

fn projected_cycle(cx: &Cx<'_>, key: (DefId, u32), participants: &[Participant]) -> Projected {
    // One member of the cycle reports it.
    let first = participants
        .iter()
        .filter_map(|p| p.key::<ProjectedDefault>())
        .min();
    if first == Some(key) {
        report_default_cycle(cx, key.0);
    }
    Projected {
        ty: Ty::Error,
        imports: Vec::new(),
    }
}

query! {
    /// The default of the parameter at an index, one that names an associated
    /// type.
    pub struct ProjectedDefault as fn projected_default(cx, key: (DefId, u32)) -> Projected,
    recover = projected_cycle
    {
        compute_projected(cx, key.0, key.1 as usize)
    }
}

fn compute_projected(cx: &Cx<'_>, def: DefId, at: usize) -> Projected {
    let map = def_map(cx, ());
    let generics = generics_of(cx, def);
    let (mut imports, mut diags) = (Vec::new(), Vec::new());
    let written = declaration(cx, &map, def).and_then(|(file, node)| {
        // `Self` of a trait comes before the list of the trait.
        let listed = match map.def(def)?.kind {
            DefKind::Trait => at.checked_sub(1)?,
            _ => at.checked_sub(generics.inherited)?,
        };
        let list = node.children().find_map(ast::GenericParamList::cast)?;
        let mut declared = list.syntax().children().filter(|node| {
            ast::GenericParam::cast(node.clone()).is_some()
                || ast::ConstGenericParam::cast(node.clone()).is_some()
        });
        let param = ast::GenericParam::cast(declared.nth(listed)?)?;
        Some((file, param.default()?))
    });
    let ty = match (written, map.def(def)) {
        (Some((file, written)), Some(data)) => TypeScope {
            cx,
            map: &map,
            module: data.module,
            file,
            context: Some(def),
            owner: Some(def),
            self_ty: generics.self_ty,
            params: &generics.params[..at],
            used: &mut imports,
            diags: &mut diags,
            projecting: 0,
        }
        .lower(&written),
        _ => Ty::Error,
    };
    crate::sig::emit_all(cx, diags);
    Projected { ty, imports }
}

/// The type an omitted argument of the parameter at `at` stands for, over the
/// parameters before it.
pub(crate) fn default_at(cx: &Cx<'_>, def: DefId, at: usize) -> Ty {
    match generics_of(cx, def).params.get(at).and_then(|p| p.default) {
        Some(Written::Type(ty)) => ty,
        Some(Written::Associated) => projected_default(cx, (def, at as u32)).ty,
        None => Ty::Error,
    }
}

fn report_default_cycle(cx: &Cx<'_>, def: DefId) {
    let map = def_map(cx, ());
    if let Some(span) = name_span(cx, &map, def) {
        crate::sig::emit_all(
            cx,
            vec![error(
                Code::E2085,
                span,
                "this default refers to itself",
                "A default is a type that exists without the item it belongs to.",
                "name another type",
            )],
        );
    }
}

fn has_error(ty: Ty) -> bool {
    ty == Ty::Error
        || ty.arguments().is_some_and(|args| {
            args.as_slice()
                .iter()
                .any(|&arg| mote_base::stack_guard(|| has_error(arg)))
        })
}

/// Whether the parameter `at` appears in `ty`.
pub(crate) fn mentions(ty: Ty, at: u32) -> bool {
    match ty {
        Ty::Param(param) => param == at,
        // A projection does not say what its type is.
        Ty::Proj(..) => false,
        _ => ty.arguments().is_some_and(|args| {
            args.as_slice()
                .iter()
                .any(|&arg| mote_base::stack_guard(|| mentions(arg, at)))
        }),
    }
}

/// Whether the block of a method extends one instance, or some of them, and
/// not the type at any arguments.
pub fn is_specialised(generics: &Generics) -> bool {
    let Some(Ty::Adt(_, args)) = generics.self_ty else {
        return false;
    };
    let mut seen = FxHashSet::default();
    !args
        .as_slice()
        .iter()
        .all(|&arg| matches!(arg, Ty::Param(at) if seen.insert(at)))
}

/// Whether some instance is extended by the blocks of both methods.
pub fn headers_unify(a: &Generics, b: &Generics) -> bool {
    let (Some(x), Some(y)) = (a.self_ty, b.self_ty) else {
        return false;
    };
    let mut table = InferTable::new(u32::MAX);
    let mut open = |ty: Ty, count: usize| {
        let vars: Vec<Ty> = (0..count).map(|_| table.fresh(VarKind::Any)).collect();
        ty.substitute(&vars)
    };
    let (x, y) = (open(x, a.inherited), open(y, b.inherited));
    table.unify(x, y)
}

/// The type arguments in the name of an instance. A method of a specialised
/// block has those of the type it extends before its own.
pub fn symbol_arguments(generics: &Generics, args: TyList) -> TyList {
    if !is_specialised(generics) {
        return args;
    }
    let Some(Ty::Adt(_, of)) = generics.self_ty.map(|ty| ty.substitute(args.as_slice())) else {
        return args;
    };
    let own = args.as_slice().get(generics.inherited..).unwrap_or(&[]);
    TyList::new(&[of.as_slice(), own].concat())
}

/// The parameters that `target` takes on from the items around it, as they
/// are numbered in `scope`, which is inside those items.
pub(crate) fn outer_arguments(target: &Generics, scope: &[GenericParam]) -> Vec<Ty> {
    let outer = target
        .params
        .iter()
        .skip(target.outer_at)
        .take(target.outer);
    outer
        .map(|p| {
            let at = scope.iter().rposition(|q| q.name == p.name);
            at.map_or(Ty::Error, |at| Ty::Param(at as u32))
        })
        .collect()
}

/// The item whose parameters a local definition takes on. A `static` is one
/// value and takes none.
pub(crate) fn item_around(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Option<DefId> {
    let data = map.def(def)?;
    let around = map.modules[data.module].of?;
    (cx.lookup(data.ast).kind != SyntaxKind::STATIC_ITEM).then_some(around)
}

/// The `extend` block around a function, if there is one.
fn enclosing_extend(node: &SyntaxNode) -> Option<ast::ExtendItem> {
    std::iter::successors(node.parent(), SyntaxNode::parent).find_map(ast::ExtendItem::cast)
}

/// The trait around a member, if there is one.
fn enclosing_trait(node: &SyntaxNode) -> Option<ast::TraitItem> {
    std::iter::successors(node.parent(), SyntaxNode::parent).find_map(ast::TraitItem::cast)
}

/// `Self`, the first parameter of a trait.
fn self_param() -> GenericParam {
    GenericParam {
        name: mote_base::intern("Self"),
        default: None,
        constant: None,
        // A body that a trait provides may run at a type that is moved.
        maybe_copy: true,
    }
}

fn compute(cx: &Cx<'_>, def: DefId) -> Generics {
    let map = def_map(cx, ());
    let (Some(data), Some((file, node))) = (map.def(def), declaration(cx, &map, def)) else {
        return Generics::default();
    };
    let mut imports = Vec::new();
    let mut diags = Vec::new();
    // A local definition sees the parameters of the item around it, which
    // follow `Self` in a trait and its members.
    let around = item_around(cx, &map, def).map(|around| generics_of(cx, around));
    let around = around.as_deref().map_or(&[][..], |g| {
        imports.extend(&g.imports);
        &g.params[..]
    });
    let in_trait = data.kind == DefKind::Trait
        || data
            .owner
            .and_then(|o| map.def(o))
            .is_some_and(|o| o.kind == DefKind::Trait);
    let (outer, outer_at) = (around.len(), usize::from(in_trait));
    let mut params = if in_trait {
        Vec::new()
    } else {
        around.to_vec()
    };
    let mut inherited = 0;
    let mut self_ty = None;
    let mut site = Site {
        cx,
        map: &map,
        module: data.module,
        file,
        imports: &mut imports,
        diags: &mut diags,
        def: Some(def),
        trait_member: data
            .owner
            .and_then(|o| map.def(o))
            .is_some_and(|o| o.kind == DefKind::Trait),
    };
    if data.owner.is_some()
        && let Some(item) = enclosing_extend(&node)
    {
        // The header is reported once, for the block or for the package.
        let mut unused = Vec::new();
        let mut header = Site {
            cx,
            map: &map,
            module: data.module,
            file,
            def: Some(def),
            imports: &mut *site.imports,
            diags: &mut unused,
            trait_member: false,
        };
        (params, self_ty) = header.extend_header(&item, params);
        inherited = params.len();
    }
    if data.owner.is_some()
        && let Some(item) = enclosing_trait(&node)
    {
        params.push(self_param());
        params.extend_from_slice(around);
        let mut unused = Vec::new();
        let mut header = Site {
            cx,
            map: &map,
            module: data.module,
            file,
            def: Some(def),
            imports: &mut *site.imports,
            diags: &mut unused,
            trait_member: false,
        };
        header.declare(item.generic_params(), &mut params);
        inherited = params.len();
        self_ty = Some(Ty::Param(0));
    }
    match data.kind {
        DefKind::Function => {
            if let Some(f) = ast::FnItem::cast(node) {
                site.declare(f.generic_params(), &mut params);
            }
        }
        DefKind::Class => {
            if let Some(c) = ast::ClassItem::cast(node) {
                site.declare(c.generic_params(), &mut params);
            }
        }
        DefKind::Struct => {
            if let Some(s) = ast::StructItem::cast(node) {
                site.declare(s.generic_params(), &mut params);
            }
        }
        DefKind::Enum => {
            if let Some(e) = ast::EnumItem::cast(node) {
                site.declare(e.generic_params(), &mut params);
            }
        }
        DefKind::Trait => {
            if let Some(t) = ast::TraitItem::cast(node) {
                params.push(self_param());
                params.extend_from_slice(around);
                site.declare(t.generic_params(), &mut params);
                self_ty = Some(Ty::Param(0));
            }
        }
        DefKind::Extend => {
            if let Some(item) = ast::ExtendItem::cast(node) {
                (params, self_ty) = site.extend_header(&item, params);
            } else if let Some(derived) = map.body_derive(def) {
                // A derived block has the parameters of its type.
                let of = generics_of(cx, derived.of);
                params.clone_from(&of.params);
                self_ty = of.self_ty;
            }
        }
        DefKind::Alias => {
            if let Some(t) = ast::TypeItem::cast(node) {
                site.declare(t.generic_params(), &mut params);
            }
        }
        DefKind::Module
        | DefKind::AssocType
        | DefKind::Const
        | DefKind::Closure
        | DefKind::Entry => {}
    }
    for (_, node) in crate::traits::scopes_of(cx, &map, def) {
        for name in crate::traits::moved_parameters(file, &node) {
            let declared = params.iter_mut().filter(|p| p.name == name);
            declared.for_each(|p| p.maybe_copy = true);
        }
    }
    if matches!(data.kind, DefKind::Struct | DefKind::Class | DefKind::Enum) {
        let args: Vec<Ty> = (0..params.len() as u32).map(Ty::Param).collect();
        self_ty = Some(Ty::Adt(def, TyList::new(&args)));
    }
    crate::sig::emit_all(cx, diags);
    imports.sort_unstable();
    imports.dedup();
    Generics {
        params,
        inherited,
        outer,
        outer_at,
        self_ty,
        imports,
    }
}

fn default_cycle(cx: &Cx<'_>, key: DefId, participants: &[Participant]) -> Arc<Generics> {
    // One member of the cycle reports it.
    let first = participants
        .iter()
        .filter_map(|p| p.key::<GenericsOf>())
        .min();
    if first == Some(key) {
        report_default_cycle(cx, key);
    }
    Arc::default()
}

query! {
    /// The type parameters of a function, struct or enum.
    pub struct GenericsOf as fn generics_of(cx, def: DefId) -> Arc<Generics>,
    recover = default_cycle
    {
        Arc::new(compute(cx, def))
    }
}

/// The arguments of the block of an inherent member at which its self type is
/// `self_ty`.
pub(crate) fn inherent_args(cx: &Cx<'_>, member: DefId, self_ty: Ty) -> Option<Vec<Ty>> {
    let generics = generics_of(cx, member);
    let mut table = InferTable::new(u32::MAX);
    let vars: Vec<Ty> = (0..generics.params.len())
        .map(|_| table.fresh(VarKind::Any))
        .collect();
    let header = generics.self_ty?.substitute(&vars);
    table
        .unify(header, self_ty)
        .then(|| vars.iter().map(|&v| table.zonk(v)).collect())
}

/// The fields of a struct or enum with its parameters replaced by `args`.
fn substituted(cx: &Cx<'_>, adt: &AdtSig, args: &[Ty]) -> AdtSig {
    let mut adt = adt.clone();
    for field in adt.variants.iter_mut().flat_map(|v| &mut v.fields) {
        field.ty = crate::solve::normalize_concrete(cx, field.ty.substitute(args));
    }
    adt
}

query! {
    /// The variants and fields of one instance of a struct or enum.
    pub struct AdtInstance as fn adt_instance(cx, key: (DefId, TyList)) -> Option<Arc<AdtSig>>,
    recover = instance_of_itself
    {
        let (def, args) = key;
        let signature = item_signature(cx, def);
        let SigKind::Adt(adt) = &signature.kind else {
            return None;
        };
        Some(Arc::new(substituted(cx, adt, args.as_slice())))
    }
}

fn instance_of_itself(
    cx: &Cx<'_>,
    key: (DefId, TyList),
    participants: &[Participant],
) -> Option<Arc<AdtSig>> {
    crate::comptime::evaluation_cycle(cx, key.0, participants);
    None
}

/// The name of a type as it is written from the package root.
pub fn type_name(map: &DefMap, ty: Ty) -> String {
    if let Ty::Len(length, _) = ty {
        return length.to_string();
    }
    if let Ty::Fn(shape, types) = ty {
        return format!("fn{shape}{}", argument_names(map, types));
    }
    if let Some(object) = crate::dyns::dyn_of(ty) {
        let Some(data) = map.def(object.trait_) else {
            mote_base::ice!("a `dyn` of a trait that does not exist");
        };
        let movable = if object.movable() { " + ?Copyable" } else { "" };
        let args = argument_names(map, TyList::new(object.args()));
        return format!("dyn {}{args}{movable}", map.path(data));
    }
    if let Some(closure) = crate::callable::closure(ty) {
        let Some(around) = map.def(closure.around) else {
            mote_base::ice!("a closure of an item that does not exist");
        };
        let args = argument_names(map, TyList::new(closure.args));
        return format!("{}.cl{}{args}", map.path(around), closure.index);
    }
    let Ty::Adt(def, args) = ty else {
        return ty
            .builtin_name()
            .unwrap_or_else(|| mote_base::ice!("the type {ty:?} has no name"))
            .to_string();
    };
    let Some(data) = map.def(def) else {
        mote_base::ice!("the name of a type that does not exist was asked for");
    };
    let mut name = map.path(data);
    name.push_str(&argument_names(map, args));
    name
}

/// Type arguments as a suffix of a name, such as `<Int64;Bool>`.
pub fn argument_names(map: &DefMap, args: TyList) -> String {
    if args.is_empty() {
        return String::new();
    }
    let names: Vec<String> = args
        .as_slice()
        .iter()
        .map(|&t| mote_base::stack_guard(|| type_name(map, t)))
        .collect();
    format!("<{}>", names.join(";"))
}
