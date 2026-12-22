//! The type parameters of items, and the types they give instances.

use std::sync::Arc;

use mote_base::{Code, Diag, FileId, StableHash, StableHasher, Symbol};
use mote_db::{Cx, Participant, query};
use mote_syntax::SyntaxNode;
use mote_syntax::ast::{self, *};
use rustc_hash::FxHashSet;

use crate::collect::name_of;
use crate::defs::{DefMap, def_map};
use crate::infer::{InferTable, VarKind};
use crate::lower::TypeScope;
use crate::report::{error, node_span, unsupported};
use crate::sig::{AdtSig, SigKind, declaration, item_signature, name_span};
use crate::traits::segment_name;
use crate::ty::{DefId, DefKind, Ty, TyList};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenericParam {
    pub name: Symbol,
    /// What an omitted argument in a type stands for.
    pub default: Option<Ty>,
}

/// The type parameters an item is declared with.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Generics {
    /// Those of the `extend` block, then those of the item.
    pub params: Vec<GenericParam>,
    /// How many of `params` belong to the `extend` block.
    pub inherited: usize,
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
        }
        hasher.write_u64(self.inherited as u64);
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
    pub imports: &'a mut Vec<u32>,
    pub diags: &'a mut Vec<Diag>,
}

impl<'db> Site<'_, 'db> {
    fn scope<'s>(&'s mut self, params: &'s [GenericParam]) -> TypeScope<'s, 'db> {
        TypeScope {
            cx: self.cx,
            map: self.map,
            module: self.module,
            file: self.file,
            context: None,
            self_ty: None,
            params,
            used: self.imports,
            diags: self.diags,
            projecting: 0,
        }
    }

    fn report_unsupported(&mut self, node: &SyntaxNode, what: &str) {
        self.diags
            .push(unsupported(node_span(self.file, node), what));
    }

    /// Adds the parameters of one list to those in scope.
    fn declare(&mut self, list: Option<ast::GenericParamList>, params: &mut Vec<GenericParam>) {
        let Some(list) = list else {
            return;
        };
        for constant in list.const_params() {
            self.report_unsupported(constant.syntax(), "const generics");
        }
        let first = params.len();
        for param in list.params() {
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
                if names_associated(self.file, &written, params) {
                    self.diags.push(error(
                        Code::E3031,
                        node_span(self.file, written.syntax()),
                        format!("the default of `{name}` names an associated type"),
                        "A default is a type that exists without a conformance.",
                        "name a type or remove the default",
                    ));
                    return Ty::Error;
                }
                let before = params.clone();
                self.scope(&before).lower(&written)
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
            params.push(GenericParam { name, default });
        }
    }

    /// The parameters of an `extend` block and the type it extends.
    pub(crate) fn extend_header(
        &mut self,
        item: &ast::ExtendItem,
    ) -> (Vec<GenericParam>, Option<Ty>) {
        let mut params = Vec::new();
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
            if ty == Ty::StrSlice {
                self.report_unsupported(written.syntax(), "traits for `StrSlice`");
                return (params, None);
            }
            return (params, Some(ty));
        }
        if !matches!(ty, Ty::Adt(..)) {
            return (params, None);
        }
        for (at, param) in params.iter().enumerate() {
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

/// Whether a written type is `Self.Name`, `T.Name` or `(T as Trait).Name`.
fn names_associated(file: FileId, written: &ast::Type, params: &[GenericParam]) -> bool {
    match written {
        ast::Type::QualPathType(_) => true,
        ast::Type::PathType(path) => {
            let mut segments = path.segments().filter_map(|s| segment_name(file, &s));
            let (Some(first), Some(_)) = (segments.next(), segments.next()) else {
                return false;
            };
            first.as_str() == "Self" || params.iter().any(|p| p.name == first)
        }
        _ => false,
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
    }
}

fn compute(cx: &Cx<'_>, def: DefId) -> Generics {
    let map = def_map(cx, ());
    let (Some(data), Some((file, node))) = (map.def(def), declaration(cx, &map, def)) else {
        return Generics::default();
    };
    let mut imports = Vec::new();
    let mut diags = Vec::new();
    let mut params = Vec::new();
    let mut inherited = 0;
    let mut self_ty = None;
    let mut site = Site {
        cx,
        map: &map,
        module: data.module,
        file,
        imports: &mut imports,
        diags: &mut diags,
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
            imports: &mut *site.imports,
            diags: &mut unused,
        };
        (params, self_ty) = header.extend_header(&item);
        inherited = params.len();
    }
    if data.owner.is_some()
        && let Some(item) = enclosing_trait(&node)
    {
        params.push(self_param());
        let mut unused = Vec::new();
        let mut header = Site {
            cx,
            map: &map,
            module: data.module,
            file,
            imports: &mut *site.imports,
            diags: &mut unused,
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
                site.declare(t.generic_params(), &mut params);
                self_ty = Some(Ty::Param(0));
            }
        }
        DefKind::Extend => {
            if let Some(item) = ast::ExtendItem::cast(node) {
                (params, self_ty) = site.extend_header(&item);
            }
        }
        DefKind::Alias => {
            if let Some(t) = ast::TypeItem::cast(node) {
                site.declare(t.generic_params(), &mut params);
            }
        }
        DefKind::Module | DefKind::AssocType | DefKind::Const => {}
    }
    if matches!(data.kind, DefKind::Struct | DefKind::Enum) {
        let args: Vec<Ty> = (0..params.len() as u32).map(Ty::Param).collect();
        self_ty = Some(Ty::Adt(def, TyList::new(&args)));
    }
    crate::sig::emit_all(cx, diags);
    imports.sort_unstable();
    imports.dedup();
    Generics {
        params,
        inherited,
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
        let map = def_map(cx, ());
        if let Some(span) = name_span(cx, &map, key) {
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
    pub struct AdtInstance as fn adt_instance(cx, key: (DefId, TyList)) -> Option<Arc<AdtSig>> {
        let (def, args) = key;
        let signature = item_signature(cx, def);
        let SigKind::Adt(adt) = &signature.kind else {
            return None;
        };
        Some(Arc::new(substituted(cx, adt, args.as_slice())))
    }
}

/// The name of a type as it is written from the package root.
pub fn type_name(map: &DefMap, ty: Ty) -> String {
    let Ty::Adt(def, args) = ty else {
        return ty
            .builtin_name()
            .unwrap_or_else(|| mote_base::ice!("the type {ty:?} has no name"))
            .to_string();
    };
    let Some(data) = map.def(def) else {
        mote_base::ice!("the name of a type that does not exist was asked for");
    };
    let mut name = map.module_path(data.module);
    name.push('.');
    name.push_str(data.name.as_str());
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
