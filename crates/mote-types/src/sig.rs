//! The declared types of each definition.

use std::sync::Arc;

use mote_base::{Code, Diag, FileId, Span, StableHash, StableHasher, Symbol, intern};
use mote_db::syntax::ast_node;
use mote_db::{Cx, Participant, query};
use mote_syntax::ast::{self, *};
use mote_syntax::{SyntaxKind, SyntaxNode, literals};

use crate::collect::{name_of, visibility};
use crate::config::build_config;
use crate::defs::{DefData, DefMap, Vis, def_map};
use crate::generics::{Generics, generics_of};
use crate::lower::TypeScope;
use crate::report::{attributes, error, first_token, node_span};
use crate::ty::{DefId, IntTy, Ty};
use crate::when;

/// How a parameter is passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Convention {
    Read,
    Var,
    Move,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamSig {
    pub name: Symbol,
    pub convention: Convention,
    pub ty: Ty,
    pub has_default: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnSig {
    pub receiver: Option<(Convention, Ty)>,
    pub params: Vec<ParamSig>,
    pub ret: Ty,
    /// The parameters named by `@borrows_from`, counting the receiver first.
    pub borrows_from: Option<Vec<u32>>,
    /// Whether it is declared `unsafe fn`.
    pub is_unsafe: bool,
}

impl FnSig {
    /// The signature with type parameters replaced by `args`.
    pub fn substitute(&self, args: &[Ty]) -> FnSig {
        let mut sig = self.clone();
        if let Some((_, ty)) = &mut sig.receiver {
            *ty = ty.substitute(args);
        }
        for param in &mut sig.params {
            param.ty = param.ty.substitute(args);
        }
        sig.ret = sig.ret.substitute(args);
        sig
    }
}

/// How the fields of a struct or variant are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Unit,
    Tuple,
    Named,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldSig {
    /// The position, as text, for a tuple field.
    pub name: Symbol,
    pub ty: Ty,
    pub vis: Vis,
    pub has_default: bool,
    /// A `var` field of a class.
    pub mutable: bool,
}

/// A struct, or one variant of an enum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantSig {
    pub name: Symbol,
    pub shape: Shape,
    pub fields: Vec<FieldSig>,
    pub discriminant: i128,
    /// The named fields that `@when` removed.
    pub removed: Vec<Symbol>,
}

/// The layout-relevant shape of a struct or enum; a struct has one variant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdtSig {
    pub is_enum: bool,
    /// Whether a value is a reference to a heap object.
    pub is_class: bool,
    pub variants: Vec<VariantSig>,
}

impl AdtSig {
    /// Whether every variant is a unit, so the value is its discriminant.
    pub fn is_c_like(&self) -> bool {
        self.is_enum && self.variants.iter().all(|v| v.shape == Shape::Unit)
    }

    pub fn repr(&self) -> IntTy {
        IntTy::I32
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SigKind {
    Fn(FnSig),
    Adt(AdtSig),
    Missing,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub generics: Arc<Generics>,
    pub kind: SigKind,
    /// The imports the written types went through.
    pub imports: Vec<u32>,
}

impl StableHash for Signature {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.imports.stable_hash(hasher);
        self.generics.stable_hash(hasher);
        match &self.kind {
            SigKind::Fn(f) => {
                hasher.write_u8(0);
                if let Some((convention, ty)) = f.receiver {
                    hasher.write_u8(convention as u8);
                    ty.stable_hash(hasher);
                }
                hasher.write_u64(f.params.len() as u64);
                for p in &f.params {
                    p.name.stable_hash(hasher);
                    hasher.write_u8(p.convention as u8);
                    p.ty.stable_hash(hasher);
                    p.has_default.stable_hash(hasher);
                }
                f.ret.stable_hash(hasher);
            }
            SigKind::Adt(adt) => {
                hasher.write_u8(1);
                adt.stable_hash(hasher);
            }
            SigKind::Missing => hasher.write_u8(2),
        }
    }
}

impl StableHash for AdtSig {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.is_enum.stable_hash(hasher);
        self.is_class.stable_hash(hasher);
        hasher.write_u64(self.variants.len() as u64);
        for v in &self.variants {
            v.name.stable_hash(hasher);
            hasher.write_u8(v.shape as u8);
            hasher.write_u128(v.discriminant as u128);
            v.removed.iter().for_each(|name| name.stable_hash(hasher));
            hasher.write_u64(v.fields.len() as u64);
            for f in &v.fields {
                f.name.stable_hash(hasher);
                f.ty.stable_hash(hasher);
                hasher.write_u8(f.vis as u8);
                f.has_default.stable_hash(hasher);
                f.mutable.stable_hash(hasher);
            }
        }
    }
}

impl Signature {
    pub fn as_fn(&self) -> Option<&FnSig> {
        match &self.kind {
            SigKind::Fn(f) => Some(f),
            _ => None,
        }
    }

    pub fn as_adt(&self) -> Option<&AdtSig> {
        match &self.kind {
            SigKind::Adt(adt) => Some(adt),
            _ => None,
        }
    }
}

/// What a type alias stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alias {
    pub ty: Ty,
    pub imports: Vec<u32>,
}

impl StableHash for Alias {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.ty.stable_hash(hasher);
        self.imports.stable_hash(hasher);
    }
}

/// The declaration of `def` in the current tree.
pub(crate) fn declaration(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Option<(FileId, SyntaxNode)> {
    let data = map.def(def)?;
    // Generated items are in files of their own.
    let file = cx.lookup(data.ast).file;
    Some((file, ast_node(cx, data.ast)?))
}

/// The file of a definition and the byte offset where its declaration starts.
pub fn declaration_site(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Option<(FileId, u32)> {
    let (file, node) = declaration(cx, map, def)?;
    Some((file, node.text_range().start))
}

/// The span of the name of a definition.
pub fn name_span(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Option<Span> {
    let (file, node) = declaration(cx, map, def)?;
    let name = node.children().find_map(ast::Name::cast)?;
    Some(node_span(file, name.syntax()))
}

pub(crate) fn emit_all(cx: &Cx<'_>, diags: Vec<Diag>) {
    cx.diags(|sink| {
        for diag in diags {
            if diag.code().info().severity == mote_base::Severity::Error {
                diag.emit(sink);
            } else {
                diag.emit_warning(sink);
            }
        }
    });
}

fn alias_cycle(cx: &Cx<'_>, key: DefId, participants: &[Participant]) -> Alias {
    // One member of the cycle reports it.
    let first = participants
        .iter()
        .filter_map(|p| p.key::<AliasType>())
        .min();
    if first == Some(key) {
        let map = def_map(cx, ());
        if let Some(span) = name_span(cx, &map, key) {
            emit_all(
                cx,
                vec![error(
                    Code::E2085,
                    span,
                    "this type alias refers to itself",
                    "A type alias stands for a type that exists without it.",
                    "name a struct, an enum or a primitive",
                )],
            );
        }
    }
    Alias {
        ty: Ty::Error,
        imports: Vec::new(),
    }
}

query! {
    /// The type behind a `type` declaration.
    pub struct AliasType as fn alias_type(cx, def: DefId) -> Alias,
    recover = alias_cycle
    {
        let map = def_map(cx, ());
        let mut diags = Vec::new();
        let generics = generics_of(cx, def);
        let mut imports = generics.imports.clone();
        let ty = declaration(cx, &map, def)
            .and_then(|(file, node)| {
                let written = match ast::TypeItem::cast(node.clone()) {
                    Some(item) => item.ty()?,
                    None => ast::AssocType::cast(node)?.ty()?,
                };
                let data = map.def(def)?;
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
                let ty = scope.lower(&written);
                let span = node_span(file, written.syntax());
                private_in_public(&map, data.vis, ty, span, &mut diags);
                Some(ty)
            })
            .unwrap_or(Ty::Error);
        emit_all(cx, diags);
        Alias { ty, imports }
    }
}

query! {
    /// The signature of a function, struct or enum.
    pub struct ItemSignature as fn item_signature(cx, def: DefId) -> Arc<Signature>,
    recover = signature_cycle
    {
        let map = def_map(cx, ());
        let mut diags = Vec::new();
        let mut imports = Vec::new();
        let generics = generics_of(cx, def);
        imports.extend(&generics.imports);
        let kind = lower_item(cx, &map, def, &generics, &mut imports, &mut diags);
        emit_all(cx, diags);
        imports.sort_unstable();
        imports.dedup();
        Arc::new(Signature { generics, kind, imports })
    }
}

/// E1035: a signature names a type that its users cannot see.
fn private_in_public(map: &DefMap, level: Vis, ty: Ty, span: Span, diags: &mut Vec<Diag>) {
    let Ty::Adt(def, args) = ty else {
        return;
    };
    for &arg in args.as_slice() {
        mote_base::stack_guard(|| private_in_public(map, level, arg, span, diags));
    }
    let Some(data) = map.def(def) else {
        return;
    };
    // `(A, B)` and `[T; N]` are written without their names.
    if data.vis < level && !map.is_tuple(def) && map.array_def() != Some(def) {
        diags.push(error(
            Code::E1035,
            span,
            format!(
                "the {} type `{}` appears in a {} signature",
                data.vis.describe(),
                data.name,
                level.describe()
            ),
            "A signature names only types as visible as the item.",
            format!(
                "make `{}` {} or lower the item",
                data.name,
                level.describe()
            ),
        ));
    }
}

fn lower_item(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    generics: &Generics,
    imports: &mut Vec<u32>,
    diags: &mut Vec<Diag>,
) -> SigKind {
    let (Some(data), Some((file, node))) = (map.def(def), declaration(cx, map, def)) else {
        return SigKind::Missing;
    };
    let mut scope = TypeScope {
        cx,
        map,
        module: data.module,
        file,
        context: Some(def),
        owner: Some(def),
        self_ty: generics.self_ty,
        params: &generics.params,
        used: imports,
        diags,
        projecting: 0,
    };
    let Some(item) = ast::Item::cast(node.clone()) else {
        // A constant is a function of no arguments that gives its value.
        let Some(constant) = ast::AssocConst::cast(node) else {
            return SigKind::Missing;
        };
        return constant_signature(&mut scope, data, constant.ty());
    };
    match item {
        ast::Item::FnItem(f) => SigKind::Fn(function(&mut scope, data, &f)),
        ast::Item::StructItem(s) => SigKind::Adt(structure(&mut scope, data, &s)),
        ast::Item::ClassItem(c) => SigKind::Adt(class(&mut scope, data, &c)),
        ast::Item::EnumItem(e) => SigKind::Adt(enumeration(&mut scope, data, &e)),
        ast::Item::ConstItem(c) => constant_signature(&mut scope, data, c.ty()),
        ast::Item::StaticItem(s) => constant_signature(&mut scope, data, s.ty()),
        _ => SigKind::Missing,
    }
}

/// The signature of a constant of the written type.
fn constant_signature(
    scope: &mut TypeScope<'_, '_>,
    data: &DefData,
    written: Option<ast::Type>,
) -> SigKind {
    let ret = written.map_or(Ty::Error, |written| {
        let ty = scope.lower(&written);
        let span = node_span(scope.file, written.syntax());
        private_in_public(scope.map, data.vis, ty, span, scope.diags);
        ty
    });
    SigKind::Fn(FnSig {
        receiver: None,
        params: Vec::new(),
        ret,
        borrows_from: None,
        is_unsafe: false,
    })
}

fn duplicate(name: Symbol, span: Span, what: &str) -> Diag {
    error(
        Code::E1003,
        span,
        format!("`{name}` is declared twice in one {what}"),
        "A scope has one namespace.",
        "rename one of the two",
    )
}

/// The type of a field, which may not be a borrow.
fn stored(scope: &mut TypeScope<'_, '_>, written: Option<ast::Type>, level: Vis) -> Ty {
    let Some(written) = written else {
        return Ty::Error;
    };
    let ty = scope.lower(&written);
    let span = node_span(scope.file, written.syntax());
    let borrows = |def| crate::copy::declared_borrow(scope.cx, def);
    if crate::copy::names_borrow(scope.cx, ty) && !scope.owner.is_some_and(borrows) {
        scope.diags.push(error(
            Code::E2018,
            span,
            "a field cannot hold a borrow type",
            "A borrow type is stored only in a struct or enum marked `@borrow`.",
            "store the owning type, such as `String` or `List<T>`",
        ));
    }
    private_in_public(scope.map, level, ty, span, scope.diags);
    ty
}

fn function(scope: &mut TypeScope<'_, '_>, data: &DefData, f: &ast::FnItem) -> FnSig {
    let file = scope.file;
    let level = data.vis;
    let lower = |scope: &mut TypeScope<'_, '_>, written: Option<ast::Type>| -> Ty {
        let Some(written) = written else {
            return Ty::Error;
        };
        let ty = scope.lower(&written);
        let span = node_span(file, written.syntax());
        private_in_public(scope.map, level, ty, span, scope.diags);
        ty
    };

    let mut receiver = None;
    let mut params: Vec<ParamSig> = Vec::new();
    if let Some(list) = f.params() {
        if let Some(own) = list.self_param() {
            scope.diags.extend(attributes(file, &own));
            let convention = convention(own.var_token().is_some(), own.move_token().is_some());
            let span = node_span(file, own.syntax());
            match (data.owner, scope.self_ty) {
                (Some(_), Some(ty)) => {
                    if let Some(written) = own.ty() {
                        let written = lower(scope, Some(written));
                        if written != ty && written != Ty::Error {
                            scope.diags.push(error(
                                Code::E2001,
                                span,
                                "`self` has the type of the `extend` block",
                                "The receiver is a value of the extended type.",
                                "remove the annotation",
                            ));
                        }
                    }
                    receiver = Some((convention, ty));
                }
                _ => scope.diags.push(error(
                    Code::E1015,
                    span,
                    "`self` is used outside an `extend` block",
                    "`self` is the receiver of a method.",
                    "name the parameter and give it a type",
                )),
            }
        }
        for param in list.params() {
            scope.diags.extend(attributes(file, &param));
            let convention = convention(param.var_token().is_some(), param.move_token().is_some());
            let (name, span) = name_of(file, &param)
                .unwrap_or_else(|| (intern("_"), node_span(file, param.syntax())));
            if params.iter().any(|p| p.name == name) {
                scope.diags.push(duplicate(name, span, "parameter list"));
            }
            let ty = lower(scope, param.ty());
            let has_default = param.default().is_some();
            if has_default && convention == Convention::Var {
                scope.diags.push(error(
                    Code::E2429,
                    span,
                    "a `var` parameter cannot have a default",
                    "A `var` argument is a place of the caller.",
                    "remove the default",
                ));
            } else if !has_default && params.iter().any(|p| p.has_default) {
                scope.diags.push(error(
                    Code::E2428,
                    span,
                    format!("`{name}` has no default but follows a parameter with one"),
                    "Parameters with defaults come last.",
                    "give it a default or move it forward",
                ));
            }
            params.push(ParamSig {
                name,
                convention,
                ty,
                has_default,
            });
        }
    }
    let ret = match f.ret_type().and_then(|r| r.ty()) {
        Some(written) => lower(scope, Some(written)),
        None => Ty::Null,
    };
    let borrows_from = borrows_from(scope, f, receiver.is_some(), &params);
    FnSig {
        receiver,
        params,
        ret,
        borrows_from,
        is_unsafe: f.unsafe_token().is_some(),
    }
}

/// The parameters `@borrows_from` names, and E4050 for a name that is none.
fn borrows_from(
    scope: &mut TypeScope<'_, '_>,
    f: &ast::FnItem,
    receiver: bool,
    params: &[ParamSig],
) -> Option<Vec<u32>> {
    let attr = f
        .syntax()
        .children()
        .filter_map(ast::Attr::cast)
        .find(|a| crate::when::attr_name(a) == "borrows_from")?;
    let mut found = Vec::new();
    // A list with an unknown name narrows nothing.
    let mut known = true;
    for arg in attr.args() {
        let name = arg.syntax().text().to_string();
        let name = name.trim();
        let first = u32::from(receiver);
        if receiver && name == "self" {
            found.push(0);
        } else if let Some(at) = params.iter().position(|p| p.name.as_str() == name) {
            found.push(first + at as u32);
        } else {
            known = false;
            scope.diags.push(error(
                Code::E4050,
                node_span(scope.file, arg.syntax()),
                format!("`{name}` is not a parameter of this function"),
                "`@borrows_from` names the parameters the result borrows from.",
                "write the name of a parameter",
            ));
        }
    }
    known.then_some(found)
}

fn convention(var: bool, moved: bool) -> Convention {
    match (var, moved) {
        (true, _) => Convention::Var,
        (_, true) => Convention::Move,
        _ => Convention::Read,
    }
}

/// Whether `@when` keeps a node, reporting what is wrong with its attributes.
fn admits(scope: &mut TypeScope<'_, '_>, node: &SyntaxNode) -> bool {
    let (keep, diags) = when::admit(build_config(scope.cx), scope.file, node);
    scope.diags.extend(diags);
    keep
}

fn named_fields(
    scope: &mut TypeScope<'_, '_>,
    fields: impl Iterator<Item = impl DeclaredField>,
    outer: Vis,
    inherit: bool,
    removed: &mut Vec<Symbol>,
) -> Vec<FieldSig> {
    let file = scope.file;
    let mut out: Vec<FieldSig> = Vec::new();
    for field in fields {
        if !admits(scope, field.syntax()) {
            removed.extend(name_of(file, &field).map(|(name, _)| name));
            continue;
        }
        let Some((name, span)) = name_of(file, &field) else {
            continue;
        };
        if out.iter().any(|f| f.name == name) {
            scope.diags.push(duplicate(name, span, "type"));
            continue;
        }
        let vis = if inherit { outer } else { visibility(&field) };
        out.push(FieldSig {
            name,
            ty: stored(scope, field.written(), vis.min(outer)),
            vis,
            has_default: field.defaulted(),
            mutable: field.mutable(),
        });
    }
    out
}

fn structure(scope: &mut TypeScope<'_, '_>, data: &DefData, s: &ast::StructItem) -> AdtSig {
    let mut removed = Vec::new();
    let (shape, fields) = if let Some(list) = s.fields() {
        (
            Shape::Named,
            named_fields(scope, list.fields(), data.vis, false, &mut removed),
        )
    } else if let Some(list) = s.tuple_fields() {
        let written: Vec<_> = list
            .fields()
            .filter(|f| admits(scope, f.syntax()))
            .collect();
        let fields = written.into_iter().enumerate().map(|(at, field)| {
            let vis = visibility(&field);
            FieldSig {
                name: intern(&at.to_string()),
                ty: stored(scope, field.ty(), vis.min(data.vis)),
                vis,
                has_default: false,
                mutable: false,
            }
        });
        (Shape::Tuple, fields.collect())
    } else {
        (Shape::Unit, Vec::new())
    };
    AdtSig {
        is_enum: false,
        is_class: false,
        variants: vec![VariantSig {
            name: data.name,
            shape,
            fields,
            discriminant: 0,
            removed,
        }],
    }
}

/// A field as written in a struct, a variant or a class.
trait DeclaredField: HasName + HasVisibility + HasAttrs + AstNode {
    fn written(&self) -> Option<ast::Type>;
    fn defaulted(&self) -> bool;
    fn mutable(&self) -> bool;
}

impl DeclaredField for ast::Field {
    fn written(&self) -> Option<ast::Type> {
        self.ty()
    }
    fn defaulted(&self) -> bool {
        self.default().is_some()
    }
    fn mutable(&self) -> bool {
        false
    }
}

impl DeclaredField for ast::ClassField {
    fn written(&self) -> Option<ast::Type> {
        self.ty()
    }
    fn defaulted(&self) -> bool {
        self.default().is_some()
    }
    fn mutable(&self) -> bool {
        self.var_token().is_some()
    }
}

fn class(scope: &mut TypeScope<'_, '_>, data: &DefData, c: &ast::ClassItem) -> AdtSig {
    let mut removed = Vec::new();
    let fields = c.fields().into_iter().flat_map(|list| list.fields());
    let fields = named_fields(scope, fields, data.vis, false, &mut removed);
    AdtSig {
        is_enum: false,
        is_class: true,
        variants: vec![VariantSig {
            name: data.name,
            shape: Shape::Named,
            fields,
            discriminant: 0,
            removed,
        }],
    }
}

fn enumeration(scope: &mut TypeScope<'_, '_>, data: &DefData, e: &ast::EnumItem) -> AdtSig {
    let file = scope.file;
    let mut variants: Vec<VariantSig> = Vec::new();
    let mut explicit: Vec<Span> = Vec::new();
    let mut next: i128 = 0;
    for variant in e.variants().into_iter().flat_map(|l| l.variants()) {
        let mut removed = Vec::new();
        if !admits(scope, variant.syntax()) {
            continue;
        }
        let Some((name, span)) = name_of(file, &variant) else {
            continue;
        };
        if variants.iter().any(|v| v.name == name) {
            scope.diags.push(duplicate(name, span, "enum"));
        }
        let (shape, fields) = match variant.fields() {
            None => (Shape::Unit, Vec::new()),
            Some(list) if list.types().next().is_some() => {
                let fields = list.types().enumerate().map(|(at, ty)| FieldSig {
                    name: intern(&at.to_string()),
                    ty: stored(scope, Some(ty), data.vis),
                    vis: data.vis,
                    has_default: false,
                    mutable: false,
                });
                (Shape::Tuple, fields.collect())
            }
            Some(list) => {
                let named =
                    first_token(list.syntax()).is_some_and(|t| t.kind() == SyntaxKind::L_BRACE);
                let shape = if named { Shape::Named } else { Shape::Tuple };
                (
                    shape,
                    named_fields(scope, list.fields(), data.vis, true, &mut removed),
                )
            }
        };
        let mut value = next;
        let mut at = span;
        if let Some(written) = variant.discr().and_then(|d| d.value()) {
            at = node_span(file, written.syntax());
            explicit.push(at);
            match constant_integer(&written) {
                Some(found) => value = found,
                None => scope.diags.push(error(
                    Code::E2080,
                    at,
                    "a discriminant is an integer literal",
                    "A discriminant is a constant.",
                    "write a number",
                )),
            }
        }
        if i32::try_from(value).is_err() {
            scope.diags.push(error(
                Code::E2022,
                at,
                format!("the discriminant {value} does not fit `Int32`"),
                "The discriminant of an enum is an `Int32`.",
                "choose a smaller number",
            ));
        } else if let Some(other) = variants.iter().find(|v| v.discriminant == value) {
            scope.diags.push(error(
                Code::E2020,
                at,
                format!(
                    "`{name}` and `{}` have the discriminant {value}",
                    other.name
                ),
                "Discriminants are distinct.",
                "choose another number",
            ));
        }
        next = value.saturating_add(1);
        variants.push(VariantSig {
            name,
            shape,
            fields,
            discriminant: value,
            removed,
        });
    }
    if variants.iter().any(|v| v.shape != Shape::Unit) {
        for span in explicit {
            scope.diags.push(error(
                Code::E2021,
                span,
                "an enum with payloads has no explicit discriminants",
                "Discriminants are written only when every variant is a unit.",
                "remove the value",
            ));
        }
    }
    AdtSig {
        is_enum: true,
        is_class: false,
        variants,
    }
}

/// The value of an integer literal, possibly negated.
fn constant_integer(expr: &ast::Expr) -> Option<i128> {
    match expr {
        ast::Expr::Literal(literal) => {
            let token = first_token(literal.syntax())?;
            (token.kind() == SyntaxKind::INT)
                .then(|| literals::int_value(token.text()))?
                .and_then(|v| i128::try_from(v).ok())
        }
        ast::Expr::PrefixExpr(prefix) => {
            let negated = first_token(prefix.syntax()).is_some_and(|t| t.text() == "-");
            let value = constant_integer(&prefix.operand()?)?;
            negated.then(|| -value)
        }
        _ => None,
    }
}

/// What a signature is while the constants in it depend on it.
fn signature_cycle(cx: &Cx<'_>, def: DefId, participants: &[Participant]) -> Arc<Signature> {
    crate::comptime::evaluation_cycle(cx, def, participants);
    Arc::new(Signature {
        generics: Arc::new(Generics::default()),
        kind: SigKind::Missing,
        imports: Vec::new(),
    })
}
