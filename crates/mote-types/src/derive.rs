//! `@derive`: the generators of `std` and the items they write.
//!
//! A generator reads the syntax of a declaration and writes source text, which
//! is parsed as a file of its own. It runs in a database that holds `std`
//! alone, because the package it expands for is still being collected.

use std::cell::RefCell;
use std::sync::Arc;

use mote_base::{
    ChainStep, Code, Diag, FileId, NormPath, Report, Severity, Span, StableHash, StableHasher,
    Symbol, intern,
};
use mote_db::syntax::{AstId, ast_node, parse_file};
use mote_db::{Cx, Db, DbOptions, Durability, Writer, input, query};
use mote_syntax::ast::{
    self, AstNode, HasAttrs, HasBody, HasDocComments, HasGenericParams, HasName,
};
use mote_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, literals};

use crate::body::{Callee, Expr, ExprKind, TypedBody};
use crate::comptime::{ConstValue, Engine, Request, engine_of, evaluate, set_engine};
use crate::config::{BuildConfig, build_config, set_build_config};
use crate::defs::{DefMap, Entity, Vis, def_map};
use crate::modules::{PackageSources, set_package};
use crate::report::{first_token, node_span};
use crate::sig::{declaration_site, item_signature};
use crate::traits::{Predicate, elaborate, predicates_of};
use crate::ty::{DefId, DefKind, Ty, TyList};
use crate::when::{self, attr_name};

/// The traits that have a generator, with the module of `std` declaring them.
pub(crate) const DERIVABLE: [(&str, &str); 14] = [
    ("Eq", "cmp"),
    ("Ord", "cmp"),
    ("TotalOrd", "cmp"),
    ("Hash", "hash"),
    ("Clone", "clone"),
    ("Default", "clone"),
    ("Debug", "fmt"),
    ("Display", "fmt"),
    ("FromBytes", "mem"),
    ("IntoBytes", "mem"),
    ("TryFromBytes", "mem"),
    ("Unaligned", "mem"),
    ("Pod", "mem"),
    ("Flags", "mem"),
];

/// The derivable traits of the language that this compiler has no generator
/// for.
pub(crate) const WITHOUT_GENERATOR: [&str; 1] = ["Arbitrary"];

/// One trait that `@derive` gives a struct or enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Derived {
    /// The struct or enum.
    pub of: DefId,
    /// The `extend` block the derive adds.
    pub extend: DefId,
    /// The file of the block: of the generated text, or of the type whose
    /// conformance has no text.
    pub file: FileId,
    /// The name in the attribute.
    pub at: Span,
    pub trait_name: Symbol,
    /// The trait whose `@derivable` bodies the block takes; `None` for a
    /// block of generated text.
    pub body: Option<DefId>,
}

/// The file holding what `name` writes for the declaration `ast`; `at` tells
/// apart the attributes of one declaration.
pub(crate) fn generated_path(ast: AstId, at: usize, name: &str) -> NormPath {
    NormPath::virtual_file(&format!("derive/{}/{at}/{name}", ast.index()))
}

/// The declaration and generator of a generated file.
fn parse_path(path: &str) -> Option<(AstId, &'static str)> {
    let mut parts = path.strip_prefix("<virtual>/derive/")?.split('/');
    let ast = AstId::from_u32(parts.next()?.parse().ok()?);
    let name = parts.nth(1)?;
    let &(name, _) = DERIVABLE.iter().find(|(known, _)| *known == name)?;
    Some((ast, name))
}

/// The text of a generated file: the [`mote_db::syntax::Generator`].
pub(crate) fn generated_text(cx: &Cx<'_>, file: FileId) -> Option<Arc<str>> {
    let (ast, name) = parse_path(cx.file_path(file).as_str())?;
    let output = derive_output(cx, (ast, intern(name)));
    Some(output.items.clone())
}

/// What a generator is given, as a value of `std.reflect.DeriveInput`.
#[derive(Debug, PartialEq, Eq)]
pub struct DeriveInput(pub Option<ConstValue>);

impl StableHash for DeriveInput {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        format!("{self:?}").stable_hash(hasher);
    }
}

query! {
    /// The description of a struct or enum.
    pub struct DeriveInputOf as fn derive_input(cx, ast: AstId) -> Arc<DeriveInput> {
        let value = ast_node(cx, ast).and_then(|node| {
            let file = cx.lookup(ast).file;
            describe(build_config(cx), file, &node)
        });
        Arc::new(DeriveInput(value))
    }
}

/// What a generator wrote.
#[derive(Debug, PartialEq, Eq)]
pub struct DeriveOutput {
    pub items: Arc<str>,
    /// Each message and the field it is about.
    pub errors: Vec<(Arc<str>, Option<u32>)>,
}

impl StableHash for DeriveOutput {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        format!("{self:?}").stable_hash(hasher);
    }
}

query! {
    /// What the generator `name` writes for a struct or enum.
    pub struct DeriveOutputOf as fn derive_output(cx, key: (AstId, Symbol)) -> Arc<DeriveOutput> {
        let (ast, name) = key;
        let input = derive_input(cx, ast);
        let found = input.0.as_ref().and_then(|input| {
            stored_or_run(cx, name.as_str(), input)
        });
        Arc::new(found.unwrap_or_else(|| DeriveOutput {
            items: Arc::from(""),
            errors: vec![(Arc::from("the generator did not finish"), None)],
        }))
    }
}

/// Keeps what generators wrote between runs.
pub trait DeriveStore: Send + Sync {
    /// The bytes saved for `made_from`.
    fn load(&self, made_from: &[u8]) -> Option<Vec<u8>>;

    fn save(&self, made_from: &[u8], output: &[u8]);

    /// Drops an entry that does not decode.
    fn discard(&self, made_from: &[u8]);
}

#[derive(Clone)]
pub struct StoreValue(Arc<dyn DeriveStore>);

// The store changes no result.
impl PartialEq for StoreValue {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for StoreValue {}

impl StableHash for StoreValue {
    fn stable_hash(&self, _: &mut StableHasher) {}
}

input! {
    pub struct DeriveStoreInput as fn derive_store(()) -> StoreValue
}

/// Gives the database a store of generator output.
pub fn set_derive_store(writer: &mut Writer<'_>, store: Arc<dyn DeriveStore>) {
    writer.set::<DeriveStoreInput>((), StoreValue(store), Durability::High);
}

/// What the generator writes, from the store when it holds it.
fn stored_or_run(cx: &Cx<'_>, name: &str, input: &ConstValue) -> Option<DeriveOutput> {
    let Some(StoreValue(store)) = derive_store(cx, ()) else {
        return run_generator(cx, name, input.clone());
    };
    // Everything a generator of `std` reads.
    let config = build_config(cx);
    let steps = cx.limits().comptime_steps;
    let made_from = format!("{config:?} {steps} {name} {input:?}").into_bytes();
    if let Some(bytes) = store.load(&made_from) {
        match read_output(&bytes) {
            Some(output) => return Some(output),
            None => store.discard(&made_from),
        }
    }
    let output = run_generator(cx, name, input.clone())?;
    store.save(&made_from, &write_output(&output));
    Some(output)
}

/// The field of a message about the whole declaration.
const NO_FIELD: u32 = u32::MAX;

/// The items, then each message after its field; a text follows its length.
fn write_output(output: &DeriveOutput) -> Vec<u8> {
    fn text(bytes: &mut Vec<u8>, text: &str) {
        bytes.extend_from_slice(&(text.len() as u64).to_le_bytes());
        bytes.extend_from_slice(text.as_bytes());
    }
    let mut bytes = Vec::new();
    text(&mut bytes, &output.items);
    for (message, field) in &output.errors {
        bytes.extend_from_slice(&field.unwrap_or(NO_FIELD).to_le_bytes());
        text(&mut bytes, message);
    }
    bytes
}

fn read_output(mut bytes: &[u8]) -> Option<DeriveOutput> {
    fn text(bytes: &mut &[u8]) -> Option<Arc<str>> {
        let (length, rest) = bytes.split_first_chunk::<8>()?;
        let length = usize::try_from(u64::from_le_bytes(*length)).ok()?;
        let (text, rest) = rest.split_at_checked(length)?;
        *bytes = rest;
        std::str::from_utf8(text).ok().map(Arc::from)
    }
    let items = text(&mut bytes)?;
    let mut errors = Vec::new();
    while !bytes.is_empty() {
        let (field, rest) = bytes.split_first_chunk::<4>()?;
        bytes = rest;
        let field = Some(u32::from_le_bytes(*field)).filter(|&f| f != NO_FIELD);
        errors.push((text(&mut bytes)?, field));
    }
    Some(DeriveOutput { items, errors })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn output_reads_back_and_a_cut_entry_does_not() {
        let output = DeriveOutput {
            items: Arc::from("extend A {}"),
            errors: vec![(Arc::from("no"), None), (Arc::from("field"), Some(2))],
        };
        let bytes = write_output(&output);
        assert_eq!(read_output(&bytes), Some(output));
        assert_eq!(read_output(&bytes[..bytes.len() - 1]), None);
    }
}

/// A database holding `std`, for running its generators.
struct Generators {
    made_for: (BuildConfig, u64),
    db: Db,
}

thread_local! {
    static GENERATORS: RefCell<Option<Generators>> = const { RefCell::new(None) };
}

fn generators_db(config: BuildConfig, engine: Engine, limits: mote_base::Limits) -> Db {
    let mut db = Db::new(DbOptions {
        limits,
        threads: 1,
        ..DbOptions::default()
    });
    db.write(|writer| {
        let root = writer.file_id(NormPath::virtual_file("derive/root.mote"));
        writer.set_file_text(root, Arc::from(""), Durability::High);
        set_package(
            writer,
            PackageSources {
                root,
                files: vec![root],
                prelude: true,
            },
        );
        set_build_config(writer, config);
        set_engine(writer, engine);
    });
    db
}

fn run_generator(cx: &Cx<'_>, name: &str, input: ConstValue) -> Option<DeriveOutput> {
    let config = build_config(cx);
    let engine = engine_of(cx)?;
    let limits = *cx.limits();
    let made_for = (config, limits.comptime_steps);
    GENERATORS.with(|cell| {
        let mut slot = cell.borrow_mut();
        if slot.as_ref().is_none_or(|g| g.made_for != made_for) {
            let db = generators_db(config, engine, limits);
            *slot = Some(Generators { made_for, db });
        }
        let generators = slot.as_ref()?;
        let value = generators.db.run(|inner| call(inner, name, input)).ok()??;
        decode_output(&value)
    })
}

/// Evaluates `std.reflect.derive.name(input)`.
fn call(cx: &Cx<'_>, name: &str, input: ConstValue) -> Option<ConstValue> {
    let map = def_map(cx, ());
    let generator = map.std_item("reflect.derive", name)?;
    let taken = map.std_item("reflect", "DeriveInput")?;
    let given = map.std_item("reflect", "DeriveOutput")?;
    let (file, offset) = declaration_site(cx, &map, generator)?;
    let base = Span::new(file, offset, offset);
    let at = Span::new(file, 0, 0);
    let argument = Expr {
        ty: Ty::adt(taken),
        span: at,
        kind: ExprKind::Const(input),
    };
    let call = Expr {
        ty: Ty::adt(given),
        span: at,
        kind: ExprKind::Call {
            callee: Callee::Function(generator, TyList::EMPTY),
            receiver: None,
            args: vec![(0, 0)],
        },
    };
    let body = TypedBody {
        exprs: vec![argument, call],
        root: 1,
        ..TypedBody::default()
    };
    let request = Request {
        def: generator,
        args: TyList::EMPTY,
        body: Arc::new(body),
        base,
    };
    evaluate(cx, &request).ok()
}

fn decode_output(value: &ConstValue) -> Option<DeriveOutput> {
    let ConstValue::Struct(fields) = value else {
        return None;
    };
    let [ConstValue::Str(items), ConstValue::List(reported)] = &fields[..] else {
        return None;
    };
    let errors = reported.iter().filter_map(|error| {
        let ConstValue::Struct(fields) = error else {
            return None;
        };
        let [ConstValue::Str(message), ConstValue::Variant(_, field)] = &fields[..] else {
            return None;
        };
        let field = match field.first() {
            Some(&ConstValue::Int(at)) => Some(at as u32),
            _ => None,
        };
        Some((message.clone(), field))
    });
    Some(DeriveOutput {
        items: items.clone(),
        errors: errors.collect(),
    })
}

fn text(value: &str) -> ConstValue {
    ConstValue::Str(Arc::from(value))
}

/// A variant of an enum without fields.
fn unit(variant: u32) -> ConstValue {
    ConstValue::Variant(variant, Vec::new())
}

fn source_of(node: &SyntaxNode) -> String {
    node.text().to_string().trim().to_string()
}

/// The `///` comments of a declaration without their markers.
pub(crate) fn doc_of(node: &impl HasDocComments) -> String {
    let lines = node.doc_comments().map(|token| {
        let line = token.text().trim_start_matches('/').trim_end();
        line.strip_prefix(' ').unwrap_or(line).to_string()
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// The value of a literal of an `@meta` attribute, as a `MetaValue`.
fn meta_value(literal: &ast::Literal) -> ConstValue {
    let of = |variant, value| ConstValue::Variant(variant, vec![value]);
    let negated = first_token(literal.syntax()).is_some_and(|t| t.text() == "-");
    let tokens = literal.syntax().children_with_tokens();
    let token = tokens
        .filter_map(SyntaxElement::into_token)
        .filter(|t| !t.text().trim().is_empty() && t.text() != "-")
        .last();
    let Some(token) = token else {
        return of(0, ConstValue::Bool(true));
    };
    match token.kind() {
        SyntaxKind::KW_TRUE => of(0, ConstValue::Bool(true)),
        SyntaxKind::KW_FALSE => of(0, ConstValue::Bool(false)),
        SyntaxKind::INT => {
            let value = literals::int_value(token.text()).unwrap_or(0) as u64;
            let value = if negated { value.wrapping_neg() } else { value };
            of(1, ConstValue::Int(value.into()))
        }
        SyntaxKind::FLOAT => {
            let value: f64 = literals::float_text(token.text()).parse().unwrap_or(0.0);
            let value = if negated { -value } else { value };
            of(2, ConstValue::Float(value.to_bits()))
        }
        SyntaxKind::RAW_STRING => {
            let value = literals::raw_string_value(token.text()).unwrap_or_default();
            of(3, text(value))
        }
        _ => {
            let value = literals::string_value(token.kind(), token.text(), &mut Vec::new());
            of(3, text(&value))
        }
    }
}

/// The entries of every `@meta` of a declaration, as `MetaEntry` values.
pub(crate) fn meta_of(node: &impl HasAttrs) -> Vec<ConstValue> {
    let entry = |key: &str, value| ConstValue::Struct(vec![text(key), value]);
    let mut found = Vec::new();
    for attr in node.attrs().filter(|a| attr_name(a) == "meta") {
        for arg in attr.args() {
            let Some(name) = arg.name() else {
                continue;
            };
            let key = source_of(name.syntax());
            let literals: Vec<ast::Literal> = arg
                .syntax()
                .children()
                .filter_map(ast::Literal::cast)
                .collect();
            let tokens = arg.syntax().children_with_tokens();
            let listed = tokens
                .into_iter()
                .any(|e| e.kind() == SyntaxKind::L_BRACKET);
            let value = if listed {
                let items = literals.iter().map(meta_value).collect();
                ConstValue::Variant(4, vec![ConstValue::List(items)])
            } else if let Some(literal) = literals.first() {
                meta_value(literal)
            } else {
                ConstValue::Variant(0, vec![ConstValue::Bool(true)])
            };
            found.push(entry(&key, value));
        }
    }
    found
}

/// The decoded text of `@display`.
pub(crate) fn display_of(node: &impl HasAttrs) -> Option<ConstValue> {
    let attr = node.attrs().find(|a| attr_name(a) == "display")?;
    let literal = attr.syntax().descendants().find_map(ast::Literal::cast)?;
    match meta_value(&literal) {
        ConstValue::Variant(3, mut text) => text.pop(),
        _ => None,
    }
}

/// The entries a generator reads for `@default` and `@display`, which no
/// `@meta` can write.
fn marks(node: &ast::Variant) -> Vec<ConstValue> {
    let entry = |key: &str, value: ConstValue| {
        ConstValue::Struct(vec![text(key), ConstValue::Variant(3, vec![value])])
    };
    let mut found = Vec::new();
    for attr in node.attrs() {
        match attr_name(&attr).as_str() {
            "default" => found.push(entry("@default", text(""))),
            "display" => {
                // The literal as written, which the generator copies.
                let written = attr.syntax().descendants().find_map(ast::Literal::cast);
                if let Some(literal) = written {
                    found.push(entry("@display", text(&source_of(literal.syntax()))));
                }
            }
            _ => {}
        }
    }
    found
}

/// The names of the generic parameters, in the order of the list.
struct Params(Vec<String>);

impl Params {
    /// The positions of the parameters that a type names.
    fn used_in(&self, ty: Option<ast::Type>) -> ConstValue {
        let mut used = Vec::new();
        let mut after_dot = false;
        let tokens = ty.iter().flat_map(|t| {
            t.syntax()
                .descendants()
                .flat_map(|node| node.children_with_tokens())
                .filter_map(SyntaxElement::into_token)
        });
        for token in tokens {
            if token.kind() == SyntaxKind::IDENT
                && !after_dot
                && let Some(at) = self.0.iter().position(|name| name == token.text())
                && !used.contains(&at)
            {
                used.push(at);
            }
            after_dot = token.kind() == SyntaxKind::DOT;
        }
        used.sort_unstable();
        let used = used.into_iter().map(|at| ConstValue::Int(at as u128));
        ConstValue::List(used.collect())
    }
}

/// A `DeriveField`.
fn field(
    params: &Params,
    name: &str,
    ty: Option<ast::Type>,
    meta: Vec<ConstValue>,
    doc: String,
) -> ConstValue {
    let written = ty.as_ref().map_or(String::new(), |t| source_of(t.syntax()));
    ConstValue::Struct(vec![
        text(name),
        text(&written),
        params.used_in(ty),
        ConstValue::List(meta),
        text(&doc),
    ])
}

/// A named field of a struct, a variant or a class.
trait Declared: HasName + HasAttrs + HasDocComments {
    fn written_type(&self) -> Option<ast::Type>;
}

impl Declared for ast::Field {
    fn written_type(&self) -> Option<ast::Type> {
        self.ty()
    }
}

impl Declared for ast::ClassField {
    fn written_type(&self) -> Option<ast::Type> {
        self.ty()
    }
}

fn named_fields(
    config: BuildConfig,
    file: FileId,
    params: &Params,
    fields: impl Iterator<Item = impl Declared>,
) -> Vec<ConstValue> {
    fields
        .filter(|f| when::exists(config, file, f.syntax()))
        .map(|f| {
            let name = f.name_or_missing();
            field(params, &name, f.written_type(), meta_of(&f), doc_of(&f))
        })
        .collect()
}

/// The `GenericParamInfo`s of a declaration, in the order written, and the
/// names they declare.
fn generics(list: Option<ast::GenericParamList>) -> (Vec<ConstValue>, Params) {
    let mut found = Vec::new();
    let mut names = Vec::new();
    for node in list.iter().flat_map(|l| l.syntax().children()) {
        let (name, is_const, bounds, default) =
            if let Some(param) = ast::GenericParam::cast(node.clone()) {
                let bounds = param.syntax().children().find_map(ast::BoundList::cast);
                let default = param.default().map(|d| source_of(d.syntax()));
                let bounds = bounds.map(|b| source_of(b.syntax()));
                (param.name_or_missing(), false, bounds, default)
            } else if let Some(param) = ast::ConstGenericParam::cast(node) {
                let ty = param.ty().map(|t| source_of(t.syntax()));
                let default = param.default().map(|d| source_of(d.syntax()));
                (param.name_or_missing(), true, ty, default)
            } else {
                continue;
            };
        found.push(ConstValue::Struct(vec![
            text(&name),
            ConstValue::Bool(is_const),
            text(&bounds.unwrap_or_default()),
            text(&default.unwrap_or_default()),
        ]));
        names.push(name);
    }
    (found, Params(names))
}

/// The `where` clause without its conditions on constants.
fn where_text(node: &SyntaxNode) -> String {
    let Some(clause) = node.children().find_map(ast::WhereClause::cast) else {
        return String::new();
    };
    let bounds: Vec<String> = clause
        .predicates()
        .filter(|p| p.value().is_none())
        .map(|p| source_of(p.syntax()).trim_end_matches(',').to_string())
        .collect();
    if bounds.is_empty() {
        String::new()
    } else {
        format!("where {}", bounds.join(", "))
    }
}

fn visibility_value(vis: Vis) -> ConstValue {
    unit(match vis {
        Vis::Private => 0,
        Vis::Package => 1,
        Vis::Public => 2,
    })
}

/// The `DeriveInput` of a struct or enum, as it exists in this build.
fn describe(config: BuildConfig, file: FileId, node: &SyntaxNode) -> Option<ConstValue> {
    let input = |kind, name: String, vis, generics, fields, variants, meta, doc: String| {
        ConstValue::Struct(vec![
            unit(kind),
            text(&name),
            visibility_value(vis),
            ConstValue::List(generics),
            text(&where_text(node)),
            ConstValue::List(fields),
            ConstValue::List(variants),
            ConstValue::List(meta),
            text(&doc),
        ])
    };
    if let Some(s) = ast::StructItem::cast(node.clone()) {
        let (generics, params) = generics(s.generic_params());
        let mut meta = meta_of(&s);
        if s.fields().is_some() {
            let braced = ConstValue::Variant(0, vec![ConstValue::Bool(true)]);
            meta.push(ConstValue::Struct(vec![text("@braces"), braced]));
        }
        let fields = match (s.fields(), s.tuple_fields()) {
            (Some(list), _) => named_fields(config, file, &params, list.fields()),
            (None, Some(list)) => list
                .fields()
                .filter(|f| when::exists(config, file, f.syntax()))
                .enumerate()
                .map(|(at, f)| field(&params, &at.to_string(), f.ty(), meta_of(&f), doc_of(&f)))
                .collect(),
            (None, None) => Vec::new(),
        };
        return Some(input(
            0,
            s.name_or_missing(),
            crate::collect::visibility(&s),
            generics,
            fields,
            Vec::new(),
            meta,
            doc_of(&s),
        ));
    }
    if let Some(c) = ast::ClassItem::cast(node.clone()) {
        let (generics, params) = generics(c.generic_params());
        let mut meta = meta_of(&c);
        let braced = ConstValue::Variant(0, vec![ConstValue::Bool(true)]);
        meta.push(ConstValue::Struct(vec![text("@braces"), braced]));
        let fields = c.fields().map_or_else(Vec::new, |list| {
            named_fields(config, file, &params, list.fields())
        });
        return Some(input(
            1,
            c.name_or_missing(),
            crate::collect::visibility(&c),
            generics,
            fields,
            Vec::new(),
            meta,
            doc_of(&c),
        ));
    }
    let e = ast::EnumItem::cast(node.clone())?;
    let (generics, params) = generics(e.generic_params());
    let mut variants = Vec::new();
    for variant in e.variants().into_iter().flat_map(|l| l.variants()) {
        if !when::exists(config, file, variant.syntax()) {
            continue;
        }
        let (shape, fields) = match variant.fields() {
            None => (0, Vec::new()),
            Some(list) if list.types().next().is_some() => {
                let fields = list.types().enumerate().map(|(at, ty)| {
                    let name = at.to_string();
                    field(&params, &name, Some(ty), Vec::new(), String::new())
                });
                (1, fields.collect())
            }
            Some(list) => {
                let named =
                    first_token(list.syntax()).is_some_and(|t| t.kind() == SyntaxKind::L_BRACE);
                let fields = named_fields(config, file, &params, list.fields());
                (if named { 2 } else { 1 }, fields)
            }
        };
        let discr = variant.discr().and_then(|d| d.value());
        let discr = discr.map_or(String::new(), |d| source_of(d.syntax()));
        let mut meta = meta_of(&variant);
        meta.extend(marks(&variant));
        variants.push(ConstValue::Struct(vec![
            text(&variant.name_or_missing()),
            unit(shape),
            ConstValue::List(fields),
            text(&discr),
            ConstValue::List(meta),
            text(&doc_of(&variant)),
        ]));
    }
    Some(input(
        2,
        e.name_or_missing(),
        crate::collect::visibility(&e),
        generics,
        Vec::new(),
        variants,
        meta_of(&e),
        doc_of(&e),
    ))
}

/// Reports each field of a derived type that lacks the derived trait.
pub(crate) fn check_fields(cx: &Cx<'_>) {
    let map = def_map(cx, ());
    for derived in &map.derives {
        let name = derived.trait_name.as_str();
        let in_std = || {
            let &(_, module) = DERIVABLE.iter().find(|(n, _)| *n == name)?;
            map.std_item(module, name)
        };
        let Some(trait_) = derived.body.or_else(in_std) else {
            continue;
        };
        // The fields of a layout marker are checked with its blocks.
        if crate::markers::Marker::of(&map, trait_).is_some() {
            continue;
        }
        let signature = item_signature(cx, derived.of);
        let crate::sig::SigKind::Adt(adt) = &signature.kind else {
            continue;
        };
        if derived.body.is_some()
            && crate::traits::derived_arguments(cx, trait_, signature_type(cx, derived)).is_none()
        {
            let diag = crate::report::error(
                Code::E3110,
                derived.at,
                format!("`{name}` cannot be derived: a parameter of it has no default"),
                "A derived conformance gives each parameter of the trait its default.",
                "write an `extend` block by hand",
            );
            cx.diags(|sink| {
                diag.emit(sink);
            });
            continue;
        }
        let env = elaborate(cx, &predicates_of(cx, derived.extend).list);
        let taken = crate::generics::generics_of(cx, trait_).params.len();
        let spans = field_spans(cx, &map, derived.of);
        let fields = adt.variants.iter().flat_map(|v| &v.fields);
        for (field, span) in fields.zip(spans) {
            if field.ty == Ty::Error {
                continue;
            }
            // `Rhs` of a comparison is the type itself.
            let generated = || vec![field.ty; taken.max(1)];
            let args = derived
                .body
                .and_then(|_| crate::traits::derived_arguments(cx, trait_, field.ty))
                .unwrap_or_else(generated);
            let goal = Predicate {
                trait_,
                args: TyList::new(&args),
                bindings: Vec::new(),
                shape: None,
            };
            if crate::solve::holds(cx, &env, &goal) {
                continue;
            }
            // The type as written, which names the parameters.
            let written = mote_db::syntax::file_text(cx, span.file);
            let written = written
                .as_ref()
                .and_then(|t| t.get(span.lo() as usize..span.hi() as usize));
            let ty = written.unwrap_or("?");
            let diag = crate::report::error(
                Code::E3111,
                span,
                format!("`{ty}` does not implement `{name}`, which this derive needs"),
                "A derived conformance uses the trait of every field.",
                format!("give `{ty}` the trait, or write the `extend` block by hand"),
            )
            .secondary(derived.at, "required by this derive");
            cx.diags(|sink| {
                diag.emit(sink);
            });
        }
    }
}

/// The `Self` of the conformance a derive adds.
fn signature_type(cx: &Cx<'_>, derived: &Derived) -> Ty {
    let generics = crate::generics::generics_of(cx, derived.extend);
    generics.self_ty.unwrap_or(Ty::Error)
}

/// The span of the type of each field that exists in this build, in the order
/// of the signature.
fn field_spans(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Vec<Span> {
    let Some(data) = map.def(def) else {
        return Vec::new();
    };
    let Some(node) = ast_node(cx, data.ast) else {
        return Vec::new();
    };
    let file = cx.lookup(data.ast).file;
    let config = build_config(cx);
    let exists = |node: &SyntaxNode| when::exists(config, file, node);
    let span = |ty: Option<ast::Type>, of: &SyntaxNode| {
        ty.map_or_else(|| node_span(file, of), |t| node_span(file, t.syntax()))
    };
    let named = |fields: ast::FieldList| -> Vec<Span> {
        let kept = fields.fields().filter(|f| exists(f.syntax()));
        kept.map(|f| span(f.ty(), f.syntax())).collect()
    };
    if let Some(s) = ast::StructItem::cast(node.clone()) {
        if let Some(list) = s.fields() {
            return named(list);
        }
        let fields = s.tuple_fields().into_iter().flat_map(|l| l.fields());
        let kept = fields.filter(|f| exists(f.syntax()));
        return kept.map(|f| span(f.ty(), f.syntax())).collect();
    }
    if let Some(c) = ast::ClassItem::cast(node.clone()) {
        return c.fields().map_or_else(Vec::new, |list| {
            let kept = list.fields().filter(|f| exists(f.syntax()));
            kept.map(|f| span(f.ty(), f.syntax())).collect()
        });
    }
    let Some(e) = ast::EnumItem::cast(node) else {
        return Vec::new();
    };
    let variants = e.variants().into_iter().flat_map(|l| l.variants());
    let mut found = Vec::new();
    for variant in variants.filter(|v| exists(v.syntax())) {
        let Some(list) = variant.fields() else {
            continue;
        };
        if list.types().next().is_some() {
            found.extend(list.types().map(|t| node_span(file, t.syntax())));
        } else {
            let kept = list.fields().filter(|f| exists(f.syntax()));
            found.extend(kept.map(|f| span(f.ty(), f.syntax())));
        }
    }
    found
}

/// Moves what was found in generated text to the `@derive` that wrote it, and
/// notes the expansion. Warnings there are dropped, and errors that follow
/// from a field lacking the trait.
pub(crate) fn relocate(cx: &Cx<'_>, report: &mut Report) {
    let map = def_map(cx, ());
    if map.derives.is_empty() {
        return;
    }
    let of = |file: FileId| {
        let mut generated = map.derives.iter().filter(|d| d.body.is_none());
        generated.find(|d| d.file == file)
    };
    let explained: Vec<Span> = report
        .diagnostics
        .iter()
        .filter(|d| d.code == Code::E3111)
        .flat_map(|d| d.secondary.iter().map(|label| label.span))
        .collect();
    let (mut errors, mut warnings) = (0, 0);
    report.diagnostics.retain_mut(|diag| {
        let labels = diag.secondary.iter().chain(&diag.related);
        let mut labelled = labels.filter_map(|label| of(label.span.file));
        let primary = of(diag.primary.span.file);
        let expanded = primary.or_else(|| labelled.next());
        diag.secondary.retain(|label| of(label.span.file).is_none());
        diag.related.retain(|label| of(label.span.file).is_none());
        diag.suggestions
            .retain(|s| s.edits.iter().all(|e| of(e.span.file).is_none()));
        if let Some(derived) = primary {
            if diag.severity != Severity::Error {
                warnings += 1;
                return false;
            }
            if explained.contains(&derived.at) {
                errors += 1;
                return false;
            }
            diag.primary.span = derived.at;
            diag.primary.text = "required by this derive".to_string();
        }
        if let Some(derived) = expanded {
            diag.chain.push(ChainStep {
                span: derived.at,
                text: format!("in this expansion of `@derive({})`", derived.trait_name),
            });
        }
        true
    });
    report.errors = report.errors.saturating_sub(errors);
    report.warnings = report.warnings.saturating_sub(warnings);
}

/// A generated file that the collector declares.
pub(crate) struct Requested {
    pub file: FileId,
    pub at: Span,
    pub trait_name: Symbol,
    pub body: Option<DefId>,
}

/// The trait `path` names in `module`.
fn derivable_trait(
    cx: &Cx<'_>,
    map: &DefMap,
    module: usize,
    path: &str,
    used: &mut Vec<u32>,
) -> Option<DefId> {
    let segments: Vec<Symbol> = path.split('.').map(intern).collect();
    let found = map
        .resolve(module, &segments, &mut |import| used.push(import))
        .ok()?;
    let Entity::Def(def) = found.entity else {
        return None;
    };
    let data = map.def(def).filter(|d| d.kind == DefKind::Trait)?;
    ast_node(cx, data.ast)?;
    Some(def)
}

/// The module whose view of the fields of `of` the body of `method` takes. A
/// `@derivable` body looking at its `Self` takes that of the module deriving
/// it; any other takes its own.
pub fn asking_module(cx: &Cx<'_>, map: &DefMap, method: DefId, args: &[Ty], of: Ty) -> usize {
    let own = map.def(method).map_or(0, |d| d.module);
    let deriving = || {
        let Ty::Adt(def, _) = of else {
            return None;
        };
        let data = map.def(method)?;
        let trait_ = data.owner?;
        let derivable = ast_node(cx, data.ast).is_some_and(|n| marked_derivable(&n));
        if args.first() != Some(&of) || !derivable {
            return None;
        }
        let mut blocks = map.conformances();
        let block = blocks.find(|block| {
            // Every argument tells blocks of one generic trait apart.
            takes_bodies(cx, map, block.def)
                && crate::traits::conformance(cx, block.def).is_some_and(|c| {
                    let mut head = c.args.as_slice().iter().zip(args);
                    c.trait_ == trait_
                        && matches!(c.args.as_slice().first(), Some(&Ty::Adt(own, _)) if own == def)
                        && head.all(|(&pattern, &ty)| fits(pattern, ty))
                })
        })?;
        Some(block.module)
    };
    deriving().unwrap_or(own)
}

/// Whether `ty` is an instance of `pattern`, whose parameters take any type.
fn fits(pattern: Ty, ty: Ty) -> bool {
    use std::mem::discriminant;
    if matches!(pattern, Ty::Param(_)) {
        return true;
    }
    let (Some(wanted), Some(given)) = (pattern.arguments(), ty.arguments()) else {
        return pattern == ty;
    };
    let same_head = match (pattern, ty) {
        (Ty::Adt(a, _), Ty::Adt(b, _)) => a == b,
        _ => discriminant(&pattern) == discriminant(&ty),
    };
    let (wanted, given) = (wanted.as_slice(), given.as_slice());
    same_head && wanted.len() == given.len() && wanted.iter().zip(given).all(|(&p, &g)| fits(p, g))
}

/// Whether a conformance takes the `@derivable` bodies of its trait: a derive
/// added it, or it is written `@derive extend`.
pub(crate) fn takes_bodies(cx: &Cx<'_>, map: &DefMap, block: DefId) -> bool {
    if map.body_derive(block).is_some() {
        return true;
    }
    let written = map.def(block).and_then(|d| ast_node(cx, d.ast));
    written
        .and_then(ast::ExtendItem::cast)
        .is_some_and(|item| item.attrs().any(|a| attr_name(&a) == "derive"))
}

/// Whether a function is marked `@derivable`.
pub(crate) fn marked_derivable(node: &SyntaxNode) -> bool {
    let mut attrs = node.children().filter_map(ast::Attr::cast);
    attrs.any(|a| attr_name(&a) == "derivable")
}

/// Why a trait cannot be derived, if it cannot. This reads syntax alone,
/// because the definitions are still being collected.
fn underivable(cx: &Cx<'_>, map: &DefMap, trait_: DefId) -> Option<String> {
    let data = map.def(trait_)?;
    let item = ast_node(cx, data.ast).and_then(ast::TraitItem::cast)?;
    if item.unsafe_token().is_some() {
        return Some("an `unsafe trait` states what its author checks".to_string());
    }
    let node = |def: DefId| map.def(def).and_then(|d| ast_node(cx, d.ast));
    for &(name, method) in &data.methods {
        let body = node(method)
            .and_then(ast::FnItem::cast)
            .and_then(|f| f.body());
        if body.is_none() {
            return Some(format!("`{name}` has no `@derivable` body"));
        }
    }
    for &(name, item) in &data.assoc {
        let Some(node) = node(item) else {
            continue;
        };
        let given = ast::AssocType::cast(node.clone()).is_some_and(|t| t.ty().is_some())
            || ast::AssocConst::cast(node).is_some_and(|c| c.value().is_some());
        if !given {
            return Some(format!("`{name}` has no default"));
        }
    }
    None
}

/// What is wrong with deriving a trait for a declaration, if anything.
fn refuses(node: &SyntaxNode, config: BuildConfig, file: FileId, name: &str) -> Option<Diag> {
    let item = ast::EnumItem::cast(node.clone());
    let at = |node: &SyntaxNode| node_span(file, node);
    match name {
        "Display" => {
            let Some(item) = item else {
                return Some(crate::report::error(
                    Code::E3110,
                    at(node),
                    "`Display` is derived only for an enum whose variants have no payload",
                    "The text of a struct is written by hand.",
                    "write `extend T: Display`, or derive `Debug`",
                ));
            };
            let variants = item.variants().into_iter().flat_map(|l| l.variants());
            let mut kept = variants.filter(|v| when::exists(config, file, v.syntax()));
            let carrying = kept.find(|v| v.fields().is_some())?;
            Some(crate::report::error(
                Code::E3113,
                at(carrying.syntax()),
                format!(
                    "`Display` cannot be derived: `{}` has a payload",
                    carrying.name_or_missing()
                ),
                "A derived `Display` writes the name of a variant.",
                "write `extend T: Display`, or derive `Debug`",
            ))
        }
        "Default" => {
            let item = item?;
            let variants = item.variants().into_iter().flat_map(|l| l.variants());
            let marked: Vec<ast::Variant> = variants
                .filter(|v| when::exists(config, file, v.syntax()))
                .filter(|v| v.attrs().any(|a| attr_name(&a) == "default"))
                .collect();
            if matches!(&marked[..], [one] if one.fields().is_none()) {
                return None;
            }
            Some(crate::report::error(
                Code::E3112,
                at(item.name()?.syntax()),
                "a derived `Default` needs exactly one unit variant marked `@default`",
                "The default value of an enum is a variant that is named.",
                "mark one variant without payload `@default`",
            ))
        }
        _ => None,
    }
}

/// The diagnostic for a name of `@derive` that no generator of `std` has.
fn not_derivable(cx: &Cx<'_>, map: &DefMap, module: usize, path: &str, at: Span) -> Diag {
    if WITHOUT_GENERATOR.contains(&path) {
        return crate::report::unsupported(at, &format!("deriving `{path}`"));
    }
    let segments: Vec<Symbol> = path.split('.').map(intern).collect();
    let found = map.resolve(module, &segments, &mut |_| {}).ok();
    let function = found.and_then(|binding| match binding.entity {
        Entity::Def(def) => map.def(def).filter(|d| d.kind == DefKind::Function),
        _ => None,
    });
    let generator = function.is_some_and(|data| {
        ast_node(cx, data.ast)
            .and_then(ast::FnItem::cast)
            .is_some_and(|f| f.attrs().any(|a| attr_name(&a) == "derive_fn"))
    });
    if generator {
        crate::report::error(
            Code::E6091,
            at,
            format!("the generator `{path}` is in the package that uses it"),
            "A generator is compiled before the packages it expands.",
            "move the generator to another package, or write the `extend` block by hand",
        )
    } else if function.is_some() || segments.len() > 1 {
        crate::report::error(
            Code::E6092,
            at,
            format!("`{path}` is not a derive generator"),
            "A generator is `@derive_fn fn name(input: DeriveInput) -> DeriveOutput`.",
            "name a derivable trait",
        )
    } else {
        crate::report::error(
            Code::E3110,
            at,
            format!("`{path}` cannot be derived"),
            "The derivable traits are a fixed set.",
            "write an `extend` block by hand",
        )
    }
}

/// The files to declare for the `@derive`s of the struct or enum `of`,
/// reporting the names that cannot be derived.
pub(crate) fn requested(
    cx: &Cx<'_>,
    map: &DefMap,
    module: usize,
    ast: AstId,
    of: DefId,
    used: &mut Vec<u32>,
) -> Vec<Requested> {
    let Some(node) = ast_node(cx, ast) else {
        return Vec::new();
    };
    let file = cx.lookup(ast).file;
    let config = build_config(cx);
    let report = |diag: Diag| {
        cx.diags(|sink| {
            diag.emit(sink);
        });
    };
    let attrs = node.children().filter_map(ast::Attr::cast);
    let named = attrs
        .filter(|a| attr_name(a) == "derive")
        .flat_map(|a| a.args().collect::<Vec<_>>());
    let mut found = Vec::new();
    for (index, arg) in named.enumerate() {
        let at = node_span(file, arg.syntax());
        let path = source_of(arg.syntax());
        let std_module = DERIVABLE.iter().find(|(name, _)| *name == path);
        // A trait of the program is derived from its own bodies, whatever its
        // name.
        let own = derivable_trait(cx, map, module, &path, used)
            .filter(|&def| std_module.is_none_or(|&(name, m)| map.std_item(m, name) != Some(def)));
        let (Some(&(name, _)), None) = (std_module, own) else {
            let Some(body) = own else {
                report(not_derivable(cx, map, module, &path, at));
                continue;
            };
            match underivable(cx, map, body) {
                Some(reason) => report(crate::report::error(
                    Code::E3110,
                    at,
                    format!("`{path}` cannot be derived: {reason}"),
                    "A derived conformance takes the `@derivable` body of each method \
                     that has no default.",
                    "write an `extend` block by hand",
                )),
                None => found.push(Requested {
                    file,
                    at,
                    trait_name: intern(&path),
                    body: Some(body),
                }),
            }
            continue;
        };
        if let Some(diag) = refuses(&node, config, file, name) {
            report(diag.secondary(at, "required by this derive"));
            continue;
        }
        let output = derive_output(cx, (ast, intern(name)));
        if !output.errors.is_empty() {
            let spans = field_spans(cx, map, of);
            for (message, field) in &output.errors {
                let at = field
                    .and_then(|f| spans.get(f as usize).copied())
                    .unwrap_or(at);
                report(crate::report::error(
                    Code::E6090,
                    at,
                    message.to_string(),
                    "A generator refuses what it cannot write code for.",
                    "change the declaration, or write the `extend` block by hand",
                ));
            }
            continue;
        }
        let generated = cx.file_id(generated_path(ast, index, name));
        let Some(parsed) = parse_file(cx, generated) else {
            continue;
        };
        if parsed.has_errors() {
            mote_base::ice!("the generator of `{name}` wrote text that does not parse");
        }
        found.push(Requested {
            file: generated,
            at,
            trait_name: intern(name),
            body: None,
        });
    }
    found
}
