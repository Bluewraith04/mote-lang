//! `@derive`: the conformances it adds from the `@derivable` bodies of traits.

use std::sync::Arc;

use mote_base::{Code, Diag, FileId, Span, Symbol, intern};
use mote_db::Cx;
use mote_db::syntax::{AstId, ast_node};
use mote_syntax::ast::{self, AstNode, HasAttrs, HasBody, HasDocComments, HasName};
use mote_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, literals};

use crate::comptime::ConstValue;
use crate::config::{BuildConfig, build_config};
use crate::defs::{DefMap, Entity, def_map};
use crate::report::{first_token, node_span};
use crate::sig::item_signature;
use crate::traits::{Predicate, derived_arguments, elaborate, predicates_of};
use crate::ty::{DefId, DefKind, Ty, TyList};
use crate::when::{self, attr_name};

/// The derivable traits of `std`, with the module declaring each.
const DERIVABLE: [(&str, &str); 13] = [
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
];

/// The derivable traits of the language that `std` does not give.
const UNSUPPORTED: [&str; 1] = ["Arbitrary"];

/// One trait that `@derive` gives a struct or enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Derived {
    /// The struct or enum.
    pub of: DefId,
    /// The `extend` block the derive adds.
    pub extend: DefId,
    /// The name in the attribute.
    pub at: Span,
    pub trait_name: Symbol,
    /// The trait whose `@derivable` bodies the block takes.
    pub body: DefId,
}

fn text(value: &str) -> ConstValue {
    ConstValue::Str(Arc::from(value))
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

/// The value of a literal of `@(..)`, as a `MetaValue`.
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

/// The entries of every `@(..)` of a declaration, as `MetaEntry` values.
pub(crate) fn meta_of(node: &impl HasAttrs) -> Vec<ConstValue> {
    let entry = |key: &str, value| ConstValue::Struct(vec![text(key), value]);
    let mut found = Vec::new();
    for attr in node.attrs().filter(|a| a.name().is_none()) {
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

/// Reports each field of a derived type that lacks the derived trait.
pub(crate) fn check_fields(cx: &Cx<'_>) {
    let map = def_map(cx, ());
    for derived in &map.derives {
        let (name, trait_) = (derived.trait_name, derived.body);
        // The fields of a layout marker are checked with its blocks.
        if crate::markers::Marker::of(&map, trait_).is_some() {
            continue;
        }
        let signature = item_signature(cx, derived.of);
        let crate::sig::SigKind::Adt(adt) = &signature.kind else {
            continue;
        };
        if derived_arguments(cx, trait_, signature_type(cx, derived)).is_none() {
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
        let spans = field_spans(cx, &map, derived.of);
        let fields = adt.variants.iter().flat_map(|v| &v.fields);
        for (field, span) in fields.zip(spans) {
            if field.ty == Ty::Error {
                continue;
            }
            let Some(args) = derived_arguments(cx, trait_, field.ty) else {
                continue;
            };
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

/// What is wrong with a written `@derive extend` of a `std` trait, if anything.
pub(crate) fn refused_block(
    cx: &Cx<'_>,
    map: &DefMap,
    block: DefId,
    args: &[Ty],
    at: Span,
) -> Option<Diag> {
    let trait_ = crate::traits::conformance(cx, block)?.trait_;
    let &(name, _) = DERIVABLE
        .iter()
        .find(|&&(name, module)| map.std_item(module, name) == Some(trait_))?;
    // The bodies of `std` compare a type with itself.
    if matches!(name, "Eq" | "Ord") && args.get(1).is_some_and(|rhs| Some(rhs) != args.first()) {
        return Some(crate::report::error(
            Code::E3110,
            at,
            format!("`{name}` is derived only between a type and itself"),
            "A derived conformance gives each parameter of the trait its default.",
            "write the methods",
        ));
    }
    let Some(&Ty::Adt(of, _)) = args.first() else {
        return None;
    };
    let data = map.def(of)?;
    let node = ast_node(cx, data.ast)?;
    let file = cx.lookup(data.ast).file;
    let diag = refuses(&node, build_config(cx), file, name)?;
    Some(diag.secondary(at, "required by this derive"))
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

/// One trait that `@derive` asks the collector to give a type.
pub(crate) struct Requested {
    pub at: Span,
    pub trait_name: Symbol,
    pub body: DefId,
}

/// The conformances to declare for the `@derive`s of the struct or enum `of`,
/// reporting the names that cannot be derived.
pub(crate) fn requested(
    cx: &Cx<'_>,
    map: &DefMap,
    module: usize,
    ast: AstId,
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
    for arg in named {
        let at = node_span(file, arg.syntax());
        let path = source_of(arg.syntax());
        let resolved = derivable_trait(cx, map, module, &path, used);
        // A trait of `std` is named by itself, or by its bare name when
        // nothing else is; a trait of the program may have the same name.
        let of_std = DERIVABLE.iter().find(|&&(name, in_module)| match resolved {
            Some(def) => map.std_item(in_module, name) == Some(def),
            None => name == path,
        });
        let (trait_name, bodies) = match (of_std, resolved) {
            (Some(&(name, in_module)), _) => {
                if let Some(diag) = refuses(&node, config, file, name) {
                    report(diag.secondary(at, "required by this derive"));
                    continue;
                }
                // `Pod` is the two markers that make it.
                let given: &[&str] = match name {
                    "Pod" => &["FromBytes", "IntoBytes"],
                    _ => &[name],
                };
                let bodies = given.iter().filter_map(|n| map.std_item(in_module, n));
                (intern(name), bodies.collect())
            }
            (None, Some(body)) => {
                if let Some(reason) = underivable(cx, map, body) {
                    report(crate::report::error(
                        Code::E3110,
                        at,
                        format!("`{path}` cannot be derived: {reason}"),
                        "A derived conformance takes the `@derivable` body of each method \
                         that has no default.",
                        "write an `extend` block by hand",
                    ));
                    continue;
                }
                (intern(&path), vec![body])
            }
            (None, None) => {
                report(not_derivable(at, &path));
                continue;
            }
        };
        found.extend(bodies.into_iter().map(|body| Requested {
            at,
            trait_name,
            body,
        }));
    }
    found
}

/// The diagnostic for a name of `@derive` that is no trait.
fn not_derivable(at: Span, path: &str) -> Diag {
    if UNSUPPORTED.contains(&path) {
        return crate::report::unsupported(at, &format!("deriving `{path}`"));
    }
    crate::report::error(
        Code::E3110,
        at,
        format!("`{path}` cannot be derived"),
        "`@derive` takes a trait.",
        "name a trait, or write an `extend` block by hand",
    )
}
