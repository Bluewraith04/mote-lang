//! The values the reflection built-ins give: `Type`, `TypeInfo` and its parts.

use std::sync::{LazyLock, Mutex};

use mote_base::FxHashMap;
use mote_db::Cx;
use mote_db::syntax::ast_node;
use mote_syntax::ast::{self, AstNode, HasAttrs};

use crate::comptime::{ConstValue, has_indirections};
use crate::config::build_config;
use crate::defs::{DefMap, Vis};
use crate::derive::{display_of, doc_of, meta_of};
use crate::generics::{adt_instance, argument_names, type_name};
use crate::sig::{AdtSig, Shape, VariantSig};
use crate::ty::{DefId, FloatTy, IntTy, Ty, TyList};
use crate::when;

/// The types that compile time code holds as `Type` values, by number.
#[derive(Default)]
struct Numbered {
    types: Vec<Ty>,
    numbers: FxHashMap<Ty, u64>,
}

static NUMBERED: LazyLock<Mutex<Numbered>> = LazyLock::new(Mutex::default);

/// The number of a type, the same for the life of the process.
pub fn type_number(ty: Ty) -> u64 {
    let mut known = NUMBERED.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(&number) = known.numbers.get(&ty) {
        return number;
    }
    let number = known.types.len() as u64 + 1;
    known.types.push(ty);
    known.numbers.insert(ty, number);
    number
}

/// The type a number stands for.
pub fn numbered_type(number: u64) -> Option<Ty> {
    let known = NUMBERED.lock().unwrap_or_else(|e| e.into_inner());
    let at = usize::try_from(number.checked_sub(1)?).ok()?;
    known.types.get(at).copied()
}

/// What the layout of a type says: its size, alignment and the offsets of the
/// fields of each variant.
#[derive(Clone, Debug, Default)]
pub struct Placed {
    pub size: u64,
    pub align: u64,
    pub offsets: Vec<Vec<u64>>,
}

/// Where reflection happens: what it sees depends on the module it is in.
pub struct Reflect<'a, 'db> {
    pub cx: &'a Cx<'db>,
    pub map: &'a DefMap,
    /// The module of the code that asks.
    pub from: usize,
    pub placed: Placed,
}

/// `TypeKind`, with every variant so that the positions match.
#[expect(dead_code)]
#[derive(Clone, Copy)]
enum Kind {
    Null,
    Bool,
    Char,
    Int,
    Float,
    String,
    StrSlice,
    Struct,
    Class,
    Enum,
    Tuple,
    Array,
    Option,
    Result,
    List,
    Map,
    Set,
    Bytes,
    Box,
    Slice,
    MutSlice,
    Simd,
    Fn,
    Dyn,
    Weak,
    Pointer,
    Other,
}

/// The types of `std` with a kind of their own.
const NAMED: [(&str, &str, Kind); 9] = [
    ("option", "Option", Kind::Option),
    ("result", "Result", Kind::Result),
    ("list", "List", Kind::List),
    ("list", "Slice", Kind::Slice),
    ("list", "MutSlice", Kind::MutSlice),
    ("map", "Map", Kind::Map),
    ("set", "Set", Kind::Set),
    ("bytes", "Bytes", Kind::Bytes),
    ("boxed", "Box", Kind::Box),
];

fn text(value: &str) -> ConstValue {
    ConstValue::Str(value.into())
}

fn int(value: u64) -> ConstValue {
    ConstValue::Int(value.into())
}

fn optional(value: Option<ConstValue>) -> ConstValue {
    match value {
        Some(value) => ConstValue::Variant(0, vec![value]),
        None => ConstValue::Variant(1, Vec::new()),
    }
}

/// The syntax of each field and variant of a declaration that exists in this
/// build.
struct Written {
    meta: Vec<ConstValue>,
    doc: String,
    fields: Vec<Noted>,
    variants: Vec<(Noted, bool, Vec<Noted>)>,
}

#[derive(Default)]
struct Noted {
    meta: Vec<ConstValue>,
    doc: String,
    /// `@default` and `@display`, which only a variant has.
    is_default: bool,
    display: Option<ConstValue>,
}

impl Noted {
    fn of(node: &(impl HasAttrs + ast::HasDocComments)) -> Noted {
        Noted {
            meta: meta_of(node),
            doc: doc_of(node),
            is_default: node.attrs().any(|a| when::attr_name(&a) == "default"),
            display: display_of(node),
        }
    }
}

impl Reflect<'_, '_> {
    fn written(&self, def: DefId) -> Option<Written> {
        let data = self.map.def(def)?;
        let node = ast_node(self.cx, data.ast)?;
        let file = self.cx.lookup(data.ast).file;
        let config = build_config(self.cx);
        let exists = |node: &mote_syntax::SyntaxNode| when::exists(config, file, node);
        let named = |list: ast::FieldList| -> Vec<Noted> {
            let kept = list.fields().filter(|f| exists(f.syntax()));
            kept.map(|f| Noted::of(&f)).collect()
        };
        if let Some(s) = ast::StructItem::cast(node.clone()) {
            let fields = match (s.fields(), s.tuple_fields()) {
                (Some(list), _) => named(list),
                (None, Some(list)) => {
                    let kept = list.fields().filter(|f| exists(f.syntax()));
                    kept.map(|f| Noted::of(&f)).collect()
                }
                (None, None) => Vec::new(),
            };
            return Some(Written {
                meta: meta_of(&s),
                doc: doc_of(&s),
                fields,
                variants: Vec::new(),
            });
        }
        if let Some(c) = ast::ClassItem::cast(node.clone()) {
            return Some(Written {
                meta: meta_of(&c),
                doc: doc_of(&c),
                fields: c.fields().map_or_else(Vec::new, |list| {
                    let kept = list.fields().filter(|f| exists(f.syntax()));
                    kept.map(|f| Noted::of(&f)).collect()
                }),
                variants: Vec::new(),
            });
        }
        let e = ast::EnumItem::cast(node)?;
        let listed = e.variants().into_iter().flat_map(|l| l.variants());
        let variants = listed
            .filter(|v| exists(v.syntax()))
            .map(|v| {
                let explicit = v.discr().and_then(|d| d.value()).is_some();
                let fields = v.fields().map(|list| {
                    if list.types().next().is_some() {
                        list.types().map(|_| Noted::default()).collect()
                    } else {
                        let kept = list.fields().filter(|f| exists(f.syntax()));
                        kept.map(|f| Noted::of(&f)).collect()
                    }
                });
                let fields = fields.unwrap_or_default();
                (Noted::of(&v), explicit, fields)
            })
            .collect();
        Some(Written {
            meta: meta_of(&e),
            doc: doc_of(&e),
            fields: Vec::new(),
            variants,
        })
    }

    fn adt(&self, ty: Ty) -> Option<(DefId, std::sync::Arc<AdtSig>)> {
        let Ty::Adt(def, args) = ty else {
            return None;
        };
        Some((def, adt_instance(self.cx, (def, args))?))
    }

    /// The `FieldInfo`s of one variant that are visible where they are asked
    /// for.
    fn field_values(
        &self,
        def: DefId,
        variant: &VariantSig,
        noted: &[Noted],
        offsets: Option<&Vec<u64>>,
        of_enum: bool,
    ) -> Vec<ConstValue> {
        let module = self.map.def(def).map_or(0, |d| d.module);
        let tuple = self.map.is_tuple(def);
        let visible = variant
            .fields
            .iter()
            .enumerate()
            .filter(|(_, f)| of_enum || tuple || self.map.visible(f.vis, module, self.from));
        visible
            .map(|(at, field)| {
                let noted = noted.get(at);
                let offset = offsets.and_then(|o| o.get(at)).copied().unwrap_or(0);
                // A tuple is named by positions.
                let name = if tuple || variant.shape == Shape::Tuple {
                    at.to_string()
                } else {
                    field.name.as_str().to_string()
                };
                let public = of_enum || tuple || field.vis == Vis::Public;
                ConstValue::Struct(vec![
                    text(&name),
                    int(at as u64),
                    ConstValue::Type(field.ty),
                    int(offset),
                    ConstValue::Bool(public),
                    ConstValue::Bool(false),
                    ConstValue::List(noted.map(|n| n.meta.clone()).unwrap_or_default()),
                    text(noted.map_or("", |n| n.doc.as_str())),
                ])
            })
            .collect()
    }

    /// The fields of a struct or tuple.
    pub fn fields(&self, ty: Ty) -> Vec<ConstValue> {
        let Some((def, adt)) = self.adt(ty).filter(|(_, adt)| !adt.is_enum) else {
            return Vec::new();
        };
        let written = self.written(def);
        let noted = written.as_ref().map_or(&[][..], |w| &w.fields);
        self.field_values(
            def,
            &adt.variants[0],
            noted,
            self.placed.offsets.first(),
            false,
        )
    }

    /// The variants of an enum.
    pub fn variants(&self, ty: Ty) -> Vec<ConstValue> {
        let Some((def, adt)) = self.adt(ty).filter(|(_, adt)| adt.is_enum) else {
            return Vec::new();
        };
        let written = self.written(def);
        adt.variants
            .iter()
            .enumerate()
            .map(|(at, variant)| {
                let noted = written.as_ref().and_then(|w| w.variants.get(at));
                let explicit = noted.is_some_and(|(_, explicit, _)| *explicit);
                let discr =
                    explicit.then_some(ConstValue::Int(variant.discriminant as u64 as u128));
                let fields = noted.map_or(&[][..], |(_, _, fields)| fields);
                let offsets = self.placed.offsets.get(at);
                ConstValue::Struct(vec![
                    text(variant.name.as_str()),
                    int(at as u64),
                    optional(discr),
                    ConstValue::List(self.field_values(def, variant, fields, offsets, true)),
                    ConstValue::List(noted.map(|n| n.0.meta.clone()).unwrap_or_default()),
                    text(noted.map_or("", |n| n.0.doc.as_str())),
                    ConstValue::Bool(noted.is_some_and(|n| n.0.is_default)),
                    optional(noted.and_then(|n| n.0.display.clone())),
                ])
            })
            .collect()
    }

    fn kind(&self, ty: Ty) -> Kind {
        match ty {
            Ty::Null => Kind::Null,
            Ty::Bool => Kind::Bool,
            Ty::Char => Kind::Char,
            Ty::Int(_) => Kind::Int,
            Ty::Float(_) => Kind::Float,
            Ty::String => Kind::String,
            Ty::StrSlice => Kind::StrSlice,
            Ty::Adt(def, _) => {
                if self.map.is_tuple(def) {
                    return Kind::Tuple;
                }
                if self.map.array_def() == Some(def) {
                    return Kind::Array;
                }
                let named = NAMED
                    .iter()
                    .find(|(module, name, _)| self.map.std_item(module, name) == Some(def));
                match named {
                    Some(&(_, _, kind)) => kind,
                    None if self.adt(ty).is_some_and(|(_, adt)| adt.is_enum) => Kind::Enum,
                    None => Kind::Struct,
                }
            }
            _ => Kind::Other,
        }
    }

    /// The name of a type; one declared in a body has no mark of its place.
    fn reflected_name(&self, ty: Ty) -> String {
        if let Ty::Adt(def, args) = ty
            && let Some(data) = self.map.def(def)
            && let Some((around, _)) = data.local
            && let Some(around) = self.map.def(around)
        {
            let args = argument_names(self.map, args);
            return format!("{}.{}{args}", self.map.path(around), data.name);
        }
        type_name(self.map, ty)
    }

    /// The `TypeInfo` of a type.
    pub fn type_info(&self, ty: Ty) -> ConstValue {
        let kind = self.kind(ty);
        let pointer = u64::from(build_config(self.cx).target.spec().pointer_width);
        let (bits, signed) = match ty {
            Ty::Int(int) => {
                let bits = match int {
                    IntTy::I8 | IntTy::U8 => 8,
                    IntTy::I16 | IntTy::U16 => 16,
                    IntTy::I32 | IntTy::U32 => 32,
                    IntTy::I64 | IntTy::U64 => 64,
                    IntTy::I128 | IntTy::U128 => 128,
                    IntTy::ISize | IntTy::USize => pointer,
                };
                (bits, int.signed())
            }
            Ty::Float(FloatTy::F32) => (32, false),
            Ty::Float(FloatTy::F64) => (64, false),
            _ => (0, false),
        };
        let arguments = match ty {
            Ty::Adt(_, args) => args,
            _ => TyList::EMPTY,
        };
        let types: Vec<Ty> = arguments
            .as_slice()
            .iter()
            .copied()
            .filter(|t| !matches!(t, Ty::Len(..)))
            .collect();
        let holds_one = matches!(
            kind,
            Kind::Option | Kind::Array | Kind::List | Kind::Slice | Kind::MutSlice | Kind::Box
        );
        let element = types.first().filter(|_| holds_one);
        let meta = match ty {
            Ty::Adt(def, _) => self.written(def).map(|w| (w.meta, w.doc)),
            _ => None,
        };
        let (meta, doc) = meta.unwrap_or_default();
        ConstValue::Struct(vec![
            ConstValue::Variant(kind as u32, Vec::new()),
            text(&self.reflected_name(ty)),
            int(self.placed.size),
            int(self.placed.align),
            ConstValue::Bool(has_indirections(self.cx, ty)),
            // No type of the language is move only.
            ConstValue::Bool(true),
            int(bits),
            ConstValue::Bool(signed),
            ConstValue::List(types.iter().map(|&t| ConstValue::Type(t)).collect()),
            optional(element.map(|&t| ConstValue::Type(t))),
            ConstValue::List(self.fields(ty)),
            ConstValue::List(self.variants(ty)),
            ConstValue::List(meta),
            text(&doc),
        ])
    }
}
