//! Sizes, alignments, field offsets, tags and niches of types on a target.
//!
//! This crate is the one place that computes them; [`layout_of`] is the query.

mod aggregate;
mod layout;

use std::sync::Arc;

use mote_base::{Code, Diag, Target, TargetSpec};
use mote_db::{Cx, Participant, query};
use mote_types::sig::{AdtSig, name_span};
use mote_types::ty::{DefId, FloatTy, IntTy};
use mote_types::{DefMap, Ty, TyList, adt_instance, def_map};

pub use layout::{Abi, Fields, Layout, Niche, Scalar, ScalarKind, Variant, Variants};

/// The largest size a value has on a target.
pub fn max_size(spec: TargetSpec) -> u64 {
    u64::MAX >> (65 - u32::from(spec.pointer_width))
}

/// A value that is one scalar.
fn scalar(value: Scalar) -> Layout {
    Layout {
        size: value.size(),
        align: value.size(),
        abi: Abi::Scalar(value),
        niche: (value.spare() > 0).then_some(Niche {
            offset: 0,
            scalar: value,
        }),
        ..aggregate::empty(false)
    }
}

fn integer(int: IntTy, spec: TargetSpec) -> Scalar {
    let bits = match int {
        IntTy::ISize | IntTy::USize => u32::from(spec.pointer_width),
        _ => int.bits(),
    };
    Scalar::full(
        ScalarKind::Int {
            signed: int.signed(),
        },
        bits,
    )
}

/// A thin pointer that is never null.
fn pointer(spec: TargetSpec) -> Scalar {
    let bits = u32::from(spec.pointer_width);
    let full = Scalar::full(ScalarKind::Pointer, bits);
    Scalar {
        valid: (1, full.valid.1),
        ..full
    }
}

/// The layout of a type that names no struct or enum.
fn primitive(ty: Ty, spec: TargetSpec) -> Layout {
    let unsigned = ScalarKind::Int { signed: false };
    match ty {
        Ty::Null => aggregate::empty(false),
        Ty::Never => aggregate::empty(true),
        Ty::Bool => scalar(Scalar {
            kind: unsigned,
            bits: 8,
            valid: (0, 1),
        }),
        Ty::Char => scalar(Scalar {
            kind: unsigned,
            bits: 32,
            valid: (0, u128::from(u32::from(char::MAX))),
        }),
        Ty::Int(int) => scalar(integer(int, spec)),
        Ty::Float(FloatTy::F32) => scalar(Scalar::full(ScalarKind::Float, 32)),
        Ty::Float(FloatTy::F64) => scalar(Scalar::full(ScalarKind::Float, 64)),
        // The handle of a heap buffer.
        Ty::String => scalar(pointer(spec)),
        // A length and the address of the first byte.
        Ty::StrSlice => {
            let parts = [integer(IntTy::I64, spec), pointer(spec)].map(|s| Arc::new(scalar(s)));
            aggregate::structure(&parts, max_size(spec)).expect("two words fit every target")
        }
        // A code pointer, never null, and an environment pointer.
        Ty::Fn(..) => {
            let env = Scalar::full(ScalarKind::Pointer, u32::from(spec.pointer_width));
            let parts = [pointer(spec), env].map(|s| Arc::new(scalar(s)));
            aggregate::structure(&parts, max_size(spec)).expect("two words fit every target")
        }
        // A vtable address, never null, and a data address.
        Ty::Dyn(..) => {
            let parts = [pointer(spec), pointer(spec)].map(|s| Arc::new(scalar(s)));
            aggregate::structure(&parts, max_size(spec)).expect("two words fit every target")
        }
        // The addresses of what a closure captures, or the address of the
        // object that holds the captured values.
        Ty::Closure(..) => {
            let count = mote_types::callable::closure(ty)
                .map_or(0, |c| if c.owning { 1 } else { c.captures.len() });
            let parts: Vec<_> = (0..count)
                .map(|_| Arc::new(scalar(pointer(spec))))
                .collect();
            aggregate::structure(&parts, max_size(spec))
                .expect("the captures of one closure fit every target")
        }
        Ty::Adt(..)
        | Ty::Param(_)
        | Ty::Proj(..)
        | Ty::Var(_)
        | Ty::Len(..)
        | Ty::Code(..)
        | Ty::Expr(..)
        | Ty::Error => {
            mote_base::ice!("the layout of {ty:?} was asked for")
        }
    }
}

/// Reports a type that does not fit the target.
fn too_large(cx: &Cx<'_>, def: DefId, adt: &AdtSig, at: aggregate::Overflow, spec: TargetSpec) {
    let map = def_map(cx, ());
    let (Some(data), Some(span)) = (map.def(def), name_span(cx, &map, def)) else {
        mote_base::ice!("a type without a declaration has a layout");
    };
    let variant = &adt.variants[at.variant];
    let owner = if adt.is_enum {
        format!("{}.{}", data.name, variant.name)
    } else {
        data.name.to_string()
    };
    let field = variant.fields[at.field].name;
    let diag = Diag::error(
        Code::E7107,
        format!("`{}` is too large for {}", data.name, spec.triple),
    )
    .primary(
        span,
        format!("the field `{owner}.{field}` passes the limit"),
    )
    .rule(format!(
        "A value takes at most {} bytes on this target.",
        max_size(spec)
    ))
    .help("hold the large part in a collection");
    cx.diags(|sink| {
        diag.emit(sink);
    });
}

/// The layout of `[element; length]`, `None` if it is too large.
fn array(cx: &Cx<'_>, def: DefId, args: TyList, target: Target) -> Option<Layout> {
    let &[element, Ty::Len(length, _)] = args.as_slice() else {
        mote_base::ice!("an array without an element and a length");
    };
    let element = layout_of(cx, (element, target))?;
    let spec = target.spec();
    let layout = aggregate::array(&element, length, max_size(spec));
    if layout.is_none() {
        let map = def_map(cx, ());
        let Some(span) = name_span(cx, &map, def) else {
            mote_base::ice!("the array type has no declaration");
        };
        let diag = Diag::error(
            Code::E7107,
            format!(
                "an array of {length} elements is too large for {}",
                spec.triple
            ),
        )
        .primary(span, "an array of this type passes the limit")
        .rule(format!(
            "A value takes at most {} bytes on this target.",
            max_size(spec)
        ))
        .help("use a smaller length");
        cx.diags(|sink| {
            diag.emit(sink);
        });
    }
    layout
}

/// The layout of one instance of a struct or enum, `None` if it is too large.
fn adt(cx: &Cx<'_>, def: DefId, args: TyList, target: Target) -> Option<Layout> {
    if def_map(cx, ()).array_def() == Some(def) {
        return array(cx, def, args, target);
    }
    let spec = target.spec();
    if def_map(cx, ()).is_class(def) {
        return Some(scalar(pointer(spec)));
    }
    // A signature that needs its own layout has none, and was reported.
    let adt = adt_instance(cx, (def, args))?;
    if adt.is_c_like() {
        let discriminants: Vec<i128> = adt.variants.iter().map(|v| v.discriminant).collect();
        return Some(aggregate::c_like(&discriminants));
    }
    of_fields(cx, def, &adt, target)
}

/// The layout of the fields of a struct, or of the variants of an enum.
fn of_fields(cx: &Cx<'_>, def: DefId, adt: &AdtSig, target: Target) -> Option<Layout> {
    let spec = target.spec();
    // Every field is read, so each one that is too large is reported.
    let variants: Vec<Vec<Option<Arc<Layout>>>> = adt
        .variants
        .iter()
        .map(|variant| {
            let fields = variant.fields.iter();
            fields.map(|f| layout_of(cx, (f.ty, target))).collect()
        })
        .collect();
    let mut variants: Vec<Vec<Arc<Layout>>> = variants
        .into_iter()
        .map(|fields| fields.into_iter().collect())
        .collect::<Option<_>>()?;
    let max = max_size(spec);
    let layout = if adt.is_enum {
        aggregate::enumeration(&variants, max)
    } else {
        aggregate::structure(&variants.remove(0), max)
    };
    layout.map_err(|at| too_large(cx, def, adt, at, spec)).ok()
}

/// What two structs of `std.mem` change in the layout of their one field.
fn of_std(map: &DefMap, def: DefId, mut layout: Layout) -> Layout {
    if map.std_item("mem", "MaybeUninit") == Some(def) {
        // The bytes may be anything, so none of them marks a variant.
        layout.niche = None;
    } else if map.std_item("mem", "CacheAligned") == Some(def) {
        let size = layout.size.next_multiple_of(CACHE_LINE.max(layout.align));
        if size > layout.size {
            layout.padding.push(layout.size..size);
        }
        layout.size = size;
        layout.align = layout.align.max(CACHE_LINE);
        layout.abi = Abi::Aggregate;
    }
    layout
}

/// The bytes of a cache line.
const CACHE_LINE: u64 = 64;

/// A layout that needs itself has none; whatever asked for it reports the cycle.
fn layout_of_itself(_: &Cx<'_>, _: (Ty, Target), _: &[Participant]) -> Option<Arc<Layout>> {
    None
}

query! {
    /// The layout of a type on a target.
    ///
    /// `None` stands for a type that was reported as too large. The type is one
    /// of a package that checks without errors.
    pub struct LayoutOf as fn layout_of(cx, key: (Ty, Target)) -> Option<Arc<Layout>>,
    recover = layout_of_itself
    {
        let (ty, target) = key;
        let layout = match def_map(cx, ()).represented(ty) {
            Ty::Adt(def, args) => adt(cx, def, args, target)
                .map(|layout| of_std(&def_map(cx, ()), def, layout)),
            ty => Some(primitive(ty, target.spec())),
        };
        layout.map(Arc::new)
    }
}

query! {
    /// The layout of the fields of one instance of a class, which follow the
    /// header of the object. `None` stands for one that is too large.
    pub struct PayloadLayout as fn payload_layout(cx, key: (DefId, TyList, Target)) -> Option<Arc<Layout>>,
    recover = payload_of_itself
    {
        let (def, args, target) = key;
        let adt = adt_instance(cx, (def, args))?;
        of_fields(cx, def, &adt, target).map(Arc::new)
    }
}

fn payload_of_itself(
    _: &Cx<'_>,
    _: (DefId, TyList, Target),
    _: &[Participant],
) -> Option<Arc<Layout>> {
    None
}
