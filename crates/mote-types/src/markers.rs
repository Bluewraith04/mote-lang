//! The layout markers of `std.mem`: what a block that gives one may declare.

use mote_base::{Code, Diag, Span};
use mote_db::Cx;
use mote_syntax::ast::{self, AstNode, HasAttrs};

use crate::copy::{declared_move_only, implements_drop};
use crate::defs::{DefData, DefMap};
use crate::generics::{adt_instance, generics_of};
use crate::report::error;
use crate::sig::declaration;
use crate::solve::{holds, resolve};
use crate::traits::{Conformance, Predicate, conformance, elaborate, predicates_of};
use crate::ty::{DefId, Ty, TyList};

/// A trait that says what the bytes of a type are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Marker {
    FromBytes,
    IntoBytes,
    TryFromBytes,
    Unaligned,
    Pod,
}

impl Marker {
    pub const ALL: [Marker; 5] = [
        Marker::FromBytes,
        Marker::IntoBytes,
        Marker::TryFromBytes,
        Marker::Unaligned,
        Marker::Pod,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Marker::FromBytes => "FromBytes",
            Marker::IntoBytes => "IntoBytes",
            Marker::TryFromBytes => "TryFromBytes",
            Marker::Unaligned => "Unaligned",
            Marker::Pod => "Pod",
        }
    }

    /// The marker `trait_` is, if it is one.
    pub fn of(map: &DefMap, trait_: DefId) -> Option<Marker> {
        Marker::ALL
            .into_iter()
            .find(|marker| marker.trait_(map) == Some(trait_))
    }

    pub fn trait_(self, map: &DefMap) -> Option<DefId> {
        map.std_item("mem", self.name())
    }

    /// `ty: Marker` as a goal.
    pub fn goal(self, map: &DefMap, ty: Ty) -> Option<Predicate> {
        Some(Predicate {
            trait_: self.trait_(map)?,
            args: TyList::new(&[ty]),
            bindings: Vec::new(),
            shape: None,
        })
    }
}

/// A report that a type cannot have a marker.
fn refused(span: Span, message: String, help: &str) -> Diag {
    error(
        Code::E4205,
        span,
        message,
        "A layout marker is on a type whose bytes are what the marker says.",
        help,
    )
}

/// Checks a block that gives a marker to a struct or enum of the package.
pub(crate) fn check_block(
    cx: &Cx<'_>,
    map: &DefMap,
    block: &DefData,
    header: &Conformance,
    span: Span,
    diags: &mut Vec<Diag>,
) {
    let Some(marker) = Marker::of(map, header.trait_) else {
        return;
    };
    if map.is_std(block.module) {
        return;
    }
    if !block.methods.is_empty() || !block.assoc.is_empty() {
        diags.push(refused(
            span,
            format!(
                "the compiler writes what is in a block of `{}`",
                marker.name()
            ),
            "leave the block empty",
        ));
    }
    let self_ty = header.self_ty();
    let given_by: &[Marker] = match marker {
        Marker::FromBytes | Marker::IntoBytes => &[Marker::Pod],
        Marker::TryFromBytes => &[Marker::FromBytes, Marker::Pod],
        Marker::Unaligned | Marker::Pod => &[],
    };
    if let Some(by) = given_by.iter().find(|by| {
        by.goal(map, self_ty)
            .is_some_and(|goal| resolve(cx, &goal).is_some())
    }) {
        diags.push(error(
            Code::E3051,
            span,
            format!(
                "`{}` already gives `{}` to this type",
                by.name(),
                marker.name()
            ),
            "A trait is given to a type once.",
            "remove one of the two",
        ));
    }
    let Ty::Adt(def, args) = self_ty else {
        return;
    };
    let Some(data) = map.def(def) else {
        return;
    };
    let name = data.name;
    if map.is_class(def) || declared_move_only(cx, def) || implements_drop(cx, map, self_ty) {
        diags.push(refused(
            span,
            format!(
                "`{name}` is a class, `@move_only` or has `Drop`, so it cannot be `{}`",
                marker.name()
            ),
            "give the marker to a type that is copied",
        ));
        return;
    }
    let env = elaborate(cx, &predicates_of(cx, block.def).list);
    let Some(adt) = adt_instance(cx, (def, args)) else {
        return;
    };
    if adt.is_enum && !enum_may(cx, map, def, marker, &adt.variants) {
        diags.push(refused(
            span,
            format!("the enum `{name}` cannot be `{}`", marker.name()),
            "an enum is `IntoBytes` with `@repr` and no payload, and never `FromBytes`",
        ));
        return;
    }
    for field in adt.variants.iter().flat_map(|v| &v.fields) {
        if field.ty == Ty::Error {
            continue;
        }
        let Some(goal) = marker.goal(map, field.ty) else {
            continue;
        };
        if !holds(cx, &env, &goal) {
            diags.push(refused(
                span,
                format!(
                    "`{name}` cannot be `{}`: the field `{}` is not",
                    marker.name(),
                    field.name
                ),
                "give the marker to the type of the field or change the field",
            ));
        }
    }
}

/// Whether an enum may have a marker that its fields allow.
fn enum_may(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    marker: Marker,
    variants: &[crate::sig::VariantSig],
) -> bool {
    match marker {
        Marker::FromBytes | Marker::Pod => false,
        Marker::IntoBytes => variants.iter().all(|v| v.fields.is_empty()) && has_repr(cx, map, def),
        Marker::TryFromBytes | Marker::Unaligned => true,
    }
}

fn has_repr(cx: &Cx<'_>, map: &DefMap, def: DefId) -> bool {
    declaration(cx, map, def).is_some_and(|(_, node)| {
        ast::EnumItem::cast(node)
            .is_some_and(|item| item.attrs().any(|a| crate::when::attr_name(&a) == "repr"))
    })
}

/// The types without parameters that a block of the package says the bytes of
/// can be read, with where the block names the marker.
pub fn byte_blocks(cx: &Cx<'_>) -> Vec<(Ty, Span)> {
    let map = crate::defs::def_map(cx, ());
    let blocks = map.conformances().filter(|data| !map.is_std(data.module));
    blocks
        .filter_map(|data| {
            let header = conformance(cx, data.def)?;
            let marker = Marker::of(&map, header.trait_)?;
            if !matches!(marker, Marker::IntoBytes | Marker::Pod)
                || !generics_of(cx, data.def).params.is_empty()
            {
                return None;
            }
            if let Some(derived) = map.body_derive(data.def) {
                return Some((header.self_ty(), derived.at));
            }
            let (file, node) = declaration(cx, &map, data.def)?;
            let written = ast::ExtendItem::cast(node)?.trait_type()?;
            Some((
                header.self_ty(),
                crate::report::node_span(file, written.syntax()),
            ))
        })
        .collect()
}
