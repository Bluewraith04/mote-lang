//! Which types are copied by use and which are moved, and which run code when
//! they are dropped.

use mote_base::{FxHashSet, Symbol};
use mote_db::{Cx, query};
use mote_syntax::ast::{self, AstNode};

use crate::defs::{DefMap, def_map};
use crate::generics::{GenericParam, adt_instance, generics_of};
use crate::lang::Lang;
use crate::sig::declaration;
use crate::solve::holds;
use crate::traits::Predicate;
use crate::ty::{DefId, Ty, TyList};

query! {
    /// Whether a struct or enum is declared `@move_only`.
    pub struct DeclaredMoveOnly as fn declared_move_only(cx, def: DefId) -> bool {
        let map = def_map(cx, ());
        let Some((_, node)) = declaration(cx, &map, def) else {
            return false;
        };
        node.children()
            .filter_map(ast::Attr::cast)
            .any(|a| crate::when::attr_name(&a) == "move_only")
    }
}

/// Whether using a place of `ty` moves it. `params` are the type parameters in
/// scope.
pub fn is_move_only(cx: &Cx<'_>, map: &DefMap, params: &[GenericParam], ty: Ty) -> bool {
    contains(cx, map, ty, &mut FxHashSet::default(), &mut |ty| match ty {
        Ty::Param(at) => params.get(at as usize).is_some_and(|p| p.maybe_copy),
        Ty::Adt(def, _) => declared_move_only(cx, def),
        _ => false,
    })
}

/// Whether dropping a value of `ty`, which names no parameter, runs code of the
/// program.
pub fn needs_drop(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> bool {
    contains(cx, map, ty, &mut FxHashSet::default(), &mut |ty| {
        implements_drop(cx, map, ty)
    })
}

/// Whether `ty` itself, apart from what it holds, implements `Drop`.
pub fn implements_drop(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> bool {
    let Some(drop) = map.lang_item(Lang::Drop) else {
        return false;
    };
    matches!(ty, Ty::Adt(def, _) if declared_move_only(cx, def))
        && holds(cx, &[], &Predicate::new(drop, &[ty]))
}

/// Whether `found` holds for `ty` or for a type it holds a value of.
fn contains(
    cx: &Cx<'_>,
    map: &DefMap,
    ty: Ty,
    seen: &mut FxHashSet<Ty>,
    found: &mut dyn FnMut(Ty) -> bool,
) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    if found(ty) {
        return true;
    }
    let Ty::Adt(def, args) = ty else {
        return false;
    };
    let mut inner = |ty: Ty| mote_base::stack_guard(|| contains(cx, map, ty, seen, found));
    if Some(def) == map.array_def() {
        return args
            .as_slice()
            .first()
            .is_some_and(|&element| inner(element));
    }
    let Some(adt) = adt_instance(cx, (def, args)) else {
        return false;
    };
    let fields = adt.variants.iter().flat_map(|v| &v.fields);
    fields.map(|f| f.ty).any(inner)
}

/// The first struct or enum in `ty` that is given a moved type for a parameter
/// that is not `?Copyable`: the name of the parameter and the type.
pub fn refused(cx: &Cx<'_>, map: &DefMap, params: &[GenericParam], ty: Ty) -> Option<(Symbol, Ty)> {
    if let Ty::Adt(def, args) = ty
        && let Some(found) = refused_arguments(cx, map, params, def, args)
    {
        return Some(found);
    }
    let list = ty.arguments()?;
    let inner = list.as_slice().iter();
    inner
        .copied()
        .find_map(|t| mote_base::stack_guard(|| refused(cx, map, params, t)))
}

/// [`refused`] of the type arguments `args` given to `def`.
pub fn refused_arguments(
    cx: &Cx<'_>,
    map: &DefMap,
    params: &[GenericParam],
    def: DefId,
    args: TyList,
) -> Option<(Symbol, Ty)> {
    let generics = generics_of(cx, def);
    let mut given = generics.params.iter().zip(args.as_slice());
    given
        .find(|&(param, &ty)| {
            !param.maybe_copy && param.constant.is_none() && is_move_only(cx, map, params, ty)
        })
        .map(|(param, &ty)| (param.name, ty))
}
