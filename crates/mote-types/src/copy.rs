//! Which types are copied by use and which are moved, and which run code when
//! they are dropped.

use mote_base::{Code, FxHashSet, Symbol};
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

query! {
    /// Whether a struct or enum is declared `@borrow`.
    pub struct DeclaredBorrow as fn declared_borrow(cx, def: DefId) -> bool {
        let map = def_map(cx, ());
        let Some((_, node)) = declaration(cx, &map, def) else {
            return false;
        };
        node.children()
            .filter_map(ast::Attr::cast)
            .any(|a| crate::when::attr_name(&a) == "borrow")
    }
}

query! {
    /// Whether a trait or an `extend` block is written `unsafe`.
    pub struct DeclaredUnsafe as fn declared_unsafe(cx, def: DefId) -> bool {
        let map = def_map(cx, ());
        let Some((_, node)) = declaration(cx, &map, def) else {
            return false;
        };
        node.children_with_tokens()
            .any(|e| e.kind() == mote_syntax::SyntaxKind::KW_UNSAFE)
    }
}

/// Whether `ty` as written is a borrow type: a `StrSlice`, a `@borrow` type or
/// a type given one as an argument.
pub fn names_borrow(cx: &Cx<'_>, ty: Ty) -> bool {
    match ty {
        Ty::StrSlice => true,
        Ty::Adt(def, args) => {
            declared_borrow(cx, def)
                || args
                    .as_slice()
                    .iter()
                    .any(|&arg| mote_base::stack_guard(|| names_borrow(cx, arg)))
        }
        _ => false,
    }
}

/// Whether a value of `ty` borrows: it is or holds a `StrSlice`, a `@borrow`
/// value or a function value.
pub fn is_borrow(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> bool {
    mentions(cx, map, ty, &mut FxHashSet::default(), &mut |ty| match ty {
        Ty::StrSlice => true,
        Ty::Adt(def, _) => declared_borrow(cx, def),
        _ => crate::callable::borrows(ty),
    })
}

/// Whether a value of `ty` holds a borrow through which it may write.
pub fn is_exclusive_borrow(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> bool {
    let writing = [
        map.std_item("list", "MutSlice"),
        map.std_item("list", "MutRef"),
        map.std_item("list", "SliceIterMut"),
    ];
    mentions(
        cx,
        map,
        ty,
        &mut FxHashSet::default(),
        &mut |ty| matches!(ty, Ty::Adt(def, _) if writing.contains(&Some(def))),
    )
}

/// [`contains`], also looking at the types that `ty` is written with.
fn mentions(
    cx: &Cx<'_>,
    map: &DefMap,
    ty: Ty,
    seen: &mut FxHashSet<Ty>,
    found: &mut dyn FnMut(Ty) -> bool,
) -> bool {
    if found(ty) {
        return true;
    }
    let written = ty.arguments().is_some_and(|list| {
        let mut inner = list.as_slice().iter().copied();
        inner.any(|t| mote_base::stack_guard(|| mentions(cx, map, t, seen, found)))
    });
    written || contains(cx, map, ty, None, false, seen, found)
}

/// Whether using a place of `ty` moves it. `params` are the type parameters in
/// scope.
pub fn is_move_only(cx: &Cx<'_>, map: &DefMap, params: &[GenericParam], ty: Ty) -> bool {
    let skip = map.std_item("mem", "MaybeUninit");
    contains(
        cx,
        map,
        ty,
        skip,
        false,
        &mut FxHashSet::default(),
        &mut |ty| match ty {
            Ty::Param(at) => params.get(at as usize).is_some_and(|p| p.maybe_copy),
            Ty::Adt(def, _) => declared_move_only(cx, def),
            Ty::Dyn(..) => crate::dyns::dyn_of(ty).is_some_and(|d| d.movable()),
            _ => false,
        },
    )
}

/// Whether `def` is `Box`, whose copies each hold a reference to one value.
pub fn is_box(map: &DefMap, def: DefId) -> bool {
    map.std_item("mem", "Box") == Some(def)
}

/// Whether `def` is `List`, whose copies share their elements.
pub fn is_list(map: &DefMap, def: DefId) -> bool {
    map.std_item("list", "List") == Some(def)
}

/// Whether `def` is `Weak`, whose copies each hold a weak reference.
pub fn is_weak(map: &DefMap, def: DefId) -> bool {
    map.std_item("mem", "Weak") == Some(def)
}

/// Whether `def` is an arena that owns the memory it gives out.
pub fn owns_arena(map: &DefMap, def: DefId) -> bool {
    let owners = ["Arena", "Scratch", "FixedArena"];
    owners
        .iter()
        .any(|name| map.std_item("arena", name) == Some(def))
}

/// The name of `def` if its type argument is a class, and the code that
/// says an argument is not one.
pub fn refers_to_class(map: &DefMap, def: DefId) -> Option<(&'static str, Code)> {
    if is_weak(map, def) {
        return Some(("Weak", Code::E2091));
    }
    (map.std_item("mem", "Unmanaged") == Some(def)).then_some(("Unmanaged", Code::E3010))
}

/// The `C` of a `Weak<C>`.
pub fn weak_target(map: &DefMap, ty: Ty) -> Option<Ty> {
    match ty {
        Ty::Adt(def, args) if is_weak(map, def) => args.as_slice().first().copied(),
        _ => None,
    }
}

/// Whether `Weak<ty>` may be written: a class, or a type not known yet.
pub fn fits_weak(map: &DefMap, ty: Ty) -> bool {
    match ty {
        Ty::Adt(def, _) => map.is_class(def),
        Ty::Param(_) | Ty::Proj(..) | Ty::Var(_) | Ty::Error => true,
        _ => false,
    }
}

/// Whether a copy of a value of `def` adds a reference to an object of the
/// heap, which holds values of its type argument.
pub fn is_counted(map: &DefMap, def: DefId) -> bool {
    is_box(map, def) || is_list(map, def)
}

/// Whether dropping a value of `ty`, which names no parameter, runs code.
pub fn needs_drop(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> bool {
    let skip = map.std_item("mem", "MaybeUninit");
    contains(
        cx,
        map,
        ty,
        skip,
        false,
        &mut FxHashSet::default(),
        &mut |ty| {
            ty == Ty::String
                // A function value, a `dyn` value or an owning closure holds a
                // heap object.
                || matches!(ty, Ty::Fn(..) | Ty::Dyn(..))
                || crate::callable::closure(ty).is_some_and(|c| c.owning)
                || implements_drop(cx, map, ty)
                || matches!(ty, Ty::Adt(def, _) if map.is_class(def))
                || matches!(ty, Ty::Adt(def, _) if is_counted(map, def) || is_weak(map, def))
        },
    )
}

/// Whether dropping a value of `ty`, which names no parameter, runs code of the
/// program.
pub fn observable_drop(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> bool {
    let skip = map.std_item("mem", "MaybeUninit");
    contains(
        cx,
        map,
        ty,
        skip,
        true,
        &mut FxHashSet::default(),
        // What a function value holds is not known from its type.
        &mut |ty| matches!(ty, Ty::Fn(..) | Ty::Dyn(..)) || implements_drop(cx, map, ty),
    )
}

/// Whether `ty` itself, apart from what it holds, implements `Drop`.
pub fn implements_drop(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> bool {
    let Some(drop) = map.lang_item(Lang::Drop) else {
        return false;
    };
    matches!(ty, Ty::Adt(def, _) if map.is_class(def) || declared_move_only(cx, def))
        && holds(cx, &[], &Predicate::new(drop, &[ty]))
}

/// Whether `found` holds for `ty` or for a type it holds a value of. What a
/// value of `skip` holds is not looked at, nor of a class without `classes`.
fn contains(
    cx: &Cx<'_>,
    map: &DefMap,
    ty: Ty,
    skip: Option<DefId>,
    classes: bool,
    seen: &mut FxHashSet<Ty>,
    found: &mut dyn FnMut(Ty) -> bool,
) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    if found(ty) {
        return true;
    }
    let mut inner =
        |ty: Ty| mote_base::stack_guard(|| contains(cx, map, ty, skip, classes, seen, found));
    // An owning closure holds the values it captured.
    if let Some(closure) = crate::callable::closure(ty).filter(|c| c.owning) {
        return closure.captures.iter().copied().any(inner);
    }
    let Ty::Adt(def, args) = ty else {
        return false;
    };
    if Some(def) == skip || (!classes && map.is_class(def)) {
        return false;
    }
    // A box or a list holds its argument, behind a pointer that does not say so.
    if Some(def) == map.array_def() || is_counted(map, def) {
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
