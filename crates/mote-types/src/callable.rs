//! Function types and the types of closures.
//!
//! `Ty::Fn` lists the parameter types and then the result. `Ty::Closure` lists
//! its signature as a `Ty::Fn`, a word that describes it, the types of what it
//! captures, and the type arguments of the item it is written in.

use mote_base::intern;
use mote_db::Cx;

use crate::sig::Convention;
use crate::ty::{ConstType, DefId, DefKey, DefKind, Ty, TyList};

/// The most parameters a function type has.
pub const MAX_PARAMS: usize = 32;

/// The bit of the describing word of a closure that changes a capture.
const MUTATES: u64 = 1 << 32;
const INDEX_AT: u32 = 33;
/// The bit of the describing word of a closure that owns what it captures.
const OWNING: u64 = 1 << 63;

/// The bit of a shape that makes a function type `unsafe`.
pub const UNSAFE: u64 = 1 << 63;

/// The conventions of the parameters of a function type, a base 3 digit each,
/// which leaves the top bit for [`UNSAFE`].
pub fn shape(conventions: impl IntoIterator<Item = Convention>) -> u64 {
    conventions
        .into_iter()
        .take(MAX_PARAMS)
        .zip(std::iter::successors(Some(1u64), |place| Some(place * 3)))
        .fold(0, |shape, (convention, place)| {
            shape + convention as u64 * place
        })
}

/// The convention of the parameter at `at`.
pub fn convention(shape: u64, at: usize) -> Convention {
    match (shape & !UNSAFE) / 3u64.pow(at as u32) % 3 {
        1 => Convention::Var,
        2 => Convention::Move,
        _ => Convention::Read,
    }
}

/// Whether a function of shape `given` meets a bound of shape `wanted`. One
/// that only reads a parameter also serves where the parameter is moved in,
/// and an `unsafe` one serves only an `unsafe` bound.
pub fn accepts(wanted: u64, given: u64) -> bool {
    (given & UNSAFE == 0 || wanted & UNSAFE != 0)
        && (0..MAX_PARAMS).all(|at| {
            let (wanted, given) = (convention(wanted, at), convention(given, at));
            wanted == given || (wanted == Convention::Move && given == Convention::Read)
        })
}

/// The type `fn(params) -> ret`.
pub fn function_type(shape: u64, params: &[Ty], ret: Ty) -> Ty {
    let mut types = params.to_vec();
    types.push(ret);
    Ty::Fn(shape, TyList::new(&types))
}

/// The conventions, parameter types and result of a callable type.
#[derive(Clone, Copy, Debug)]
pub struct Callable {
    pub shape: u64,
    pub params: &'static [Ty],
    pub ret: Ty,
}

impl Callable {
    /// The parameters with their conventions.
    pub fn parameters(self) -> impl Iterator<Item = (Convention, Ty)> {
        let shape = self.shape;
        let params = self.params.iter().enumerate();
        params.map(move |(at, &ty)| (convention(shape, at), ty))
    }
}

/// The signature of a function type or a closure.
pub fn callable(ty: Ty) -> Option<Callable> {
    match ty {
        Ty::Fn(shape, list) => {
            let (&ret, params) = list.as_slice().split_last()?;
            Some(Callable { shape, params, ret })
        }
        Ty::Closure(_, list) => callable(*list.as_slice().first()?),
        Ty::Dyn(..) => callable(crate::dyns::dyn_of(ty)?.signature()?),
        _ => None,
    }
}

/// The parts of the type of a closure.
#[derive(Clone, Copy, Debug)]
pub struct Closure {
    /// The item it is written in.
    pub around: DefId,
    /// Its place among the closures of that item.
    pub index: u32,
    pub signature: Ty,
    /// Whether it changes what it captures.
    pub mutates: bool,
    /// Whether it holds the captured values, not their addresses.
    pub owning: bool,
    pub captures: &'static [Ty],
    /// The type arguments of the item it is written in.
    pub args: &'static [Ty],
}

/// The type of a closure.
pub fn closure_type(
    (around, index): (DefId, u32),
    signature: Ty,
    mutates: bool,
    captures: &[Ty],
    args: &[Ty],
) -> Ty {
    let word =
        captures.len() as u64 | if mutates { MUTATES } else { 0 } | u64::from(index) << INDEX_AT;
    let mut types = vec![signature, Ty::Len(word, ConstType::LENGTH)];
    types.extend_from_slice(captures);
    types.extend_from_slice(args);
    Ty::Closure(around, TyList::new(&types))
}

/// The parts of a closure type, `None` for any other.
pub fn closure(ty: Ty) -> Option<Closure> {
    let Ty::Closure(around, list) = ty else {
        return None;
    };
    let [signature, Ty::Len(word, _), rest @ ..] = list.as_slice() else {
        return None;
    };
    let count = (*word & (MUTATES - 1)) as usize;
    let (captures, args) = rest.split_at_checked(count)?;
    Some(Closure {
        around,
        index: ((word & !OWNING) >> INDEX_AT) as u32,
        signature: *signature,
        mutates: word & MUTATES != 0,
        owning: word & OWNING != 0,
        captures,
        args,
    })
}

/// The closure type `ty` as one that owns what it captures.
pub fn owning(ty: Ty) -> Ty {
    let Ty::Closure(around, list) = ty else {
        return ty;
    };
    let mut types = list.as_slice().to_vec();
    if let Some(Ty::Len(word, _)) = types.get_mut(1) {
        *word |= OWNING;
    }
    Ty::Closure(around, TyList::new(&types))
}

/// Whether a type is a closure that holds the addresses of what it captures.
pub fn borrows(ty: Ty) -> bool {
    closure(ty).is_some_and(|c| !c.owning && !c.captures.is_empty())
}

/// Whether a type is a closure that captures something.
pub fn captures(ty: Ty) -> bool {
    closure(ty).is_some_and(|c| !c.captures.is_empty())
}

/// The definition of a closure of the item `around`.
pub fn closure_def(cx: &Cx<'_>, around: DefId, index: u32) -> DefId {
    cx.intern(DefKey {
        parent: Some(around),
        kind: DefKind::Closure,
        name: intern("cl"),
        disambiguator: index,
    })
}

/// The definition of the item a closure is written in.
pub fn enclosing(cx: &Cx<'_>, def: DefId) -> Option<DefId> {
    let key = cx.lookup(def);
    (key.kind == DefKind::Closure)
        .then_some(key.parent)
        .flatten()
}
