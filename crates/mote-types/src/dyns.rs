//! `dyn` types. `Ty::Dyn` names the regular trait; its arguments are a word of
//! flags, then the arguments of the trait and its associated types in the
//! order they are declared. A `dyn` function has its signature, a `Ty::Fn`, in
//! their place.

use crate::ty::{ConstType, DefId, Ty, TyList};

/// `+ ?Copyable`: the value is moved, and may hold what is moved.
pub const MOVABLE: u64 = 1;

/// The parts of a `dyn` type.
#[derive(Clone, Copy, Debug)]
pub struct Dyn {
    pub trait_: DefId,
    pub flags: u64,
    args: TyList,
}

impl Dyn {
    /// What follows the flags.
    pub fn args(&self) -> &[Ty] {
        &self.args.as_slice()[1..]
    }

    pub fn movable(&self) -> bool {
        self.flags & MOVABLE != 0
    }
}

/// The type `dyn` of `trait_`.
pub fn dyn_type(trait_: DefId, flags: u64, args: &[Ty]) -> Ty {
    let mut list = vec![Ty::Len(flags, ConstType::LENGTH)];
    list.extend_from_slice(args);
    Ty::Dyn(trait_, TyList::new(&list))
}

/// The parts of `ty` if it is a `dyn` type.
pub fn dyn_of(ty: Ty) -> Option<Dyn> {
    let Ty::Dyn(trait_, args) = ty else {
        return None;
    };
    let Some(&Ty::Len(flags, _)) = args.as_slice().first() else {
        return None;
    };
    Some(Dyn {
        trait_,
        flags,
        args,
    })
}
