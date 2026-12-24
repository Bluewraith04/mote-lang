//! Lists of types, each stored once for the life of the process.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{LazyLock, Mutex};

use mote_base::{Fingerprint, StableHash, StableHasher};
use rustc_hash::FxHashMap;

use crate::ty::Ty;

struct Data {
    types: &'static [Ty],
    fingerprint: Fingerprint,
    /// The number of types written out, nested ones included.
    size: u32,
    /// How deeply lists nest.
    depth: u32,
    has_vars: bool,
    has_params: bool,
    /// Whether a type in it is a projection or code, which normalizing changes.
    has_projections: bool,
}

/// The type arguments of an item. Equal lists are one list, so comparing and
/// hashing them takes constant time.
#[derive(Clone, Copy)]
pub struct TyList(Option<&'static Data>);

static LISTS: LazyLock<Mutex<FxHashMap<&'static [Ty], &'static Data>>> =
    LazyLock::new(Mutex::default);

impl TyList {
    pub const EMPTY: TyList = TyList(None);

    pub fn new(types: &[Ty]) -> TyList {
        if types.is_empty() {
            return TyList::EMPTY;
        }
        let mut lists = LISTS.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&data) = lists.get(types) {
            return TyList(Some(data));
        }
        let (mut size, mut depth) = (0u32, 0u32);
        let (mut has_vars, mut has_params, mut has_projections) = (false, false, false);
        for &ty in types {
            size = size.saturating_add(1);
            match ty {
                Ty::Var(_) => has_vars = true,
                Ty::Param(_) => has_params = true,
                _ => {}
            }
            has_projections |= matches!(ty, Ty::Proj(..) | Ty::Code(..));
            if let Some(TyList(Some(inner))) = ty.arguments() {
                size = size.saturating_add(inner.size);
                depth = depth.max(inner.depth);
                has_vars |= inner.has_vars;
                has_params |= inner.has_params;
                has_projections |= inner.has_projections;
            }
        }
        let types: &'static [Ty] = Box::leak(types.into());
        let data: &'static Data = Box::leak(Box::new(Data {
            types,
            fingerprint: Fingerprint::of(types),
            size,
            depth: depth + 1,
            has_vars,
            has_params,
            has_projections,
        }));
        lists.insert(types, data);
        TyList(Some(data))
    }

    pub fn as_slice(self) -> &'static [Ty] {
        self.0.map_or(&[], |data| data.types)
    }

    pub fn is_empty(self) -> bool {
        self.0.is_none()
    }

    pub fn size(self) -> u32 {
        self.0.map_or(0, |data| data.size)
    }

    pub fn depth(self) -> u32 {
        self.0.map_or(0, |data| data.depth)
    }

    pub fn has_vars(self) -> bool {
        self.0.is_some_and(|data| data.has_vars)
    }

    pub fn has_params(self) -> bool {
        self.0.is_some_and(|data| data.has_params)
    }

    pub fn has_projections(self) -> bool {
        self.0.is_some_and(|data| data.has_projections)
    }

    /// The list with each parameter replaced by its argument.
    pub fn substitute(self, args: &[Ty]) -> TyList {
        if !self.has_params() {
            return self;
        }
        let types: Vec<Ty> = self
            .as_slice()
            .iter()
            .map(|ty| ty.substitute(args))
            .collect();
        TyList::new(&types)
    }

    fn address(self) -> usize {
        self.0.map_or(0, |data| std::ptr::from_ref(data) as usize)
    }
}

impl PartialEq for TyList {
    fn eq(&self, other: &Self) -> bool {
        self.address() == other.address()
    }
}

impl Eq for TyList {}

impl Hash for TyList {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.address().hash(state);
    }
}

impl fmt::Debug for TyList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}

impl StableHash for TyList {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u128(self.0.map_or(0, |data| data.fingerprint.0));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_lists_are_one_list() {
        let a = TyList::new(&[Ty::INT, Ty::Bool]);
        assert_eq!(a, TyList::new(&[Ty::INT, Ty::Bool]));
        assert_ne!(a, TyList::new(&[Ty::Bool, Ty::INT]));
        assert_eq!(TyList::new(&[]), TyList::EMPTY);
    }

    #[test]
    fn substitution_replaces_parameters() {
        let list = TyList::new(&[Ty::Param(0), Ty::Bool]);
        assert!(list.has_params());
        assert_eq!(
            list.substitute(&[Ty::INT]),
            TyList::new(&[Ty::INT, Ty::Bool])
        );
    }
}
