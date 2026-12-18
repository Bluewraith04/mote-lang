//! What a query is: its key, its value and its function.

use std::any::Any;
use std::fmt;
use std::hash::Hash;
use std::sync::Arc;

use mote_base::{Limits, StableHash};

use crate::cx::Cx;

/// Count of the writes that changed an input.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Revision(pub u32);

/// How rarely an input changes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Durability {
    /// Sources of the workspace.
    #[default]
    Low,
    /// Dependency packages.
    Medium,
    /// The standard library and the toolchain.
    High,
}

/// A small id, or a tuple of ids, of at most 32 bytes.
pub trait Key: Copy + Eq + Hash + fmt::Debug + Send + Sync + 'static {}

impl<T: Copy + Eq + Hash + fmt::Debug + Send + Sync + 'static> Key for T {}

/// A result that is cheap to clone; equal results are interchangeable.
pub trait Value: Clone + Eq + StableHash + Send + Sync + 'static {}

impl<T: Clone + Eq + StableHash + Send + Sync + 'static> Value for T {}

/// A value set from outside.
pub trait Input: 'static {
    const NAME: &'static str;
    type Key: Key;
    type Value: Value;
}

/// Supplies the value of a participant of a cycle.
///
/// The engine calls it once per participant when the whole cycle is known, and
/// before that with the reader's target alone, discarding what it reports. It
/// must not read a participant.
pub type Recover<K, V> = fn(&Cx<'_>, K, &[Participant]) -> V;

/// A memoized function of its key and of the queries it reads.
pub trait Query: 'static {
    const NAME: &'static str;
    type Key: Key;
    type Value: Value;
    /// Without it a cycle through the query is an internal error.
    const RECOVER: Option<Recover<Self::Key, Self::Value>> = None;
    /// Most values kept; a limit of `None` keeps all.
    const CAPACITY: Option<fn(&Limits) -> Option<usize>> = None;

    fn compute(cx: &Cx<'_>, key: Self::Key) -> Self::Value;
}

/// One query of a cycle.
#[derive(Clone)]
pub struct Participant {
    pub(crate) query: &'static str,
    pub(crate) key: Arc<dyn Any + Send + Sync>,
    pub(crate) text: String,
}

impl Participant {
    pub fn query(&self) -> &'static str {
        self.query
    }

    /// The key, if the participant is a `Q`.
    pub fn key<Q: Query>(&self) -> Option<Q::Key> {
        (self.query == Q::NAME)
            .then(|| self.key.downcast_ref::<Q::Key>().copied())
            .flatten()
    }
}

impl fmt::Debug for Participant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}({})", self.query, self.text)
    }
}

/// Declares a derived query: a type that implements [`Query`] and a function
/// that reads it.
///
/// ```
/// use mote_db::{Cx, Db, DbOptions, query};
///
/// query! {
///     pub struct Double as fn double(_cx, n: u32) -> u64 {
///         u64::from(n) * 2
///     }
/// }
///
/// let db = Db::new(DbOptions::default());
/// assert_eq!(db.run(|cx| double(cx, 4)), Ok(8));
/// ```
#[macro_export]
macro_rules! query {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident as fn $func:ident($cx:ident, $key:ident: $kty:ty) -> $vty:ty
        $(, recover = $recover:path)?
        $(, capacity = $capacity:ident)?
        $body:block
    ) => {
        $vis struct $name;

        impl $crate::Query for $name {
            const NAME: &'static str = stringify!($func);
            type Key = $kty;
            type Value = $vty;
            $(const RECOVER: Option<$crate::Recover<$kty, $vty>> = Some($recover);)?
            $(const CAPACITY: Option<fn(&$crate::Limits) -> Option<usize>> =
                Some(|limits| limits.$capacity);)?

            fn compute($cx: &$crate::Cx<'_>, $key: $kty) -> $vty $body
        }

        $(#[$meta])*
        $vis fn $func(cx: &$crate::Cx<'_>, key: $kty) -> $vty {
            cx.get::<$name>(key)
        }
    };
}

/// Declares an input: a type that implements [`Input`] and a function that
/// reads it, giving `None` while it is not set.
#[macro_export]
macro_rules! input {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident as fn $func:ident($kty:ty) -> $vty:ty
    ) => {
        $vis struct $name;

        impl $crate::Input for $name {
            const NAME: &'static str = stringify!($func);
            type Key = $kty;
            type Value = $vty;
        }

        $(#[$meta])*
        $vis fn $func(cx: &$crate::Cx<'_>, key: $kty) -> Option<$vty> {
            cx.input::<$name>(key)
        }
    };
}
