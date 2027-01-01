//! The items of `std` the compiler knows, and what it gives the scalar types.

use crate::body::{BinaryOp, UnaryOp};
use crate::ty::Ty;

/// The files of `std`, by path.
pub const SOURCES: [(&str, &str); 38] = [
    ("<std>/mod.mote", include_str!("../../../std/mod.mote")),
    ("<std>/array.mote", include_str!("../../../std/array.mote")),
    ("<std>/clone.mote", include_str!("../../../std/clone.mote")),
    ("<std>/cmp.mote", include_str!("../../../std/cmp.mote")),
    (
        "<std>/convert.mote",
        include_str!("../../../std/convert.mote"),
    ),
    ("<std>/error.mote", include_str!("../../../std/error.mote")),
    ("<std>/fault.mote", include_str!("../../../std/fault.mote")),
    ("<std>/fmt.mote", include_str!("../../../std/fmt.mote")),
    ("<std>/hash.mote", include_str!("../../../std/hash.mote")),
    ("<std>/iter.mote", include_str!("../../../std/iter.mote")),
    (
        "<std>/collections.mote",
        include_str!("../../../std/collections.mote"),
    ),
    ("<std>/list.mote", include_str!("../../../std/list.mote")),
    ("<std>/map.mote", include_str!("../../../std/map.mote")),
    ("<std>/set.mote", include_str!("../../../std/set.mote")),
    (
        "<std>/numeric.mote",
        include_str!("../../../std/numeric.mote"),
    ),
    ("<std>/arena.mote", include_str!("../../../std/arena.mote")),
    ("<std>/bytes.mote", include_str!("../../../std/bytes.mote")),
    ("<std>/mem.mote", include_str!("../../../std/mem.mote")),
    (
        "<std>/location.mote",
        include_str!("../../../std/location.mote"),
    ),
    (
        "<std>/target.mote",
        include_str!("../../../std/target.mote"),
    ),
    ("<std>/ops.mote", include_str!("../../../std/ops.mote")),
    (
        "<std>/option.mote",
        include_str!("../../../std/option.mote"),
    ),
    (
        "<std>/prelude.mote",
        include_str!("../../../std/prelude.mote"),
    ),
    (
        "<std>/result.mote",
        include_str!("../../../std/result.mote"),
    ),
    (
        "<std>/pattern.mote",
        include_str!("../../../std/pattern.mote"),
    ),
    ("<std>/range.mote", include_str!("../../../std/range.mote")),
    (
        "<std>/reflect/mod.mote",
        include_str!("../../../std/reflect/mod.mote"),
    ),
    (
        "<std>/reflect/derive.mote",
        include_str!("../../../std/reflect/derive.mote"),
    ),
    (
        "<std>/rt/mod.mote",
        include_str!("../../../std/rt/mod.mote"),
    ),
    (
        "<std>/rt/alloc.mote",
        include_str!("../../../std/rt/alloc.mote"),
    ),
    (
        "<std>/rt/leaks.mote",
        include_str!("../../../std/rt/leaks.mote"),
    ),
    (
        "<std>/rt/object.mote",
        include_str!("../../../std/rt/object.mote"),
    ),
    (
        "<std>/rt/sys.mote",
        include_str!("../../../std/rt/sys.mote"),
    ),
    ("<std>/sys.mote", include_str!("../../../std/sys.mote")),
    ("<std>/test.mote", include_str!("../../../std/test.mote")),
    ("<std>/text.mote", include_str!("../../../std/text.mote")),
    // Written by the build script of this crate.
    (
        "<std>/num.mote",
        include_str!(concat!(env!("OUT_DIR"), "/num.mote")),
    ),
    // Written by the build script of this crate.
    (
        "<std>/tuple.mote",
        include_str!(concat!(env!("OUT_DIR"), "/tuple.mote")),
    ),
];

/// A trait of `std` that syntax or the scalar types refer to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lang {
    Eq,
    Ord,
    TotalOrd,
    Clone,
    Default,
    From,
    Iter,
    IntoIter,
    Index,
    IndexMut,
    Drop,
    Close,
    /// The callable traits, which function types and closures have.
    Call,
    CallMut,
    CallOnce,
    Neg,
    Not,
    BitNot,
    /// The trait of a binary operator, as in `a + b`.
    Binary(BinaryOp),
    /// The trait of a compound assignment, as in `a += b`.
    Assign(BinaryOp),
    /// The trait of arithmetic that does not fault, of integers alone.
    Wrapping(BinaryOp),
}

const OPERATORS: [(BinaryOp, &str, &str); 10] = [
    (BinaryOp::Add, "Add", "add"),
    (BinaryOp::Subtract, "Sub", "sub"),
    (BinaryOp::Multiply, "Mul", "mul"),
    (BinaryOp::Divide, "Div", "div"),
    (BinaryOp::Remainder, "Rem", "rem"),
    (BinaryOp::BitAnd, "BitAnd", "bitand"),
    (BinaryOp::BitOr, "BitOr", "bitor"),
    (BinaryOp::BitXor, "BitXor", "bitxor"),
    (BinaryOp::ShiftLeft, "Shl", "shl"),
    (BinaryOp::ShiftRight, "Shr", "shr"),
];

const NAMED: [(Lang, &str, &str); 18] = [
    (Lang::Call, "ops", "Call"),
    (Lang::CallMut, "ops", "CallMut"),
    (Lang::CallOnce, "ops", "CallOnce"),
    (Lang::From, "convert", "From"),
    (Lang::Iter, "iter", "Iter"),
    (Lang::IntoIter, "iter", "IntoIter"),
    (Lang::Eq, "cmp", "Eq"),
    (Lang::Ord, "cmp", "Ord"),
    (Lang::TotalOrd, "cmp", "TotalOrd"),
    (Lang::Clone, "clone", "Clone"),
    (Lang::Default, "clone", "Default"),
    (Lang::Neg, "ops", "Neg"),
    (Lang::Not, "ops", "Not"),
    (Lang::BitNot, "ops", "BitNot"),
    (Lang::Index, "ops", "Index"),
    (Lang::IndexMut, "ops", "IndexMut"),
    (Lang::Drop, "ops", "Drop"),
    (Lang::Close, "ops", "Close"),
];

impl Lang {
    /// Every trait with the module of `std` and the name that declare it.
    pub(crate) fn all() -> impl Iterator<Item = (Lang, &'static str, String)> {
        let named = NAMED
            .iter()
            .map(|&(lang, module, name)| (lang, module, name.to_string()));
        let operators = OPERATORS.iter().flat_map(|&(op, name, _)| {
            [
                (Lang::Binary(op), "ops", name.to_string()),
                (Lang::Assign(op), "ops", format!("{name}Assign")),
            ]
        });
        let wrapping = [
            (BinaryOp::Add, "WrappingAdd"),
            (BinaryOp::Subtract, "WrappingSub"),
            (BinaryOp::Multiply, "WrappingMul"),
        ]
        .map(|(op, name)| (Lang::Wrapping(op), "num", name.to_string()));
        named.chain(operators).chain(wrapping)
    }

    /// The trait and the method that a binary operator calls.
    pub(crate) fn of_operator(op: BinaryOp) -> Option<(Lang, &'static str)> {
        use BinaryOp as B;
        Some(match op {
            B::Equal => (Lang::Eq, "eq"),
            B::NotEqual => (Lang::Eq, "ne"),
            B::Less => (Lang::Ord, "lt"),
            B::LessEqual => (Lang::Ord, "le"),
            B::Greater => (Lang::Ord, "gt"),
            B::GreaterEqual => (Lang::Ord, "ge"),
            B::And | B::Or => return None,
            _ => {
                let &(_, _, method) = OPERATORS.iter().find(|(o, ..)| *o == op)?;
                (Lang::Binary(op), method)
            }
        })
    }

    /// The method of the compound assignment of an operator.
    pub(crate) fn assign_method(op: BinaryOp) -> Option<String> {
        let &(_, _, method) = OPERATORS.iter().find(|(o, ..)| *o == op)?;
        Some(format!("{method}_assign"))
    }

    pub(crate) fn of_unary(op: UnaryOp) -> (Lang, &'static str) {
        match op {
            UnaryOp::Negate => (Lang::Neg, "neg"),
            UnaryOp::Not => (Lang::Not, "not"),
            UnaryOp::BitNot => (Lang::BitNot, "bitnot"),
        }
    }

    /// Whether the compiler gives the trait to the scalar type `of`; `rhs` is
    /// the argument of the trait, if it has one and it is known.
    pub(crate) fn built_in(self, of: Ty, rhs: Option<Ty>) -> bool {
        use BinaryOp as B;
        let int = matches!(of, Ty::Int(_));
        let number = int || matches!(of, Ty::Float(_));
        let scalar = number || matches!(of, Ty::Bool | Ty::Char);
        let same = rhs.is_none_or(|rhs| rhs == of);
        match self {
            Lang::Eq | Lang::Ord => scalar && same,
            Lang::TotalOrd => int || matches!(of, Ty::Bool | Ty::Char),
            Lang::Clone | Lang::Default => scalar,
            // `From<T>` of `T` is a block of `std`.
            Lang::From
            | Lang::Iter
            | Lang::IntoIter
            | Lang::Index
            | Lang::IndexMut
            | Lang::Drop
            | Lang::Close => false,
            // No scalar is called.
            Lang::Call | Lang::CallMut | Lang::CallOnce => false,
            Lang::Neg => matches!(of, Ty::Float(_)) || matches!(of, Ty::Int(i) if i.signed()),
            Lang::Not => of == Ty::Bool,
            Lang::Wrapping(_) => int,
            Lang::BitNot => int,
            Lang::Binary(op) | Lang::Assign(op) => match op {
                B::ShiftLeft | B::ShiftRight => {
                    int && rhs.is_none_or(|rhs| matches!(rhs, Ty::Int(_)))
                }
                B::BitAnd | B::BitOr | B::BitXor => (int || of == Ty::Bool) && same,
                _ => number && same,
            },
        }
    }
}
