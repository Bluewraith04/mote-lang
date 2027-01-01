//! A checked function body: every expression with its type and meaning.
//!
//! Spans are relative to the start of the function, so an edit elsewhere in
//! the file leaves a body unchanged.

use std::sync::Arc;

use mote_base::{Span, Symbol};

use crate::comptime::ConstValue;
use crate::defs::Builtin;
use crate::ty::{DefId, Ty, TyList};

/// An index into [`TypedBody::exprs`].
pub type ExprId = u32;
/// An index into [`TypedBody::pats`].
pub type PatId = u32;
/// An index into [`TypedBody::locals`].
pub type LocalId = u32;
/// Tells the loops of one body apart.
pub type LoopId = u32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Symbol,
    pub ty: Ty,
    pub mutable: bool,
    /// Declared without a value and assigned in the body.
    pub deferred: bool,
    /// The binding of a `with`, which may be the receiver of a `var self`
    /// method.
    pub scoped: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Int(u128),
    /// The bits of the value as an `f64`.
    Float(u64),
    Bool(bool),
    Char(char),
    String(Arc<str>),
    /// The bytes of a byte string.
    Bytes(Arc<[u8]>),
    Null,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Negate,
    Not,
    BitNot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    /// Short circuits.
    And,
    /// Short circuits.
    Or,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    /// A function and its type arguments.
    Function(DefId, TyList),
    Builtin(Builtin),
}

/// A built-in that lowering gives a value, which depends on the instance or on
/// where and when it runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    SizeOf,
    AlignOf,
    /// The field at this position.
    OffsetOf(u32),
    HasPadding,
    HasIndirections,
    TypeName,
    Implements(DefId),
    Location,
    InComptime,
    /// The value of a const parameter.
    ConstParameter,
    TypeInfo,
    Fields,
    Variants,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    /// A built-in whose value the instance decides.
    Intrinsic {
        which: Intrinsic,
        /// The type arguments, then the arguments of the trait it names.
        types: TyList,
    },
    Error,
    Literal(Literal),
    Local(LocalId),
    /// A struct or variant value. Fields are in the order written; the
    /// others come from `base`.
    Construct {
        adt: DefId,
        variant: u32,
        fields: Vec<(u32, ExprId)>,
        base: Option<ExprId>,
    },
    Field {
        base: ExprId,
        field: u32,
    },
    /// The place of one field of a variant, which faults on another variant.
    /// It is read or borrowed and never written or moved from.
    Payload {
        base: ExprId,
        variant: u32,
        field: u32,
    },
    /// Arguments are in the order written, each with its parameter. A
    /// parameter without an argument takes its default.
    Call {
        callee: Callee,
        receiver: Option<ExprId>,
        args: Vec<(u32, ExprId)>,
    },
    Unary {
        op: UnaryOp,
        operand: ExprId,
    },
    Binary {
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Assign {
        op: Option<BinaryOp>,
        place: ExprId,
        value: ExprId,
    },
    /// `+`, `-` or `*` of integers, which wraps in place of faulting.
    Wrapping {
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    /// A conversion to the type of the expression.
    Cast(ExprId),
    /// The operand as the `dyn` type of the expression.
    Dyn(ExprId),
    /// A view of the elements or bytes of `base`, from `start` to `end`; a
    /// bound left out is that of `base`.
    Slice {
        base: ExprId,
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    /// The place a `MutRef` names.
    Deref(ExprId),
    Block {
        stmts: Vec<Stmt>,
        tail: Option<ExprId>,
    },
    If {
        conditions: Vec<Condition>,
        then: ExprId,
        otherwise: Option<ExprId>,
    },
    Match {
        scrutinee: ExprId,
        /// `var` bindings name the scrutinee's storage.
        in_place: bool,
        arms: Vec<Arm>,
    },
    Loop {
        id: LoopId,
        body: ExprId,
    },
    While {
        id: LoopId,
        conditions: Vec<Condition>,
        body: ExprId,
    },
    /// A `for` over an iterator: `init` is stored in `iter`, then the body
    /// runs while the value of `next` matches `some`.
    ForEach {
        id: LoopId,
        iter: LocalId,
        init: ExprId,
        next: ExprId,
        some: PatId,
        /// The pattern inside `some`.
        pat: PatId,
        body: ExprId,
    },
    For {
        id: LoopId,
        pat: PatId,
        start: ExprId,
        end: ExprId,
        inclusive: bool,
        body: ExprId,
    },
    Break {
        target: LoopId,
        value: Option<ExprId>,
    },
    Continue {
        target: LoopId,
    },
    Return(Option<ExprId>),
    /// The fault of `!` on `null`.
    UnwrappedNull,
    /// A fixed array of the elements, in order.
    Array {
        elements: Vec<ExprId>,
    },
    /// A fixed array of copies of one value.
    Repeat {
        value: ExprId,
    },
    /// An element of an array, a slice or a list.
    Index {
        base: ExprId,
        index: ExprId,
        /// Whether the element is changed where it is.
        written: bool,
    },
    /// The length of a fixed array.
    Len(ExprId),
    /// An expression evaluated at compile time. The locals before `outer` are
    /// not part of it.
    Comptime {
        value: ExprId,
        outer: u32,
    },
    /// A value known at compile time.
    Const(ConstValue),
    /// `with`: the body, then each binding is closed, the last first.
    With {
        bindings: Vec<WithBinding>,
        body: ExprId,
    },
    /// A `comptime for`: one copy of the body per element.
    Unroll {
        id: LoopId,
        copies: Vec<ExprId>,
    },
    /// A closure value of [`TypedBody::closures`].
    Closure {
        index: u32,
    },
    /// A call of a closure or of a function value. With `spread`, the one
    /// argument is a tuple of the parameters.
    CallValue {
        callee: ExprId,
        args: Vec<ExprId>,
        spread: bool,
    },
    /// A closure as a function value.
    FnValue(ExprId),
}

/// One binding of a `with`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WithBinding {
    pub local: LocalId,
    pub init: ExprId,
    /// The call of `Close.close` on the binding.
    pub close: ExprId,
}

/// The function of a closure. Its expressions and locals are among those of the
/// body it is written in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureBody {
    pub def: DefId,
    pub params: Vec<LocalId>,
    /// The locals of the surrounding body that it names, in order.
    pub captures: Vec<LocalId>,
    pub root: ExprId,
    /// A bound method value, which holds its receiver.
    pub bound: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Condition {
    Test(ExprId),
    Let {
        pat: PatId,
        value: ExprId,
        /// `var` bindings name the storage of the value.
        in_place: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Expr(ExprId),
    Let {
        pat: PatId,
        init: Option<ExprId>,
        otherwise: Option<ExprId>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub ty: Ty,
    pub span: Span,
    pub kind: ExprKind,
}

/// An integer or character written in a pattern: its sign and magnitude.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub negative: bool,
    pub magnitude: u128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatKind {
    /// A pattern that was reported; it matches anything.
    Error,
    Wild,
    Binding {
        local: LocalId,
        sub: Option<PatId>,
    },
    Bool(bool),
    Null,
    String(Arc<str>),
    /// Integers or characters; a missing bound is the end of the type.
    Range {
        low: Option<Bound>,
        high: Option<Bound>,
        inclusive: bool,
    },
    /// A struct or variant; `fields` has one pattern for every field.
    Variant {
        adt: DefId,
        variant: u32,
        fields: Vec<PatId>,
    },
    /// Elements of an array or a slice from its start and, after `..`, from its
    /// end. `named` is the pattern of the slice a `..name` binds.
    /// `suffix` is empty without `rest`.
    Array {
        prefix: Vec<PatId>,
        rest: bool,
        named: Option<PatId>,
        suffix: Vec<PatId>,
    },
    /// The pattern of what a `MutRef` names, matched in place.
    Deref(PatId),
    Or(Vec<PatId>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pat {
    pub ty: Ty,
    pub span: Span,
    pub kind: PatKind,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TypedBody {
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    pub locals: Vec<Local>,
    /// The locals of the receiver, if any, and of the parameters.
    pub params: Vec<LocalId>,
    /// The body block.
    pub root: ExprId,
    /// The default of each parameter that has one, by position.
    pub defaults: Vec<(u32, ExprId)>,
    /// Expressions that only compile time runs, from the first to the one
    /// before the second.
    pub staged: Vec<(ExprId, ExprId)>,
    /// A `comptime if` or `comptime for` depends on a type parameter, so each
    /// instance is checked on its own.
    pub dependent: bool,
    pub closures: Vec<ClosureBody>,
    /// Whether this is the body of a closure, seen as a function. The body it
    /// is written in is the one that reports about it.
    pub closure_view: bool,
    /// The arguments marked `move`.
    pub forced: Vec<ExprId>,
}

impl TypedBody {
    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.exprs[id as usize]
    }

    pub fn pat(&self, id: PatId) -> &Pat {
        &self.pats[id as usize]
    }

    pub fn local(&self, id: LocalId) -> &Local {
        &self.locals[id as usize]
    }

    /// The body with type parameters replaced by `args`.
    pub fn substitute(&self, args: &[Ty]) -> TypedBody {
        let mut body = self.clone();
        for expr in &mut body.exprs {
            expr.ty = expr.ty.substitute(args);
            if let ExprKind::Intrinsic { types, .. } = &mut expr.kind {
                *types = types.substitute(args);
            }
            if let ExprKind::Call {
                callee: Callee::Function(_, of),
                ..
            } = &mut expr.kind
            {
                *of = of.substitute(args);
            }
        }
        for pat in &mut body.pats {
            pat.ty = pat.ty.substitute(args);
        }
        for local in &mut body.locals {
            local.ty = local.ty.substitute(args);
        }
        body
    }
}

impl TypedBody {
    /// Each value matched in place, with a pattern matched against it.
    pub fn in_place_matches(&self) -> impl Iterator<Item = (ExprId, PatId)> {
        self.exprs.iter().flat_map(|expr| match &expr.kind {
            ExprKind::Match {
                scrutinee,
                in_place: true,
                arms,
            } => arms.iter().map(|arm| (*scrutinee, arm.pat)).collect(),
            ExprKind::If { conditions, .. } | ExprKind::While { conditions, .. } => conditions
                .iter()
                .filter_map(|condition| match *condition {
                    Condition::Let {
                        pat,
                        value,
                        in_place: true,
                    } => Some((value, pat)),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        })
    }

    /// Each matched value with a pattern tried on it, in-place or not.
    pub fn matches(&self) -> Vec<(ExprId, PatId)> {
        let mut found = Vec::new();
        for expr in &self.exprs {
            match &expr.kind {
                ExprKind::Match {
                    scrutinee, arms, ..
                } => found.extend(arms.iter().map(|arm| (*scrutinee, arm.pat))),
                ExprKind::If { conditions, .. } | ExprKind::While { conditions, .. } => {
                    found.extend(conditions.iter().filter_map(|condition| match *condition {
                        Condition::Let { pat, value, .. } => Some((value, pat)),
                        Condition::Test(_) => None,
                    }));
                }
                ExprKind::Block { stmts, .. } => {
                    found.extend(stmts.iter().filter_map(|stmt| match *stmt {
                        Stmt::Let {
                            pat,
                            init: Some(init),
                            ..
                        } => Some((init, pat)),
                        _ => None,
                    }));
                }
                _ => {}
            }
        }
        found
    }

    /// Whether a part of `pat` names the rest of an array or a slice.
    pub fn names_rest(&self, pat: PatId) -> bool {
        let inner = |pats: &[PatId]| {
            pats.iter()
                .any(|&p| mote_base::stack_guard(|| self.names_rest(p)))
        };
        match &self.pat(pat).kind {
            PatKind::Array {
                prefix,
                named,
                suffix,
                ..
            } => named.is_some() || inner(prefix) || inner(suffix),
            PatKind::Binding { sub, .. } => inner(sub.as_slice()),
            PatKind::Variant { fields, .. } => inner(fields),
            PatKind::Or(alternatives) => inner(alternatives),
            _ => false,
        }
    }

    /// For a condition that is `@in_comptime()` or its negation, whether the
    /// first branch is the one the interpreter runs.
    pub fn mode_test(&self, conditions: &[Condition]) -> Option<bool> {
        let [Condition::Test(tested)] = conditions else {
            return None;
        };
        let is_mode = |id: ExprId| {
            matches!(
                self.expr(id).kind,
                ExprKind::Intrinsic {
                    which: Intrinsic::InComptime,
                    ..
                }
            )
        };
        match self.expr(*tested).kind {
            ExprKind::Unary {
                op: UnaryOp::Not,
                operand,
            } if is_mode(operand) => Some(false),
            _ => is_mode(*tested).then_some(true),
        }
    }
}
