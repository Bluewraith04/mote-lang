//! The queries over function bodies.
//!
//! A body is checked from the syntax of its function alone, so its spans are
//! relative to the start of the function and an edit elsewhere in the file
//! leaves the result unchanged.

use std::sync::Arc;

use mote_base::{DiagSink, Diagnostic, Severity, Span, StableHash, StableHasher};
use mote_db::{Cx, Participant, query};
use mote_syntax::{GreenNode, SyntaxNode};

use crate::body::{BinaryOp, Callee, Expr, ExprId, ExprKind, Literal, TypedBody, UnaryOp};
use crate::check::{Checked, check_field_defaults, check_function};
use crate::constcode::{has_no_value, no_value};
use crate::defs::{DefMap, def_map};
use crate::generics::generics_of;
use crate::lang::Lang;
use crate::sig::declaration;
use crate::solve::{normalize_concrete, resolve};
use crate::traits::{Predicate, conformance, implementation, trait_member};
use crate::ty::{DefId, DefKind, Ty, TyList};

/// The syntax of one function.
#[derive(Clone, PartialEq)]
pub struct FnAst(Option<GreenNode>);

impl Eq for FnAst {}

impl StableHash for FnAst {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        if let Some(green) = &self.0 {
            green.stable_hash(hasher);
        }
    }
}

/// A checked body with what checking it reported.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct CheckedBody {
    pub typed: TypedBody,
    /// Spans are relative to the start of the function.
    pub diags: Vec<Diagnostic>,
    /// The imports the body uses.
    pub imports: Vec<u32>,
    /// Errors found by evaluating, with spans in their files.
    pub placed: Vec<Diagnostic>,
}

impl StableHash for CheckedBody {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        format!("{self:?}").stable_hash(hasher);
    }
}

query! {
    /// The function of a definition.
    pub struct BodyAst as fn body_ast(cx, def: DefId) -> FnAst {
        let map = def_map(cx, ());
        FnAst(declaration(cx, &map, def).map(|(_, node)| node.green().clone()))
    }
}

query! {
    /// The types and meanings of one function body.
    pub struct TypecheckBody as fn typecheck_body(cx, def: DefId) -> Arc<CheckedBody>,
    recover = body_cycle
    {
        let map = def_map(cx, ());
        let checked = body_ast(cx, def).0.map(|green| {
            check_function(cx, &map, def, SyntaxNode::root(green), None)
        });
        Arc::new(checked.map(CheckedBody::from).unwrap_or_default())
    }
}

impl From<Checked> for CheckedBody {
    fn from(checked: Checked) -> CheckedBody {
        let mut sink = DiagSink::collecting();
        for diag in checked.diags {
            if diag.code().info().severity == Severity::Error {
                diag.emit(&mut sink);
            } else {
                diag.emit_warning(&mut sink);
            }
        }
        CheckedBody {
            typed: checked.body,
            diags: sink.into_diagnostics(),
            imports: checked.imports,
            placed: checked.placed,
        }
    }
}

query! {
    /// The body of one instance of a function.
    pub struct InstanceBody as fn instance_body(cx, key: (DefId, TyList)) -> Arc<CheckedBody>,
    recover = instance_cycle
    {
        let (def, args) = key;
        if let Some(around) = crate::callable::enclosing(cx, def) {
            return Arc::new(closure_view(def, &instance_body(cx, (around, args))));
        }
        let map = def_map(cx, ());
        // The closures of a type are those of its field defaults.
        use crate::ty::DefKind::{Class, Enum, Struct};
        let of_type = |kind| matches!(kind, Struct | Class | Enum);
        let mut checked = if map.def(def).is_some_and(|d| of_type(d.kind)) {
            field_defaults(cx, def)
        } else {
            typecheck_body(cx, def)
        };
        if checked.typed.dependent && !args.is_empty() {
            checked = Arc::new(check_dependent(cx, &map, def, args, &checked));
        }
        if args.is_empty() && !needs_instance(&map, &checked.typed) {
            return checked;
        }
        let typed = instantiate(cx, &map, &checked.typed, args.as_slice());
        let mut diags = checked.diags.clone();
        if !args.is_empty() {
            diags.extend(report_no_value(cx, &map, def, args, &typed));
        }
        Arc::new(CheckedBody {
            typed,
            diags,
            imports: checked.imports.clone(),
            placed: checked.placed.clone(),
        })
    }
}

/// The body of a closure as a function of its own, taken from the body it is
/// written in.
fn closure_view(def: DefId, around: &CheckedBody) -> CheckedBody {
    let mut typed = around.typed.clone();
    if let Some(closure) = typed.closures.iter().find(|c| c.def == def) {
        typed.root = closure.root;
        typed.params = closure.params.clone();
        typed.defaults.clear();
        typed.closure_view = true;
    }
    CheckedBody {
        typed,
        diags: Vec::new(),
        imports: Vec::new(),
        placed: Vec::new(),
    }
}

/// Checks the body of one instance, whose errors name it.
fn check_dependent(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    args: TyList,
    generic: &CheckedBody,
) -> CheckedBody {
    let Some(green) = body_ast(cx, def).0 else {
        mote_base::ice!("a body that was checked is gone");
    };
    let checked = check_function(cx, map, def, SyntaxNode::root(green), Some(args));
    let names: Vec<String> = args
        .as_slice()
        .iter()
        .map(|&t| crate::generics::type_name(map, t))
        .collect();
    let instance = format!("in the instance with `{}`", names.join(", "));
    let mut sink = DiagSink::collecting();
    for diag in checked.diags {
        // The generic check has the warnings.
        if diag.code().info().severity == Severity::Error {
            diag.note(instance.clone()).emit(&mut sink);
        }
    }
    let mut diags = sink.into_diagnostics();
    if let Some((_, node)) = declaration(cx, map, def) {
        let offset = node.text_range().start;
        diags.iter_mut().for_each(|diag| place(diag, offset));
    }
    crate::comptime::replay(cx, &diags);
    CheckedBody {
        typed: checked.body,
        diags,
        imports: generic.imports.clone(),
        placed: checked.placed,
    }
}

/// Reports the first local or value of an instance whose type has a constant
/// expression without a value.
fn report_no_value(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    args: TyList,
    body: &TypedBody,
) -> Vec<Diagnostic> {
    let locals = body.locals.iter().map(|l| (l.ty, l.span));
    let values = body.exprs.iter().map(|e| (e.ty, e.span));
    let Some((_, span)) = locals.chain(values).find(|&(t, _)| has_no_value(cx, t)) else {
        return Vec::new();
    };
    let names: Vec<String> = args
        .as_slice()
        .iter()
        .map(|&t| crate::generics::type_name(map, t))
        .collect();
    let mut sink = DiagSink::collecting();
    no_value("a type of this value", span)
        .note(format!("in the instance with `{}`", names.join(", ")))
        .emit(&mut sink);
    let mut diags = sink.into_diagnostics();
    if let Some((_, node)) = declaration(cx, map, def) {
        let offset = node.text_range().start;
        diags.iter_mut().for_each(|diag| place(diag, offset));
    }
    crate::comptime::replay(cx, &diags);
    diags
}

/// The trait that declares a definition, if it is a member of one.
fn trait_of(map: &DefMap, def: DefId) -> Option<DefId> {
    let owner = map.def(map.def(def)?.owner?)?;
    (owner.kind == DefKind::Trait).then_some(owner.def)
}

/// Whether a body without type parameters still has something to resolve.
fn needs_instance(map: &DefMap, body: &TypedBody) -> bool {
    let projects = |ty: Ty| {
        matches!(ty, Ty::Proj(..) | Ty::Code(..))
            || ty.arguments().is_some_and(TyList::has_projections)
    };
    body.exprs.iter().any(|e| {
        projects(e.ty)
            || matches!(e.kind, ExprKind::Call { callee: Callee::Function(def, _), .. }
                if trait_of(map, def).is_some())
    }) || body.locals.iter().any(|l| projects(l.ty))
        || body.pats.iter().any(|p| projects(p.ty))
}

/// The body at concrete type arguments, with associated types replaced and
/// calls of trait members pointed at the conformance that runs.
pub(crate) fn instantiate(cx: &Cx<'_>, map: &DefMap, typed: &TypedBody, args: &[Ty]) -> TypedBody {
    let mut body = typed.substitute(args);
    let normal = |ty: &mut Ty| *ty = normalize_concrete(cx, *ty);
    for at in 0..body.exprs.len() {
        let expr = &mut body.exprs[at];
        normal(&mut expr.ty);
        let ExprKind::Call {
            callee: Callee::Function(def, of),
            ..
        } = expr.kind
        else {
            continue;
        };
        let types: Vec<Ty> = of
            .as_slice()
            .iter()
            .map(|&t| normalize_concrete(cx, t))
            .collect();
        match built_in_call(map, &body.exprs[at], def, &types) {
            Some(kind) => body.exprs[at].kind = kind,
            None => {
                let (member, of) = dispatch(cx, map, def, TyList::new(&types));
                if let ExprKind::Call { callee, .. } = &mut body.exprs[at].kind {
                    *callee = Callee::Function(member, of);
                }
            }
        }
    }
    body.pats.iter_mut().for_each(|p| normal(&mut p.ty));
    body.locals.iter_mut().for_each(|l| normal(&mut l.ty));
    body
}

/// What a call of a trait method does when the compiler gives the scalar type
/// of `Self` the trait.
fn built_in_call(map: &DefMap, expr: &Expr, def: DefId, types: &[Ty]) -> Option<ExprKind> {
    let lang = map.lang_of(trait_of(map, def)?)?;
    let (&of, rest) = types.split_first()?;
    if matches!(lang, Lang::Call | Lang::CallMut | Lang::CallOnce)
        && (matches!(of, Ty::Fn(..) | Ty::Closure(..))
            || crate::dyns::call_trait(map, of).is_some())
    {
        let ExprKind::Call { receiver, args, .. } = &expr.kind else {
            return None;
        };
        // Written with the trait, the function is the first argument.
        let mut args = args.clone();
        args.sort_unstable_by_key(|&(param, _)| param);
        let mut operands = receiver
            .iter()
            .copied()
            .chain(args.into_iter().map(|(_, value)| value));
        let callee = operands.next()?;
        return Some(ExprKind::CallValue {
            callee,
            args: operands.collect(),
            spread: true,
        });
    }
    if !lang.built_in(of, rest.first().copied()) {
        return None;
    }
    let ExprKind::Call { receiver, args, .. } = &expr.kind else {
        return None;
    };
    let mut args = args.clone();
    args.sort_unstable_by_key(|&(param, _)| param);
    let operands: Vec<ExprId> = receiver
        .iter()
        .copied()
        .chain(args.into_iter().map(|(_, value)| value))
        .collect();
    let method = map.def(def)?.name;
    let binary = |op| match operands[..] {
        [lhs, rhs] => Some(ExprKind::Binary { op, lhs, rhs }),
        _ => None,
    };
    let unary = |op| {
        let &operand = operands.first()?;
        Some(ExprKind::Unary { op, operand })
    };
    let call = |name: &str| {
        let function = map.std_item("cmp", name)?;
        Some(ExprKind::Call {
            callee: Callee::Function(function, TyList::new(&[of])),
            receiver: None,
            args: (0..).zip(operands.iter().copied()).collect(),
        })
    };
    match (lang, method.as_str()) {
        (Lang::Eq, "eq") => binary(BinaryOp::Equal),
        (Lang::Eq, "ne") => binary(BinaryOp::NotEqual),
        (Lang::Ord, "lt") => binary(BinaryOp::Less),
        (Lang::Ord, "le") => binary(BinaryOp::LessEqual),
        (Lang::Ord, "gt") => binary(BinaryOp::Greater),
        (Lang::Ord, "ge") => binary(BinaryOp::GreaterEqual),
        (Lang::Ord, "compare") => call("compare_scalars"),
        (Lang::TotalOrd, "cmp") => call("order_scalars"),
        (Lang::Binary(op), _) => binary(op),
        (Lang::Wrapping(op), _) => match operands[..] {
            [lhs, rhs] => Some(ExprKind::Wrapping { op, lhs, rhs }),
            _ => None,
        },
        (Lang::Assign(op), _) => match operands[..] {
            [place, value] => Some(ExprKind::Assign {
                op: Some(op),
                place,
                value,
            }),
            _ => None,
        },
        (Lang::Neg, _) => unary(UnaryOp::Negate),
        (Lang::Not, _) => unary(UnaryOp::Not),
        (Lang::BitNot, _) => unary(UnaryOp::BitNot),
        // A conversion to the type a value has is the value.
        (Lang::Clone, _) => operands.first().map(|&value| ExprKind::Cast(value)),
        (Lang::Default, _) => Some(ExprKind::Literal(match of {
            Ty::Bool => Literal::Bool(false),
            Ty::Char => Literal::Char('\0'),
            Ty::Float(_) => Literal::Float(0),
            _ => Literal::Int(0),
        })),
        _ => None,
    }
}

/// The function a call runs. A member of a trait is the one the conformance of
/// `Self` has, else the body the trait provides.
pub fn dispatch(cx: &Cx<'_>, map: &DefMap, def: DefId, args: TyList) -> (DefId, TyList) {
    let Some(trait_) = trait_of(map, def) else {
        return (def, args);
    };
    let count = generics_of(cx, trait_).params.len();
    let (of_trait, own) = args.as_slice().split_at(count.min(args.as_slice().len()));
    // A `dyn` value calls what it implements through its vtable.
    if let Some(&own @ Ty::Dyn(..)) = of_trait.first()
        && crate::dyns::predicates(cx, own)
            .iter()
            .any(|p| p.trait_ == trait_)
    {
        return (def, args);
    }
    let goal = Predicate::new(trait_, of_trait);
    let member = resolve(cx, &goal).and_then(|(block, block_args)| {
        let name = map.def(def)?.name;
        let member = implementation(map, block, name)?;
        Some((member, TyList::new(&[&block_args[..], own].concat())))
    });
    member.unwrap_or((def, args))
}

/// The instance whose parameter defaults a call of `def` takes. A member of a
/// conformance takes those the trait declares.
pub fn defaults_of(cx: &Cx<'_>, def: DefId, args: TyList) -> (DefId, TyList) {
    let map = def_map(cx, ());
    let found = || {
        let data = map.def(def)?;
        let block = map.def(data.owner?)?;
        if block.kind != DefKind::Extend {
            return None;
        }
        let header = conformance(cx, block.def)?;
        let declared = trait_member(&map, header.trait_, data.name)?.def;
        let count = generics_of(cx, block.def).params.len();
        let (of_block, own) = args.as_slice().split_at_checked(count)?;
        let mut all: Vec<Ty> = header
            .args
            .as_slice()
            .iter()
            .map(|t| normalize_concrete(cx, t.substitute(of_block)))
            .collect();
        all.extend_from_slice(own);
        Some((declared, TyList::new(&all)))
    };
    found().unwrap_or((def, args))
}

/// Moves every span of `diag` to where the function starts in its file.
fn place(diag: &mut Diagnostic, offset: u32) {
    let shift = |span: &mut Span| {
        *span = Span::new(span.file, span.lo() + offset, span.hi() + offset);
    };
    shift(&mut diag.primary.span);
    for label in diag.secondary.iter_mut().chain(&mut diag.related) {
        shift(&mut label.span);
    }
    for suggestion in &mut diag.suggestions {
        for edit in &mut suggestion.edits {
            shift(&mut edit.span);
        }
    }
    for step in &mut diag.chain {
        shift(&mut step.span);
    }
}

query! {
    /// Reports what checking a body found, at its place in the file.
    pub struct BodyDiagnostics as fn body_diagnostics(cx, def: DefId) -> () {
        report_checked(cx, def, &typecheck_body(cx, def));
    }
}

/// Reports what checking the expressions of a declaration found, at its place.
pub(crate) fn report_checked(cx: &Cx<'_>, def: DefId, checked: &CheckedBody) {
    crate::comptime::replay(cx, &checked.placed);
    if checked.diags.is_empty() {
        return;
    }
    let map = def_map(cx, ());
    let Some((_, node)) = declaration(cx, &map, def) else {
        return;
    };
    let offset = node.text_range().start;
    cx.diags(|sink| {
        for diag in &checked.diags {
            let mut diag = diag.clone();
            place(&mut diag, offset);
            sink.replay(&diag);
        }
    });
}

query! {
    /// The field defaults of a struct, checked.
    pub struct FieldDefaults as fn field_defaults(cx, def: DefId) -> Arc<CheckedBody>,
    recover = body_cycle
    {
        let map = def_map(cx, ());
        let checked = body_ast(cx, def)
            .0
            .map(|green| check_field_defaults(cx, &map, def, SyntaxNode::root(green)));
        Arc::new(checked.map(CheckedBody::from).unwrap_or_default())
    }
}

/// What a body is while the constants in it depend on it.
fn empty_body(cx: &Cx<'_>, def: DefId, participants: &[Participant]) -> Arc<CheckedBody> {
    crate::comptime::evaluation_cycle(cx, def, participants);
    Arc::new(CheckedBody {
        typed: TypedBody::default(),
        diags: Vec::new(),
        imports: Vec::new(),
        placed: Vec::new(),
    })
}

fn body_cycle(cx: &Cx<'_>, def: DefId, participants: &[Participant]) -> Arc<CheckedBody> {
    empty_body(cx, def, participants)
}

fn instance_cycle(
    cx: &Cx<'_>,
    (def, _): (DefId, TyList),
    participants: &[Participant],
) -> Arc<CheckedBody> {
    empty_body(cx, def, participants)
}
