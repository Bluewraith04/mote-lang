//! The queries over function bodies.
//!
//! A body is checked from the syntax of its function alone, so its spans are
//! relative to the start of the function and an edit elsewhere in the file
//! leaves the result unchanged.

use std::sync::Arc;

use mote_base::{DiagSink, Diagnostic, Severity, Span, StableHash, StableHasher};
use mote_db::{Cx, query};
use mote_syntax::{GreenNode, SyntaxNode};

use crate::body::{Callee, ExprKind, TypedBody};
use crate::check::check_function;
use crate::defs::{DefMap, def_map};
use crate::generics::generics_of;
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
#[derive(Debug, PartialEq, Eq)]
pub struct CheckedBody {
    pub typed: TypedBody,
    /// Spans are relative to the start of the function.
    pub diags: Vec<Diagnostic>,
    /// The imports the body uses.
    pub imports: Vec<u32>,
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
    pub struct TypecheckBody as fn typecheck_body(cx, def: DefId) -> Arc<CheckedBody> {
        let map = def_map(cx, ());
        let checked = body_ast(cx, def).0.map(|green| {
            check_function(cx, &map, def, SyntaxNode::root(green))
        });
        let mut sink = DiagSink::collecting();
        let (typed, imports) = match checked {
            Some(checked) => {
                for diag in checked.diags {
                    if diag.code().info().severity == Severity::Error {
                        diag.emit(&mut sink);
                    } else {
                        diag.emit_warning(&mut sink);
                    }
                }
                (checked.body, checked.imports)
            }
            None => (TypedBody::default(), Vec::new()),
        };
        Arc::new(CheckedBody {
            typed,
            diags: sink.into_diagnostics(),
            imports,
        })
    }
}

query! {
    /// The body of one instance of a function.
    pub struct InstanceBody as fn instance_body(cx, key: (DefId, TyList)) -> Arc<CheckedBody> {
        let (def, args) = key;
        let checked = typecheck_body(cx, def);
        let map = def_map(cx, ());
        if args.is_empty() && !needs_instance(&map, &checked.typed) {
            return checked;
        }
        Arc::new(CheckedBody {
            typed: instantiate(cx, &map, &checked.typed, args.as_slice()),
            diags: checked.diags.clone(),
            imports: checked.imports.clone(),
        })
    }
}

/// The trait that declares a definition, if it is a member of one.
fn trait_of(map: &DefMap, def: DefId) -> Option<DefId> {
    let owner = map.def(map.def(def)?.owner?)?;
    (owner.kind == DefKind::Trait).then_some(owner.def)
}

/// Whether a body without type parameters still has something to resolve.
fn needs_instance(map: &DefMap, body: &TypedBody) -> bool {
    let projects =
        |ty: Ty| matches!(ty, Ty::Proj(..)) || ty.arguments().is_some_and(TyList::has_projections);
    body.exprs.iter().any(|e| {
        projects(e.ty)
            || matches!(e.kind, ExprKind::Call { callee: Callee::Function(def, _), .. }
                if trait_of(map, def).is_some())
    }) || body.locals.iter().any(|l| projects(l.ty))
        || body.pats.iter().any(|p| projects(p.ty))
}

/// The body at concrete type arguments, with associated types replaced and
/// calls of trait members pointed at the conformance that runs.
fn instantiate(cx: &Cx<'_>, map: &DefMap, typed: &TypedBody, args: &[Ty]) -> TypedBody {
    let mut body = typed.substitute(args);
    let normal = |ty: &mut Ty| *ty = normalize_concrete(cx, *ty);
    for expr in &mut body.exprs {
        normal(&mut expr.ty);
        if let ExprKind::Call {
            callee: Callee::Function(def, of),
            ..
        } = &mut expr.kind
        {
            let types: Vec<Ty> = of
                .as_slice()
                .iter()
                .map(|&t| normalize_concrete(cx, t))
                .collect();
            (*def, *of) = dispatch(cx, map, *def, TyList::new(&types));
        }
    }
    body.pats.iter_mut().for_each(|p| normal(&mut p.ty));
    body.locals.iter_mut().for_each(|l| normal(&mut l.ty));
    body
}

/// The function a call runs. A member of a trait is the one the conformance of
/// `Self` has, else the body the trait provides.
fn dispatch(cx: &Cx<'_>, map: &DefMap, def: DefId, args: TyList) -> (DefId, TyList) {
    let Some(trait_) = trait_of(map, def) else {
        return (def, args);
    };
    let count = generics_of(cx, trait_).params.len();
    let (of_trait, own) = args.as_slice().split_at(count.min(args.as_slice().len()));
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
        let checked = typecheck_body(cx, def);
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
}
