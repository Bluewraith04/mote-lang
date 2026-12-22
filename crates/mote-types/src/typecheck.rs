//! The queries over function bodies.
//!
//! A body is checked from the syntax of its function alone, so its spans are
//! relative to the start of the function and an edit elsewhere in the file
//! leaves the result unchanged.

use std::sync::Arc;

use mote_base::{DiagSink, Diagnostic, Severity, Span, StableHash, StableHasher};
use mote_db::query;
use mote_syntax::{GreenNode, SyntaxNode};

use crate::body::TypedBody;
use crate::check::check_function;
use crate::defs::def_map;
use crate::sig::declaration;
use crate::ty::{DefId, TyList};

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
        if args.is_empty() {
            return checked;
        }
        Arc::new(CheckedBody {
            typed: checked.typed.substitute(args.as_slice()),
            diags: checked.diags.clone(),
            imports: checked.imports.clone(),
        })
    }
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
