//! `unsafe` blocks and the operations that need one.

use mote_base::{Code, Span};
use mote_db::Cx;
use mote_syntax::ast::{self, AstNode, HasBody};

use super::Checker;
use crate::body::ExprId;
use crate::copy::needs_drop;
use crate::defs::{DefMap, Vis};
use crate::derive::doc_of;
use crate::sig::{declaration, emit_all, item_signature, name_span};
use crate::ty::{DefId, DefKind, Ty};

impl Checker<'_, '_> {
    /// `unsafe { .. }`, and W4202 for one that needs no `unsafe`.
    pub(super) fn unsafe_expr(
        &mut self,
        expr: &ast::UnsafeExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let Some(body) = expr.body() else {
            return self.poison(span);
        };
        self.unsafe_blocks.push(false);
        let id = self.block(&body, expected);
        if self.unsafe_blocks.pop() == Some(false) {
            let keyword = Span::new(span.file, span.lo(), span.lo() + "unsafe".len() as u32);
            self.warn(
                Code::W4202,
                keyword,
                "this `unsafe` block has no unsafe operation",
                "A block is `unsafe` for the operations in it that need it.",
                "remove `unsafe`",
            );
        }
        self.document_unsafe(expr.syntax(), span);
        id
    }

    /// W4200 for a block without a `// SAFETY:` comment before it.
    fn document_unsafe(&mut self, block: &mote_syntax::SyntaxNode, span: Span) {
        if !crate::report::has_safety_comment(block) {
            self.warn(
                Code::W4200,
                Span::new(span.file, span.lo(), span.lo() + "unsafe".len() as u32),
                "this `unsafe` block has no `// SAFETY:` comment",
                "A comment before an `unsafe` block says why its operations are valid.",
                "write `// SAFETY:` and the reason on the line before",
            );
        }
    }

    /// Reports `what` unless it is inside an `unsafe` block.
    pub(super) fn unsafe_operation(&mut self, code: Code, span: Span, what: &str) {
        match self.unsafe_blocks.last_mut() {
            Some(used) => *used = true,
            None => self.report(
                code,
                span,
                format!("{what} is unsafe and is not in an `unsafe` block"),
                "An unsafe operation is written inside an `unsafe` block, \
                 also in an `unsafe fn`.",
                "wrap it in `unsafe { }` with a `// SAFETY:` comment",
            ),
        }
    }

    /// A call of `function`, which is declared `unsafe fn`.
    pub(super) fn unsafe_call(&mut self, function: DefId, span: Span) {
        let Some(data) = self.map.def(function) else {
            return;
        };
        let name = data.name;
        let through_pointer = data
            .owner
            .is_some_and(|owner| self.map.pointer(owner).is_some());
        let reinterprets = ["transmute", "uninit"]
            .iter()
            .any(|n| self.map.std_item("mem", n) == Some(function));
        if through_pointer {
            let what = format!("`{name}` on a pointer");
            self.unsafe_operation(Code::E4200, span, &what);
        } else if reinterprets {
            self.unsafe_operation(Code::E4200, span, &format!("`mem.{name}`"));
        } else {
            self.unsafe_operation(Code::E4201, span, &format!("calling `{name}`"));
        }
    }
}

impl Checker<'_, '_> {
    /// Whether `method` is `into_init` of an `InitBuf` of elements with drop glue.
    pub(super) fn drops_in_storage(&self, method: DefId, receiver: Ty) -> bool {
        let Some(data) = self.map.def(method) else {
            return false;
        };
        if data.name.as_str() != "into_init" || self.map.module_path(data.module) != "std.mem" {
            return false;
        }
        let Ty::Adt(_, args) = self.table.resolve(receiver) else {
            return false;
        };
        let element = args.as_slice().first().copied();
        element.is_some_and(|ty| needs_drop(self.cx, self.map, ty))
    }
}

/// W4201 for each `pub unsafe fn` of the package without a `# Safety` section.
pub(crate) fn missing_safety_docs(cx: &Cx<'_>, map: &DefMap) {
    let mut diags = Vec::new();
    let functions = map
        .defs
        .iter()
        .filter(|d| d.kind == DefKind::Function && d.vis == Vis::Public && !map.is_std(d.module));
    for data in functions {
        let signature = item_signature(cx, data.def);
        if !signature.as_fn().is_some_and(|f| f.is_unsafe) {
            continue;
        }
        let Some((_, node)) = declaration(cx, map, data.def) else {
            continue;
        };
        let documented = ast::FnItem::cast(node)
            .is_none_or(|item| doc_of(&item).lines().any(|line| line.trim() == "# Safety"));
        if let (false, Some(span)) = (documented, name_span(cx, map, data.def)) {
            diags.push(crate::report::warning(
                Code::W4201,
                span,
                format!("`{}` does not say what its caller upholds", data.name),
                "A `pub unsafe fn` states its contract under `# Safety` in its doc comment.",
                "add a `/// # Safety` section",
            ));
        }
    }
    emit_all(cx, diags);
}
