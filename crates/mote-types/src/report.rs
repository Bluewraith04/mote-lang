//! Spans of nodes and the diagnostics shared by several passes.

use mote_base::{Code, Diag, FileId, Span};
use mote_syntax::ast::{AstNode, Attr, HasAttrs};
use mote_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken};

/// Every attribute of the language; this compiler implements none of them.
const ATTRIBUTES: &[&str] = &[
    "allow",
    "assert_elided",
    "auto",
    "bench",
    "bitfield",
    "bits",
    "blocking",
    "cpu_dispatch",
    "default",
    "deny",
    "deprecated",
    "derive",
    "display",
    "export_name",
    "forbid",
    "global_allocator",
    "host_async",
    "inline",
    "intrinsic",
    "borrow",
    "borrows_from",
    "lang",
    "link_name",
    "literal_suffix",
    "meta",
    "move_only",
    "must_use",
    "no_dyn",
    "os_error",
    "realtime",
    "repr",
    "safe",
    "since",
    "symver",
    "test",
    "thread_local",
    "track_caller",
    "unstable",
    "variadic",
    "warn",
    "when",
];

fn is_trivia(kind: SyntaxKind) -> bool {
    use SyntaxKind::*;
    matches!(
        kind,
        WHITESPACE
            | NEWLINE
            | LINE_COMMENT
            | BLOCK_COMMENT
            | DOC_COMMENT
            | INNER_DOC_COMMENT
            | BOM
            | SHEBANG
            | BACKSLASH_CONT
            | STRAY_CR
    )
}

/// The first token of `node` itself that is not a space or comment.
pub fn first_token(node: &SyntaxNode) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(SyntaxElement::into_token)
        .find(|t| !is_trivia(t.kind()))
}

fn edge(node: &SyntaxNode, last: bool) -> Option<SyntaxToken> {
    let mut children: Vec<SyntaxElement> = node.children_with_tokens().collect();
    if last {
        children.reverse();
    }
    children.into_iter().find_map(|child| match child {
        SyntaxElement::Token(token) => (!is_trivia(token.kind())).then_some(token),
        SyntaxElement::Node(node) => mote_base::stack_guard(|| edge(&node, last)),
    })
}

/// The bytes of a node without surrounding trivia.
pub fn node_span(file: FileId, node: &SyntaxNode) -> Span {
    let range = node.text_range();
    let start = edge(node, false).map_or(range.start, |t| t.text_range().start);
    let end = edge(node, true).map_or(range.end, |t| t.text_range().end);
    Span::new(file, start, end.max(start))
}

pub fn token_span(file: FileId, token: &SyntaxToken) -> Span {
    let range = token.text_range();
    Span::new(file, range.start, range.end)
}

/// An error with the parts every diagnostic has.
pub fn error(
    code: Code,
    span: Span,
    message: impl Into<String>,
    rule: &str,
    help: impl Into<String>,
) -> Diag {
    Diag::error(code, message)
        .primary(span, "")
        .rule(rule)
        .help(help)
}

pub fn warning(
    code: Code,
    span: Span,
    message: impl Into<String>,
    rule: &str,
    help: impl Into<String>,
) -> Diag {
    Diag::warning(code, message)
        .primary(span, "")
        .rule(rule)
        .help(help)
}

pub fn unsupported(span: Span, what: &str) -> Diag {
    error(
        Code::E8775,
        span,
        format!("this compiler does not support {what}"),
        "A construct that is not implemented is rejected, never ignored.",
        "remove it or write it with the supported constructs",
    )
}

/// E4203 for `unsafe` on an `extend` block that does not take it.
pub(crate) fn misplaced_unsafe(span: Span) -> Diag {
    error(
        Code::E4203,
        span,
        "`unsafe` is not expected on this `extend` block",
        "Only a conformance to an `unsafe trait` is written `unsafe extend`.",
        "remove `unsafe`",
    )
}

/// Whether a `// SAFETY:` comment stands in the comment lines right above the
/// line `node` starts on.
pub(crate) fn has_safety_comment(node: &SyntaxNode) -> bool {
    let start = node.text_range().start as usize;
    let root = std::iter::successors(Some(node.clone()), SyntaxNode::parent).last();
    let text = root.unwrap_or_else(|| node.clone()).text();
    let Some(before) = text.get(..start) else {
        return false;
    };
    let above = before.rsplit('\n').skip(1).map(str::trim);
    above
        .take_while(|line| line.starts_with("//"))
        .any(|line| line.starts_with("// SAFETY:"))
}

/// One diagnostic for each attribute on a node.
pub fn attributes(file: FileId, node: &impl HasAttrs) -> Vec<Diag> {
    node.attrs().map(|attr| attribute(file, &attr)).collect()
}

pub(crate) fn attribute(file: FileId, attr: &Attr) -> Diag {
    let span = node_span(file, attr.syntax());
    let name = attr
        .name()
        .and_then(|n| n.ident())
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    if name == "when" {
        error(
            Code::E6081,
            span,
            "`@when` is not used here",
            "`@when` removes an item, a member, a field, a variant, an arm or a statement.",
            "use `comptime if` or separate items",
        )
    } else if ATTRIBUTES.contains(&name.as_str()) {
        unsupported(span, &format!("the attribute `@{name}`"))
    } else {
        error(
            Code::E2556,
            span,
            format!("unknown attribute `@{name}`"),
            "Attributes come from a closed list.",
            "remove the attribute",
        )
    }
}

/// E3010: a moved type where the parameter `param` is copied.
pub(crate) fn refusal(param: mote_base::Symbol, moved: &str, span: Span) -> Diag {
    error(
        Code::E3010,
        span,
        format!("`{moved}` is moved, and `{param}` takes a type that is copied"),
        "A type parameter is `Copyable` unless it is bounded by `?Copyable`.",
        "bound the parameter by `?Copyable` or use a type that is copied",
    )
}
