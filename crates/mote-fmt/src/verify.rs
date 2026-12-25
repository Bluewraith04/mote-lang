//! What two texts must share for one to be a formatting of the other.

use std::borrow::Cow;

use mote_base::{Code, stack_guard};
use mote_syntax::SyntaxKind::{self, *};
use mote_syntax::{Green, GreenNode, SyntaxNode, lex, literals};

use crate::print::semi_matters;
use crate::trivia::normalize;

/// A node or token of a tree without its trivia and separators.
type Shape<'a> = Vec<(SyntaxKind, Cow<'a, str>)>;

/// The tree up to trivia, separators and the order of imports.
pub fn shape(root: &GreenNode, fix_imports: bool) -> Shape<'_> {
    let mut out = Shape::new();
    walk(root, fix_imports, &mut out);
    out
}

fn walk<'a>(node: &'a GreenNode, fix_imports: bool, out: &mut Shape<'a>) {
    stack_guard(|| {
        out.push((node.kind(), Cow::Borrowed("")));
        let children = node.children();
        let sorted = node.kind() == IMPORT_LIST;
        let holds_imports = sorted || children.iter().any(|c| c.kind() == IMPORT_ITEM);
        if node.kind() == FSTRING_EXPR {
            fstring(node, fix_imports, out);
        } else if holds_imports {
            let mut run: Vec<Shape<'a>> = Vec::new();
            for child in children {
                match child {
                    Green::Node(n) if sorted || n.kind() == IMPORT_ITEM => {
                        let mut inner = Shape::new();
                        walk(n, fix_imports, &mut inner);
                        run.push(inner);
                    }
                    Green::Node(n) => {
                        flush(&mut run, fix_imports && !sorted, out);
                        walk(n, fix_imports, out);
                    }
                    Green::Token(t) => token(t.kind(), t.text(), out),
                }
            }
            flush(&mut run, fix_imports && !sorted, out);
        } else {
            for child in children {
                match child {
                    Green::Node(n) => walk(n, fix_imports, out),
                    Green::Token(t) => token(t.kind(), t.text(), out),
                }
            }
        }
        if node.kind() == BLOCK && keeps_value(children) {
            out.push((SEMI, Cow::Borrowed("")));
        }
        out.push((EOF, Cow::Borrowed("")));
    });
}

fn flush<'a>(run: &mut Vec<Shape<'a>>, dedupe: bool, out: &mut Shape<'a>) {
    run.sort();
    if dedupe {
        run.dedup();
    }
    out.extend(run.drain(..).flatten());
}

/// Whether a `;` ends the last statement of a block and changes its value.
fn keeps_value(children: &[Green]) -> bool {
    let mut semi = false;
    for child in children.iter().rev() {
        match child {
            Green::Token(t) => semi |= t.kind() == SEMI,
            Green::Node(statement) => {
                return semi && semi_matters(&SyntaxNode::root(statement.clone()));
            }
        }
    }
    false
}

fn token<'a>(kind: SyntaxKind, text: &'a str, out: &mut Shape<'a>) {
    if kind.is_trivia() || matches!(kind, COMMA | SEMI | MISSING) {
        return;
    }
    let multiline = matches!(kind, STRING | BYTE_STRING) && text.contains('\n');
    let value = if multiline {
        Cow::Owned(literals::string_value(kind, text, &mut Vec::new()))
    } else {
        Cow::Borrowed(text)
    };
    out.push((kind, value));
}

/// An f-string, whose text loses the indentation of its closing line.
fn fstring<'a>(node: &'a GreenNode, fix_imports: bool, out: &mut Shape<'a>) {
    let last_text = node
        .children()
        .iter()
        .rev()
        .find(|c| c.kind() == FSTRING_TEXT);
    let triple = node
        .tokens()
        .find(|t| !t.kind().is_trivia())
        .is_some_and(|t| t.text().starts_with("f\"\"\""));
    let prefix = match last_text {
        Some(Green::Token(t)) if triple => t.text().rsplit_once('\n').map(|(_, p)| p),
        _ => None,
    }
    .filter(|p| p.trim().is_empty())
    .unwrap_or_default();
    for child in node.children() {
        match child {
            Green::Node(n) => walk(n, fix_imports, out),
            Green::Token(t) if t.kind() == FSTRING_TEXT && triple => {
                let strip = format!("\n{prefix}");
                out.push((FSTRING_TEXT, Cow::Owned(t.text().replace(&strip, "\n"))));
            }
            Green::Token(t) => token(t.kind(), t.text(), out),
        }
    }
}

/// The comments of a text, in an order that does not depend on their places.
pub fn comments(text: &str) -> Vec<String> {
    let lexed = lex(text);
    let mut at = 0;
    let mut out = Vec::new();
    for (&kind, &len) in lexed.kinds.iter().zip(&lexed.lens) {
        let token = &text[at..at + len as usize];
        at += len as usize;
        if matches!(
            kind,
            LINE_COMMENT | BLOCK_COMMENT | DOC_COMMENT | INNER_DOC_COMMENT
        ) {
            let lines: Vec<String> = normalize(kind, token)
                .split('\n')
                .map(|l| l.trim().to_string())
                .collect();
            out.push(lines.join("\n"));
        }
    }
    out.sort();
    out
}

/// The tokens of a text without its trivia and separators.
pub fn token_texts(text: &str) -> Vec<String> {
    let lexed = lex(text);
    let mut at = 0;
    let mut out = Shape::new();
    for (&kind, &len) in lexed.kinds.iter().zip(&lexed.lens) {
        let text = &text[at..at + len as usize];
        at += len as usize;
        if !matches!(
            kind,
            LINE_COMMENT | BLOCK_COMMENT | DOC_COMMENT | INNER_DOC_COMMENT
        ) {
            token(kind, text, &mut out);
        }
    }
    let mut out: Vec<String> = out.into_iter().map(|(_, t)| t.into_owned()).collect();
    // Imports may move.
    out.sort();
    out
}

/// A failed check: the code to report and what differed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Failure {
    pub code: Code,
    pub check: &'static str,
}

pub fn failure(code: Code, check: &'static str) -> Failure {
    Failure { code, check }
}
