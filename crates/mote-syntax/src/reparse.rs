//! Parsing an edited text again, reusing what the edit did not reach.
//!
//! The result always equals a parse of the whole new text.

use std::ops::Range;
use std::sync::Arc;

use mote_base::{Diagnostic, ExpnId, FileId, Limits, Span};

use crate::api::{Parse, Source};
use crate::green::{Green, GreenNode};
use crate::kind::SyntaxKind::{self, *};
use crate::lexer::lex;
use crate::literals;
use crate::red::{SyntaxElement, SyntaxNode};

/// Blocks nested deeper than this are not parsed on their own.
const MAX_ANCESTORS: usize = 64;

/// Words the parser reads by their text.
const CONTEXTUAL: [&str; 5] = ["pkg", "dynamic", "system", "host", "Send"];

/// Replaces `range` of the old text with `insert`.
#[derive(Clone, Copy, Debug)]
pub struct Edit<'a> {
    pub start: u32,
    pub end: u32,
    pub insert: &'a str,
}

impl Edit<'_> {
    fn apply(&self, text: &str) -> String {
        let (start, end) = (self.start as usize, self.end as usize);
        format!("{}{}{}", &text[..start], self.insert, &text[end..])
    }

    fn delta(&self) -> i64 {
        self.insert.len() as i64 - i64::from(self.end - self.start)
    }
}

/// How the new tree was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    Token,
    Block,
    Full,
}

/// Parses the text of `old` after `edit`.
///
/// # Panics
/// If the edit does not lie on character boundaries of the old text.
pub fn reparse(old: &Parse, edit: Edit, file: FileId, limits: &Limits) -> (Parse, Strategy) {
    if let Some(parse) = token(old, edit) {
        return (parse, Strategy::Token);
    }
    if let Some(parse) = block(old, edit, file, limits) {
        return (parse, Strategy::Block);
    }
    let new_text = edit.apply(&old.green.text());
    let source = Source {
        text: &new_text,
        file,
        expn: ExpnId::USER,
        limits,
    };
    let parse = source.parse(None, None, Arc::clone(&old.node_cache));
    (parse.expect("nothing cancels a reparse"), Strategy::Full)
}

/// Rebuilds the nodes from `node` to the root with `new` in its place.
fn splice(old: &Parse, node: &SyntaxNode, new: GreenNode) -> GreenNode {
    let mut green = new;
    let mut child = node.clone();
    while let Some(parent) = child.parent() {
        let children = parent
            .children_with_tokens()
            .zip(parent.green().children())
            .map(|(element, kept)| match element {
                SyntaxElement::Node(n) if n == child => Green::Node(green.clone()),
                _ => kept.clone(),
            })
            .collect();
        green = old.node_cache.node(parent.kind(), children);
        child = parent;
    }
    green
}

/// Moves the spans after the edit. `None` if a diagnostic touches it.
fn shifted(diags: &[Diagnostic], edit: Edit, touched: Range<u32>) -> Option<Vec<Diagnostic>> {
    let delta = edit.delta();
    let mut moved = diags.to_vec();
    for diag in &mut moved {
        let mut clear = true;
        let mut shift = |span: &mut Span| {
            if span.lo() > touched.end {
                let at = |p: u32| (i64::from(p) + delta) as u32;
                *span = Span::new(span.file, at(span.lo()), at(span.hi())).with_expn(span.expn);
            } else if span.hi() >= touched.start {
                clear = false;
            }
        };
        shift(&mut diag.primary.span);
        diag.secondary.iter_mut().for_each(|l| shift(&mut l.span));
        diag.related.iter_mut().for_each(|l| shift(&mut l.span));
        diag.chain.iter_mut().for_each(|s| shift(&mut s.span));
        for suggestion in &mut diag.suggestions {
            suggestion.edits.iter_mut().for_each(|e| shift(&mut e.span));
        }
        if !clear {
            return None;
        }
    }
    Some(moved)
}

/// Whether changing a token of `kind` from `old` to `new` leaves the parse.
fn same_reading(kind: SyntaxKind, old: &str, new: &str) -> bool {
    let plain_int =
        |t: &str| t.bytes().all(|b| b.is_ascii_digit()) && (t == "0" || !t.starts_with('0'));
    let upper = |t: &str| t.starts_with(char::is_uppercase);
    match kind {
        WHITESPACE => new.bytes().all(|b| b == b' ' || b == b'\t'),
        LINE_COMMENT | BLOCK_COMMENT => {
            !new.contains(|c: char| c.is_control() && c != '\n' && c != '\t' && c != '\r')
        }
        IDENT => {
            old.is_ascii()
                && new.is_ascii()
                && upper(old) == upper(new)
                && !CONTEXTUAL.contains(&old)
                && !CONTEXTUAL.contains(&new)
        }
        INT => plain_int(old) && plain_int(new),
        STRING => literals::validate(STRING, new).is_empty(),
        _ => false,
    }
}

/// The kinds `text` lexes to, if it lexes without error.
fn kinds(text: &str) -> Option<Vec<(SyntaxKind, u32)>> {
    let out = lex(text);
    out.errors
        .is_empty()
        .then(|| out.kinds.into_iter().zip(out.lens).collect())
}

fn token(old: &Parse, edit: Edit) -> Option<Parse> {
    let root = old.syntax();
    let probe = edit.start..edit.end.max(edit.start + 1).min(old.text_len);
    let SyntaxElement::Token(token) = root.covering_element(probe) else {
        return None;
    };
    let range = token.text_range();
    if edit.start < range.start || edit.end > range.end {
        return None;
    }
    let local = Edit {
        start: edit.start - range.start,
        end: edit.end - range.start,
        insert: edit.insert,
    };
    let new = local.apply(token.text());
    if new.is_empty() || !same_reading(token.kind(), token.text(), &new) {
        return None;
    }
    // The new text must not join with what stands on either side.
    let beside = |offset: Option<u32>| {
        let at = offset.filter(|&o| o < old.text_len)?;
        root.covering_element(at..at + 1).into_token()
    };
    let before = beside(range.start.checked_sub(1));
    let before = before.as_ref().map_or("", |t| t.text());
    let after = beside(Some(range.end));
    let after = after.as_ref().map_or("", |t| t.text());
    let alone = kinds(&new)?;
    if alone != [(token.kind(), new.len() as u32)] {
        return None;
    }
    let neighbours = |middle: &str| {
        let out = lex(&format!("{before}{middle}{after}"));
        let mut at = 0;
        let start = before.len();
        out.lens.iter().any(|&len| {
            let found = at == start && len as usize == middle.len();
            at += len as usize;
            found
        })
    };
    if !neighbours(token.text()) || !neighbours(&new) {
        return None;
    }
    let diags = shifted(&old.diags, edit, range.clone())?;
    let parent = token.parent();
    let green = token_replaced(old, &parent, range.start, &new);
    Some(Parse {
        green: splice(old, &parent, green),
        diags,
        text_len: (i64::from(old.text_len) + edit.delta()) as u32,
        node_cache: Arc::clone(&old.node_cache),
    })
}

fn token_replaced(old: &Parse, parent: &SyntaxNode, offset: u32, new: &str) -> GreenNode {
    let children = parent
        .children_with_tokens()
        .zip(parent.green().children())
        .map(|(element, kept)| match element {
            SyntaxElement::Token(t) if t.text_range().start == offset && !t.text().is_empty() => {
                Green::Token(old.node_cache.token(t.kind(), new))
            }
            _ => kept.clone(),
        })
        .collect();
    old.node_cache.node(parent.kind(), children)
}

/// Whether `node` is braces that can be parsed on their own around `edit`.
fn contains_edit(node: &SyntaxNode, edit: Edit) -> bool {
    let braces = matches!(
        node.kind(),
        BLOCK
            | FIELD_LIST
            | CLASS_FIELD_LIST
            | VARIANT_LIST
            | TRAIT_MEMBER_LIST
            | EXTEND_MEMBER_LIST
    );
    if !braces {
        return false;
    }
    let tokens: Vec<_> = node
        .children_with_tokens()
        .filter_map(SyntaxElement::into_token)
        .collect();
    let open = tokens.iter().find(|t| t.kind() == L_BRACE);
    let close = tokens.last().filter(|t| t.kind() == R_BRACE);
    let ends = close.is_some_and(|c| c.text_range().end == node.text_range().end);
    ends && open.is_some_and(|o| o.text_range().end <= edit.start)
        && close.is_some_and(|c| edit.end <= c.text_range().start)
}

fn block(old: &Parse, edit: Edit, file: FileId, limits: &Limits) -> Option<Parse> {
    // Recovery looks beyond a block, so only a clean file is patched.
    if !old.diags.is_empty() {
        return None;
    }
    let covering = old.syntax().covering_element(edit.start..edit.end);
    let start = match covering {
        SyntaxElement::Node(node) => node,
        SyntaxElement::Token(token) => token.parent(),
    };
    let node = start.ancestors().find(|n| contains_edit(n, edit))?;
    if node.ancestors().count() > MAX_ANCESTORS {
        return None;
    }
    let range = node.text_range();
    let local = Edit {
        start: edit.start - range.start,
        end: edit.end - range.start,
        insert: edit.insert,
    };
    let text = local.apply(&node.text());
    let conformance = node
        .parent()
        .is_some_and(|p| p.children_with_tokens().any(|e| e.kind() == COLON));
    let source = Source {
        text: &text,
        file,
        expn: ExpnId::USER,
        limits,
    };
    let parsed = source.parse_braces(node.kind(), conformance, Arc::clone(&old.node_cache))?;
    let mut top = parsed.green.children().iter();
    let (Some(Green::Node(new)), None) = (top.next(), top.next()) else {
        return None;
    };
    let closed = new.tokens().last().is_some_and(|t| t.kind() == R_BRACE);
    if !parsed.diags.is_empty() || new.kind() != node.kind() || !closed {
        return None;
    }
    Some(Parse {
        green: splice(old, &node, new.clone()),
        diags: Vec::new(),
        text_len: (i64::from(old.text_len) + edit.delta()) as u32,
        node_cache: Arc::clone(&old.node_cache),
    })
}
