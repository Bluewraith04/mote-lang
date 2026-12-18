//! Replays parser events into a green tree and places the trivia.

use crate::green::{Green, GreenNode, NodeCache, Tables};
use crate::kind::SyntaxKind::{self, *};
use crate::lexer::LexOutput;
use crate::parser::Event;
use std::sync::MutexGuard;

#[derive(Clone, Copy)]
enum Op {
    Open(SyntaxKind),
    Token(SyntaxKind, u32),
    Close,
}

/// Opens each node inside its parent, which is recorded after it.
fn ordered(mut events: Vec<Event>) -> Vec<Op> {
    let mut ops = Vec::with_capacity(events.len());
    let mut chain = Vec::new();
    for at in 0..events.len() {
        match events[at] {
            Event::Start { kind, forward } => {
                chain.push(kind);
                let (mut from, mut next) = (at, forward);
                while let Some(distance) = next {
                    from += distance as usize;
                    let Event::Start { kind, forward } = events[from] else {
                        break;
                    };
                    chain.push(kind);
                    next = forward;
                    events[from] = Event::Abandoned;
                }
                ops.extend(chain.drain(..).rev().map(Op::Open));
            }
            Event::Token { kind, len } => ops.push(Op::Token(kind, len)),
            Event::Finish => ops.push(Op::Close),
            Event::Abandoned => {}
        }
    }
    ops
}

fn documentable(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        FN_ITEM
            | STRUCT_ITEM
            | CLASS_ITEM
            | ENUM_ITEM
            | TRAIT_ITEM
            | EXTEND_ITEM
            | CONST_ITEM
            | STATIC_ITEM
            | TYPE_ITEM
            | IMPORT_ITEM
            | INCLUDE_ITEM
            | FIELD
            | CLASS_FIELD
            | TUPLE_FIELD
            | VARIANT
            | PARAM
            | SELF_PARAM
            | ASSOC_TYPE
            | ASSOC_CONST
            | INCLUDE_MEMBER
    )
}

struct Builder<'a> {
    text: &'a str,
    lexed: &'a LexOutput,
    cache: MutexGuard<'a, Tables>,
    /// Next raw token and the bytes of it already used.
    raw: usize,
    used: u32,
    offset: u32,
    /// Open nodes, each with the index of its first child.
    stack: Vec<(SyntaxKind, usize)>,
    children: Vec<Green>,
    /// Offsets of doc comments that nothing documents.
    orphans: Vec<(u32, u32)>,
}

/// The tree and the ranges of doc comments that document nothing.
pub(crate) fn build(
    text: &str,
    lexed: &LexOutput,
    events: Vec<Event>,
    cache: &NodeCache,
) -> (GreenNode, Vec<(u32, u32)>) {
    let ops = ordered(events);
    let mut builder = Builder {
        text,
        lexed,
        cache: cache.lock(),
        raw: 0,
        used: 0,
        offset: 0,
        stack: Vec::new(),
        children: Vec::new(),
        orphans: Vec::new(),
    };
    let mut at = 0;
    while at < ops.len() {
        match ops[at] {
            Op::Open(kind) => {
                builder.trailing();
                builder.stack.push((kind, builder.children.len()));
                let root = builder.stack.len() == 1;
                if root {
                    builder.header();
                    builder.inner_docs();
                }
                // Leading trivia belongs to the outermost node of a run.
                let after_open = at > 0 && matches!(ops[at - 1], Op::Open(_)) && !root;
                let has_token = ops[at + 1..]
                    .iter()
                    .find(|op| !matches!(op, Op::Open(_)))
                    .is_some_and(|op| matches!(op, Op::Token(_, len) if *len > 0));
                let parent_is_root = builder.stack.len() == 2;
                if !root && has_token && (!after_open || parent_is_root) {
                    builder.leading(Some(kind));
                }
            }
            Op::Token(kind, len) => {
                builder.trailing_before_token(len);
                builder.token(kind, len);
                if kind == L_BRACE && builder.stack.last().is_some_and(|n| n.0 == BLOCK) {
                    builder.inner_docs();
                }
            }
            Op::Close => {
                let last_of_run = !matches!(ops.get(at + 1), Some(Op::Close));
                let before_root = at + 2 == ops.len();
                if builder.stack.len() == 1 {
                    builder.rest();
                } else if last_of_run || before_root {
                    builder.trailing();
                }
                let (kind, from) = builder.stack.pop().expect("events are balanced");
                let node = builder.cache.node(kind, &mut builder.children, from);
                if builder.stack.is_empty() {
                    return (node, builder.orphans);
                }
                builder.children.push(Green::Node(node));
            }
        }
        at += 1;
    }
    unreachable!("the root is closed by the last event")
}

impl Builder<'_> {
    fn kind(&self, raw: usize) -> Option<SyntaxKind> {
        self.lexed.kinds.get(raw).copied()
    }

    fn token(&mut self, kind: SyntaxKind, len: u32) {
        let text = &self.text[self.offset as usize..(self.offset + len) as usize];
        let token = Green::Token(self.cache.token(kind, text));
        self.children.push(token);
        self.offset += len;
        if len > 0 {
            self.used += len;
            if self.used >= self.lexed.lens[self.raw] {
                self.raw += 1;
                self.used = 0;
            }
        }
    }

    fn raw_token(&mut self) {
        let kind = self.lexed.kinds[self.raw];
        if matches!(kind, DOC_COMMENT | INNER_DOC_COMMENT) {
            let end = self.offset + self.lexed.lens[self.raw];
            self.orphans.push((self.offset, end));
        }
        self.token(kind, self.lexed.lens[self.raw] - self.used);
    }

    /// Raw index after the comments that end the current line.
    fn trailing_end(&self) -> usize {
        let mut end = self.raw;
        let mut at = self.raw;
        while let Some(kind) = self.kind(at) {
            match kind {
                LINE_COMMENT | BLOCK_COMMENT => end = at + 1,
                WHITESPACE => {}
                _ => break,
            }
            at += 1;
        }
        end
    }

    fn trailing(&mut self) {
        // A comment at the start of the file leads the first node.
        if self.offset == 0 {
            return;
        }
        let end = self.trailing_end();
        while self.raw < end {
            self.raw_token();
        }
    }

    /// Before a token, every remaining trivia joins the current node.
    fn trailing_before_token(&mut self, len: u32) {
        if len == 0 {
            self.trailing();
        } else {
            self.leading(None);
        }
    }

    /// Consumes trivia, recording which doc comments `node` documents.
    fn leading(&mut self, node: Option<SyntaxKind>) {
        while self.kind(self.raw).is_some_and(SyntaxKind::is_trivia) && self.used == 0 {
            let doc = self.kind(self.raw) == Some(DOC_COMMENT) && node.is_some_and(documentable);
            self.raw_token();
            if doc {
                self.orphans.pop();
            }
        }
    }

    /// A byte order mark and a shebang line stay outside every item.
    fn header(&mut self) {
        while matches!(self.kind(self.raw), Some(BOM | SHEBANG)) {
            self.raw_token();
        }
    }

    /// `//!` lines at the start of a file or block.
    fn inner_docs(&mut self) {
        let mut at = self.raw;
        let mut end = self.raw;
        while let Some(kind) = self.kind(at).filter(|k| k.is_trivia()) {
            if kind == INNER_DOC_COMMENT {
                end = at + 1;
            } else if matches!(kind, LINE_COMMENT | BLOCK_COMMENT | DOC_COMMENT) {
                break;
            }
            at += 1;
        }
        while self.raw < end {
            let doc = self.kind(self.raw) == Some(INNER_DOC_COMMENT);
            self.raw_token();
            if doc {
                self.orphans.pop();
            }
        }
    }

    /// Everything left, so the tree always prints back to the input.
    fn rest(&mut self) {
        while self.raw < self.lexed.kinds.len() {
            self.raw_token();
        }
    }
}
