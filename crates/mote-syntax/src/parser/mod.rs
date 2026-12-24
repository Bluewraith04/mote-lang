//! The parser emits events; it never builds the tree itself.

mod expr;
mod items;
mod stmt;
mod types;

use std::collections::HashSet;

use mote_base::{CancelToken, Code, Diag, ExpnId, FileId, Limits, Span, stack_guard};

use crate::kind::SyntaxKind::{self, *};
use crate::lexer::LexOutput;
use crate::messages::diag;

/// Peeks without consuming before the parser gives up.
const MAX_STALL: u32 = 10_000_000;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Event {
    /// Opens a node; `forward` is the distance to the Start of its parent.
    Start {
        kind: SyntaxKind,
        forward: Option<u32>,
    },
    /// Consumes `len` bytes of source as one token.
    Token {
        kind: SyntaxKind,
        len: u32,
    },
    Finish,
    Abandoned,
}

/// A significant token.
#[derive(Clone, Copy)]
struct Tok {
    kind: SyntaxKind,
    start: u32,
    len: u32,
    /// A line break separates it from the token before.
    broke: bool,
}

/// Whether line breaks can end a statement here.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Lines {
    Matter,
    Ignored,
}

pub(crate) struct Marker(usize);

#[derive(Clone, Copy)]
pub(crate) struct Done {
    at: usize,
    pub(crate) kind: SyntaxKind,
}

#[derive(Clone, Copy)]
pub(crate) struct Checkpoint {
    events: usize,
    errors: usize,
    closed: usize,
    pos: usize,
    split: u32,
}

/// What parsing produced besides the tree.
pub(crate) struct Output {
    pub(crate) events: Vec<Event>,
    pub(crate) errors: Vec<Diag>,
    pub(crate) cancelled: bool,
}

pub(crate) struct Parser<'a> {
    text: &'a str,
    file: FileId,
    expn: ExpnId,
    toks: Vec<Tok>,
    pos: usize,
    /// Bytes of the current token already consumed.
    split: u32,
    events: Vec<Event>,
    errors: Vec<Diag>,
    /// Offsets with an error, so one token is not reported twice.
    reported: Vec<u32>,
    seen: HashSet<u32>,
    lines: Vec<Lines>,
    /// Closing delimiters awaited, with the offset of their openers.
    closers: Vec<(SyntaxKind, u32)>,
    /// Tokens that closed a generic list, so they can end a line.
    closed: Vec<usize>,
    pub(crate) no_struct: bool,
    /// The next expression may start with `var` or `move`.
    pub(crate) marker: bool,
    depth: u32,
    limits: &'a Limits,
    cancel: Option<&'a CancelToken>,
    steps: std::cell::Cell<u32>,
    dead: bool,
    cancelled: bool,
    unbalanced: bool,
}

/// Kind of what is left of a split punctuation token.
fn rest_kind(rest: &str) -> SyntaxKind {
    match rest {
        ">" => GT,
        ">>" => SHR,
        ">=" => GE,
        "=" => EQ,
        ">>=" => SHR_EQ,
        "?" => QUESTION,
        "." => DOT,
        _ if rest.starts_with('.') => DOT,
        _ => INT,
    }
}

impl<'a> Parser<'a> {
    pub(crate) fn new(
        text: &'a str,
        lexed: &LexOutput,
        file: FileId,
        expn: ExpnId,
        limits: &'a Limits,
        cancel: Option<&'a CancelToken>,
    ) -> Parser<'a> {
        let mut toks = Vec::new();
        let (mut start, mut broke, mut braces) = (0, false, 0i64);
        for (&kind, &len) in lexed.kinds.iter().zip(&lexed.lens) {
            if kind == NEWLINE {
                broke = true;
            } else if !kind.is_trivia() {
                toks.push(Tok {
                    kind,
                    start,
                    len,
                    broke,
                });
                braces += i64::from(kind == L_BRACE) - i64::from(kind == R_BRACE);
                broke = false;
            }
            start += len;
        }
        Parser {
            text,
            file,
            expn,
            events: Vec::with_capacity(toks.len() * 3),
            toks,
            pos: 0,
            split: 0,
            errors: Vec::new(),
            reported: Vec::new(),
            seen: HashSet::new(),
            lines: vec![Lines::Matter],
            closers: Vec::new(),
            closed: Vec::new(),
            no_struct: false,
            marker: false,
            depth: 0,
            limits,
            cancel,
            steps: Default::default(),
            dead: false,
            cancelled: false,
            unbalanced: braces > 0,
        }
    }

    pub(crate) fn finish(mut self) -> Output {
        if self.steps.get() > MAX_STALL {
            let at = self.span();
            self.report(Code::E9013, at, None);
        }
        Output {
            events: self.events,
            errors: self.errors,
            cancelled: self.cancelled,
        }
    }

    // Looking at tokens.

    pub(crate) fn nth(&self, n: usize) -> SyntaxKind {
        self.steps.set(self.steps.get() + 1);
        if self.dead || self.steps.get() > MAX_STALL {
            return EOF;
        }
        match self.toks.get(self.pos + n) {
            Some(tok) if n == 0 && self.split > 0 => rest_kind(
                &self.text[(tok.start + self.split) as usize..(tok.start + tok.len) as usize],
            ),
            Some(tok) => tok.kind,
            None => EOF,
        }
    }

    pub(crate) fn current(&self) -> SyntaxKind {
        self.nth(0)
    }

    pub(crate) fn at(&self, kind: SyntaxKind) -> bool {
        self.current() == kind
    }

    pub(crate) fn eof(&self) -> bool {
        self.at(EOF)
    }

    pub(crate) fn current_text(&self) -> &'a str {
        match self.toks.get(self.pos) {
            Some(tok) => {
                &self.text[(tok.start + self.split) as usize..(tok.start + tok.len) as usize]
            }
            None => "",
        }
    }

    /// Text of the token `n` ahead.
    pub(crate) fn nth_text(&self, n: usize) -> &'a str {
        match self.toks.get(self.pos + n) {
            Some(tok) => &self.text[tok.start as usize..(tok.start + tok.len) as usize],
            None => "",
        }
    }

    /// Whether the token `n` ahead touches the one before it.
    pub(crate) fn joined(&self, n: usize) -> bool {
        let at = self.pos + n;
        match (self.toks.get(at.wrapping_sub(1)), self.toks.get(at)) {
            (Some(before), Some(tok)) => before.start + before.len == tok.start,
            _ => false,
        }
    }

    /// Whether the line break before token `i` cannot end a statement.
    fn continues(&self, i: usize) -> bool {
        let tok = self.toks[i];
        let before = i.checked_sub(1).map(|b| self.toks[b].kind);
        let open = before.is_some_and(|kind| {
            let binary = matches!(
                kind,
                PLUS | MINUS
                    | STAR
                    | SLASH
                    | PERCENT
                    | AMP
                    | PIPE
                    | CARET
                    | SHL
                    | SHR
                    | AMP2
                    | PIPE2
                    | EQ2
                    | NEQ
                    | LT
                    | LE
                    | GT
                    | GE
                    | QUESTION2
            );
            let other = matches!(
                kind,
                COMMA
                    | DOT
                    | QUESTION_DOT
                    | ARROW
                    | FAT_ARROW
                    | COLON
                    | L_PAREN
                    | L_BRACKET
                    | L_BRACE
            );
            (binary || other || kind.is_assign()) && self.closed.binary_search(&(i - 1)).is_err()
        });
        let leads = match tok.kind {
            // A capital after the dot is a variant, which starts a line.
            DOT => !self.toks.get(i + 1).is_some_and(|next| {
                self.text[next.start as usize..]
                    .chars()
                    .next()
                    .is_some_and(char::is_uppercase)
            }),
            QUESTION_DOT | QUESTION2 | AMP2 | PIPE2 | KW_ELSE | KW_WHERE | R_PAREN | R_BRACKET
            | R_BRACE | FAT_ARROW => true,
            _ => false,
        };
        open || leads
    }

    /// A line break before token `i` that ends a statement in a block.
    pub(crate) fn breaks(&self, i: usize) -> bool {
        self.toks
            .get(i)
            .is_some_and(|tok| tok.broke && !self.continues(i))
    }

    /// Whether a significant line break precedes the current token.
    pub(crate) fn newline(&self) -> bool {
        self.split == 0 && self.lines.last() == Some(&Lines::Matter) && self.breaks(self.pos)
    }

    pub(crate) fn position(&self) -> usize {
        self.pos
    }

    /// Position and split, which change whenever anything is consumed.
    pub(crate) fn progress(&self) -> (usize, u32) {
        (self.pos, self.split)
    }

    pub(crate) fn kind_at(&self, index: usize) -> SyntaxKind {
        self.toks.get(index).map_or(EOF, |tok| tok.kind)
    }

    // Consuming.

    fn advance(&mut self) {
        self.pos += 1;
        self.split = 0;
        self.steps.set(0);
        if self.pos.is_multiple_of(4096) && self.cancel.is_some_and(CancelToken::is_cancelled) {
            self.cancelled = true;
            self.dead = true;
        }
    }

    pub(crate) fn bump_as(&mut self, kind: SyntaxKind) {
        let Some(&tok) = self.toks.get(self.pos) else {
            return;
        };
        if self.dead {
            return;
        }
        self.events.push(Event::Token {
            kind,
            len: tok.len - self.split,
        });
        self.advance();
    }

    pub(crate) fn bump(&mut self) {
        self.bump_as(self.current());
    }

    /// Consumes the first `len` bytes of the current token.
    pub(crate) fn bump_part(&mut self, kind: SyntaxKind, len: u32) {
        let Some(&tok) = self.toks.get(self.pos) else {
            return;
        };
        self.events.push(Event::Token { kind, len });
        self.split += len;
        if self.split >= tok.len {
            self.advance();
        }
    }

    pub(crate) fn eat(&mut self, kind: SyntaxKind) -> bool {
        let found = self.at(kind);
        if found {
            self.bump();
        }
        found
    }

    /// Consumes a `>` that closes a generic list, splitting a longer token.
    pub(crate) fn eat_gt(&mut self) -> bool {
        if !self.current_text().starts_with('>') {
            return false;
        }
        self.closed.push(self.pos);
        self.bump_part(GT, 1);
        true
    }

    // Nodes.

    pub(crate) fn start(&mut self) -> Marker {
        self.events.push(Event::Start {
            kind: ERROR,
            forward: None,
        });
        Marker(self.events.len() - 1)
    }

    pub(crate) fn done(&mut self, marker: Marker, kind: SyntaxKind) -> Done {
        if let Event::Start { kind: slot, .. } = &mut self.events[marker.0] {
            *slot = kind;
        }
        self.events.push(Event::Finish);
        Done { at: marker.0, kind }
    }

    pub(crate) fn abandon(&mut self, marker: Marker) {
        self.events[marker.0] = Event::Abandoned;
    }

    /// Opens a node around a finished one.
    pub(crate) fn precede(&mut self, done: Done) -> Marker {
        let marker = self.start();
        if let Event::Start { forward, .. } = &mut self.events[done.at] {
            *forward = Some((marker.0 - done.at) as u32);
        }
        marker
    }

    pub(crate) fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            events: self.events.len(),
            errors: self.errors.len(),
            closed: self.closed.len(),
            pos: self.pos,
            split: self.split,
        }
    }

    pub(crate) fn failed_since(&self, mark: Checkpoint) -> bool {
        self.errors.len() > mark.errors
    }

    pub(crate) fn rollback(&mut self, mark: Checkpoint) {
        self.events.truncate(mark.events);
        self.errors.truncate(mark.errors);
        for offset in self.reported.drain(mark.errors..) {
            self.seen.remove(&offset);
        }
        self.closed.truncate(mark.closed);
        self.pos = mark.pos;
        self.split = mark.split;
    }

    // Errors.

    /// Span of the current token, or the end of the file.
    pub(crate) fn span(&self) -> Span {
        let (lo, hi) = match self.toks.get(self.pos) {
            Some(tok) => (tok.start + self.split, tok.start + tok.len),
            None => (self.text.len() as u32, self.text.len() as u32),
        };
        self.make_span(lo, hi)
    }

    pub(crate) fn make_span(&self, lo: u32, hi: u32) -> Span {
        Span::new(self.file, lo, hi).with_expn(self.expn)
    }

    /// Records a diagnostic unless its place already has one.
    pub(crate) fn push_error(&mut self, offset: u32, error: Diag) {
        if self.seen.insert(offset) {
            self.reported.push(offset);
            self.errors.push(error);
        }
    }

    pub(crate) fn report(&mut self, code: Code, at: Span, label: Option<String>) {
        self.push_error(at.lo(), diag(code, at, label));
    }

    pub(crate) fn error(&mut self, code: Code) {
        let at = self.span();
        self.report(code, at, None);
    }

    pub(crate) fn expected(&mut self, code: Code, what: &str) {
        let at = self.span();
        self.report(code, at, Some(format!("expected {what}")));
    }

    /// Reports the current token and wraps it in an error node.
    pub(crate) fn error_bump(&mut self, code: Code, what: &str) {
        self.expected(code, what);
        self.skip_one();
    }

    pub(crate) fn skip_one(&mut self) {
        if !self.eof() {
            let marker = self.start();
            self.bump();
            self.done(marker, ERROR);
        }
    }

    /// Whether the current token could follow a token that is missing.
    fn plausible(&self) -> bool {
        let kind = self.current();
        kind == EOF
            || kind.is_closer()
            || matches!(kind, L_BRACE | ARROW | FAT_ARROW | EQ)
            || self.newline()
            || self.at_item_keyword()
    }

    pub(crate) fn missing(&mut self) {
        self.events.push(Event::Token {
            kind: MISSING,
            len: 0,
        });
    }

    pub(crate) fn expect(&mut self, kind: SyntaxKind) -> bool {
        if self.eat(kind) {
            return true;
        }
        let what = format!("`{}`", kind.text());
        if kind.is_closer() || kind == COMMA || kind == GT {
            let code = if kind == COMMA {
                Code::E0103
            } else {
                Code::E0102
            };
            self.expected(code, &what);
            if self.plausible() {
                self.missing();
            }
        } else {
            self.expected(Code::E0100, &what);
        }
        false
    }

    // Delimiters and depth.

    /// Consumes an opener and awaits its closer.
    pub(crate) fn open(&mut self, closer: SyntaxKind, lines: Lines) {
        self.closers.push((closer, self.span().lo()));
        self.lines.push(lines);
        self.bump();
    }

    pub(crate) fn ignore_lines(&mut self) {
        if let Some(top) = self.lines.last_mut() {
            *top = Lines::Ignored;
        }
    }

    /// Consumes the awaited closer, reporting a wrong or missing one.
    pub(crate) fn close(&mut self) {
        let Some((closer, opened)) = self.closers.pop() else {
            return;
        };
        self.lines.pop();
        if closer == GT {
            if !self.eat_gt() {
                self.expect(GT);
            }
            return;
        }
        if self.eat(closer) {
            return;
        }
        let found = self.current();
        if found.is_closer() && !self.closers.iter().any(|&(c, _)| c == found) {
            let at = self.span();
            let open = self.make_span(opened, opened + 1);
            let error = diag(Code::E0104, at, None).secondary(open, "opened here");
            self.push_error(at.lo(), error);
            self.skip_one();
            return;
        }
        let at = self.span();
        let open = self.make_span(opened, opened + 1);
        let label = format!("expected `{}`", closer.text());
        let error = diag(Code::E0102, at, Some(label)).secondary(open, "opened here");
        self.push_error(at.lo(), error);
        if self.plausible() {
            self.missing();
        }
    }

    /// Whether the current closer belongs to an outer construct.
    pub(crate) fn at_outer_closer(&self) -> bool {
        let found = self.current();
        let inner = self.closers.len().saturating_sub(1);
        found.is_closer()
            && self.closers.last().is_some_and(|&(c, _)| c != found)
            && self.closers[..inner].iter().any(|&(c, _)| c == found)
    }

    pub(crate) fn at_item_keyword(&self) -> bool {
        matches!(
            self.current(),
            KW_FN
                | KW_STRUCT
                | KW_CLASS
                | KW_ENUM
                | KW_TRAIT
                | KW_EXTEND
                | KW_CONST
                | KW_STATIC
                | KW_TYPE
                | KW_IMPORT
                | KW_INCLUDE
                | KW_PUB
                | AT
        )
    }

    /// An item keyword at the start of a line ends what a broken file left
    /// open. A file with balanced braces and no error is never affected.
    pub(crate) fn resync(&mut self, errors_at_open: usize) -> bool {
        if !self.at_item_keyword() || self.at(AT) {
            return false;
        }
        let start = self.span().lo() as usize;
        let unindented = start == 0 || self.text.as_bytes()[start - 1] == b'\n';
        unindented && (self.unbalanced || self.errors.len() > errors_at_open)
    }

    pub(crate) fn error_count(&self) -> usize {
        self.errors.len()
    }

    /// Runs a nested rule unless the nesting limit is reached.
    pub(crate) fn nested<R>(&mut self, rule: impl FnOnce(&mut Self) -> R) -> Option<R> {
        if self.depth >= self.limits.expr_nesting {
            let at = self.span();
            let error = self.limits.nesting_error(at);
            // One report for the whole construct, however often it is met.
            if self.seen.insert(u32::MAX) {
                self.reported.push(u32::MAX);
                self.errors.push(error);
            }
            self.skip_construct();
            return None;
        }
        self.depth += 1;
        let result = stack_guard(|| rule(self));
        self.depth -= 1;
        Some(result)
    }

    /// Wraps everything up to the matching closer in one error node.
    fn skip_construct(&mut self) {
        let marker = self.start();
        let mut open = 0u32;
        while !self.eof() {
            let kind = self.current();
            if kind.is_closer() {
                if open == 0 {
                    break;
                }
                open -= 1;
            } else if matches!(kind, L_PAREN | L_BRACKET | L_BRACE) {
                open += 1;
            } else if open == 0 && self.newline() {
                break;
            }
            self.bump();
        }
        self.done(marker, ERROR);
    }
}
