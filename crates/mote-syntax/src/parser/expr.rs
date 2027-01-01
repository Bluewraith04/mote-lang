//! Expressions, by operator binding power.

use mote_base::Code;

use super::{Done, Lines, Parser};
use crate::kind::SyntaxKind::{self, *};
use crate::literals;
use crate::messages::diag;

/// Most tokens a generic argument probe reads.
const PROBE_TOKENS: usize = 256;

const PREFIX: u8 = 140;
const POSTFIX: u8 = 150;
const COMPARE: u8 = 50;
const AS: u8 = 130;

/// Left and right binding power and the node of an infix operator.
fn infix(kind: SyntaxKind) -> Option<(u8, u8, SyntaxKind)> {
    let binary = |left, right| Some((left, right, BINARY_EXPR));
    match kind {
        STAR | SLASH | PERCENT => binary(120, 121),
        PLUS | MINUS => binary(110, 111),
        SHL | SHR => binary(100, 101),
        AMP => binary(90, 91),
        CARET => binary(80, 81),
        PIPE => binary(70, 71),
        QUESTION2 => binary(60, 60),
        EQ2 | NEQ | LT | LE | GT | GE => binary(COMPARE, 51),
        AMP2 => binary(40, 41),
        PIPE2 => binary(30, 31),
        DOT2 | DOT2_EQ => Some((20, 21, RANGE_EXPR)),
        k if k.is_assign() => Some((10, 10, ASSIGN_EXPR)),
        _ => None,
    }
}

fn is_name_start(kind: SyntaxKind) -> bool {
    matches!(kind, IDENT | KW_SELF | KW_SELF_TYPE | KW_SUPER)
}

impl Parser<'_> {
    pub(crate) fn starts_expr(&self) -> bool {
        let kind = self.current();
        kind.is_literal()
            || is_name_start(kind)
            || matches!(
                kind,
                FSTRING_START
                    | DOT
                    | L_PAREN
                    | L_BRACKET
                    | L_BRACE
                    | PIPE
                    | PIPE2
                    | MINUS
                    | BANG
                    | TILDE
                    | DOT2
                    | DOT2_EQ
                    | AT
                    | KW_IF
                    | KW_MATCH
                    | KW_LOOP
                    | KW_WHILE
                    | KW_FOR
                    | KW_WITH
                    | KW_SCOPE
                    | KW_SPAWN
                    | KW_COMPTIME
                    | KW_UNSAFE
                    | KW_RETURN
                    | KW_BREAK
                    | KW_CONTINUE
                    | KW_VAR
                    | KW_MOVE
                    | KW_LET
            )
    }

    pub(crate) fn expr(&mut self) -> Option<Done> {
        self.expr_bp(0)
    }

    /// Lets the next expression start with a `var` or `move` marker.
    pub(crate) fn marker_allowed(&mut self) {
        self.marker = true;
    }

    fn expr_bp(&mut self, min: u8) -> Option<Done> {
        let marker = std::mem::take(&mut self.marker);
        self.nested(|p| p.operators(min, marker)).flatten()
    }

    fn operators(&mut self, min: u8, marker: bool) -> Option<Done> {
        let mut lhs = self.primary(marker)?;
        // Whether `lhs` is a comparison or range at this level.
        let (mut compared, mut ranged) = (false, false);
        loop {
            if self.newline() {
                break;
            }
            if let Some(next) = self.postfix(lhs) {
                lhs = next;
                continue;
            }
            if self.at(KW_AS) && AS >= min {
                let m = self.precede(lhs);
                self.bump();
                self.ty();
                lhs = self.done(m, CAST_EXPR);
                continue;
            }
            let Some((left, right, node)) = infix(self.current()) else {
                break;
            };
            if left < min {
                break;
            }
            if compared && left == COMPARE {
                self.error(Code::E0210);
            }
            if ranged && node == RANGE_EXPR {
                self.error(Code::E0262);
            }
            compared = left == COMPARE;
            ranged = node == RANGE_EXPR;
            let m = self.precede(lhs);
            self.bump();
            let open_end = node == RANGE_EXPR
                && (!self.starts_expr() || self.newline() || (self.no_struct && self.at(L_BRACE)));
            if !open_end {
                self.expr_bp(right);
            }
            lhs = self.done(m, node);
        }
        Some(lhs)
    }

    /// Whether `{` begins fields, as after a struct name.
    fn looks_like_fields(&self) -> bool {
        self.nth(1) == IDENT
            && (self.nth(2) == COMMA
                || self.nth(2) == COLON && !matches!(self.nth(3), KW_LOOP | KW_WHILE | KW_FOR))
    }

    /// Whether more of a head follows the braces that open here.
    fn body_follows(&self) -> bool {
        let mut depth = 0u32;
        for index in self.position().. {
            match self.kind_at(index) {
                L_BRACE => depth += 1,
                R_BRACE => depth -= 1,
                EOF => break,
                _ => {}
            }
            if depth == 0 {
                let next = self.kind_at(index + 1);
                return next == L_BRACE || infix(next).is_some() || next == DOT;
            }
        }
        false
    }

    /// Applies one postfix operator, if one follows.
    fn postfix(&mut self, lhs: Done) -> Option<Done> {
        Some(match self.current() {
            L_PAREN => {
                let m = self.precede(lhs);
                self.arg_list();
                self.done(m, CALL_EXPR)
            }
            L_BRACKET => {
                let m = self.precede(lhs);
                self.open(R_BRACKET, Lines::Ignored);
                let outer = std::mem::take(&mut self.no_struct);
                self.expr();
                self.no_struct = outer;
                self.close();
                self.done(m, INDEX_EXPR)
            }
            DOT => self.field_or_method(lhs),
            QUESTION_DOT => {
                let m = self.precede(lhs);
                self.bump();
                self.name_ref();
                self.expr_generics();
                self.done(m, OPT_CHAIN_EXPR)
            }
            QUESTION => {
                let m = self.precede(lhs);
                self.bump();
                self.done(m, TRY_EXPR)
            }
            BANG => {
                let m = self.precede(lhs);
                self.bump();
                if self.at(IDENT) && self.joined(0) {
                    self.error(Code::E0200);
                }
                self.done(m, UNWRAP_EXPR)
            }
            L_BRACE if matches!(lhs.kind, PATH_EXPR | FIELD_EXPR) => {
                if self.no_struct {
                    if !self.looks_like_fields() || !self.body_follows() {
                        return None;
                    }
                    self.error(Code::E0130);
                }
                self.struct_literal(lhs)
            }
            _ => return None,
        })
    }

    /// `.name`, `.name(..)` or `.0`.
    fn field_or_method(&mut self, lhs: Done) -> Done {
        let m = self.precede(lhs);
        self.bump();
        match self.current() {
            INT => {
                if self.current_text().bytes().any(|b| !b.is_ascii_digit()) {
                    self.error(Code::E0260);
                }
                self.bump();
                self.done(m, FIELD_EXPR)
            }
            FLOAT => {
                // `t.0.1` lexes as a float; it is two fields.
                let text = self.current_text();
                let plain = text.bytes().all(|b| b.is_ascii_digit() || b == b'.');
                let Some(dot) = text.find('.').filter(|_| plain) else {
                    self.error(Code::E0100);
                    self.bump();
                    return self.done(m, FIELD_EXPR);
                };
                let rest = (text.len() - dot - 1) as u32;
                self.bump_part(INT, dot as u32);
                let first = self.done(m, FIELD_EXPR);
                let second = self.precede(first);
                self.bump_part(DOT, 1);
                self.bump_part(INT, rest);
                self.done(second, FIELD_EXPR)
            }
            k if k.is_word() => {
                self.name_ref();
                self.expr_generics();
                if self.at(L_PAREN) && !self.newline() {
                    self.arg_list();
                    self.done(m, METHOD_CALL)
                } else {
                    self.done(m, FIELD_EXPR)
                }
            }
            _ => {
                self.expected(Code::E0100, "a name");
                self.done(m, FIELD_EXPR)
            }
        }
    }

    /// Generic arguments if `<` here reads as such, else nothing is consumed.
    fn expr_generics(&mut self) -> bool {
        if !self.at(LT) || self.newline() {
            return false;
        }
        let spaced = !self.joined(0);
        let mark = self.checkpoint();
        let start = self.position();
        self.generic_args();
        let follows = self.newline()
            || matches!(
                self.current(),
                L_PAREN
                    | R_PAREN
                    | L_BRACE
                    | R_BRACKET
                    | R_BRACE
                    | COMMA
                    | SEMI
                    | COLON
                    | DOT
                    | QUESTION_DOT
                    | QUESTION
                    | BANG
                    | EQ2
                    | NEQ
                    | AMP2
                    | PIPE2
                    | QUESTION2
                    | EQ
                    | EOF
            );
        if self.failed_since(mark) || !follows || self.position() - start > PROBE_TOKENS {
            self.rollback(mark);
            return false;
        }
        // `a < b > (c)`: spaced like comparisons, with one bare name inside.
        let one_name = self.position() - start == 3 && self.kind_at(start + 1) == IDENT;
        if spaced && one_name && self.at(L_PAREN) {
            self.error(Code::W0030);
        }
        true
    }

    pub(crate) fn literal(&mut self) -> Option<Done> {
        if !self.current().is_literal() {
            return None;
        }
        let (kind, text, at) = (self.current(), self.current_text(), self.span());
        for fault in literals::validate(kind, text) {
            let lo = at.lo() + fault.at.start as u32;
            let span = self.make_span(lo, at.lo() + fault.at.end as u32);
            self.push_error(lo, diag(fault.code, span, None));
        }
        let m = self.start();
        self.bump();
        Some(self.done(m, LITERAL))
    }

    fn primary(&mut self, marker: bool) -> Option<Done> {
        let kind = self.current();
        if kind.is_literal() {
            return self.literal();
        }
        Some(match kind {
            FSTRING_START => self.fstring(),
            IDENT if self.nth(1) == COLON && matches!(self.nth(2), KW_LOOP | KW_WHILE | KW_FOR) => {
                self.loop_expr()
            }
            k if is_name_start(k) => {
                let m = self.start();
                self.segment(true);
                self.done(m, PATH_EXPR)
            }
            DOT => {
                let m = self.start();
                self.bump();
                self.segment(true);
                self.done(m, PATH_EXPR)
            }
            L_PAREN => self.parenthesized(),
            L_BRACKET => self.array(),
            L_BRACE => self.braces(),
            PIPE | PIPE2 => self.closure(),
            MINUS | BANG | TILDE => {
                let m = self.start();
                self.bump();
                self.expr_bp(PREFIX);
                self.done(m, PREFIX_EXPR)
            }
            DOT2 | DOT2_EQ => {
                let m = self.start();
                self.bump();
                if self.starts_expr() && !self.newline() {
                    self.expr_bp(21);
                }
                self.done(m, RANGE_EXPR)
            }
            KW_VAR | KW_MOVE => {
                let m = self.start();
                if !marker {
                    self.error(Code::E0230);
                }
                self.bump();
                self.expr_bp(POSTFIX);
                self.done(m, MARKED_EXPR)
            }
            KW_LET => {
                let m = self.start();
                self.error(Code::E0270);
                self.bump();
                self.pattern();
                self.expect(EQ);
                self.expr_bp(COMPARE);
                self.done(m, LET_COND)
            }
            KW_IF => self.if_expr(),
            KW_MATCH => self.match_expr(),
            KW_LOOP | KW_WHILE | KW_FOR => self.loop_expr(),
            KW_WITH => self.with_expr(),
            KW_SCOPE => self.block_form(SCOPE_EXPR),
            KW_UNSAFE => self.block_form(UNSAFE_EXPR),
            KW_SPAWN => {
                let m = self.start();
                self.bump();
                if self.at(L_BRACE) {
                    self.block();
                } else {
                    self.expr_bp(POSTFIX);
                }
                self.done(m, SPAWN_EXPR)
            }
            KW_COMPTIME => {
                let m = self.start();
                self.bump();
                if self.at(L_BRACE) {
                    self.block();
                } else {
                    self.expr();
                }
                self.done(m, COMPTIME_EXPR)
            }
            KW_RETURN => {
                let m = self.start();
                self.bump();
                self.trailing_value();
                self.done(m, RETURN_EXPR)
            }
            KW_BREAK => {
                let m = self.start();
                self.bump();
                if self.at(IDENT) && !self.newline() && self.label_follows() {
                    self.label_ref();
                }
                self.trailing_value();
                self.done(m, BREAK_EXPR)
            }
            KW_CONTINUE => {
                let m = self.start();
                self.bump();
                if self.at(IDENT) && !self.newline() {
                    self.label_ref();
                }
                self.done(m, CONTINUE_EXPR)
            }
            AT => {
                let m = self.start();
                self.bump();
                self.name_ref();
                self.expr_generics();
                if self.at(L_PAREN) && !self.newline() {
                    self.arguments(true);
                }
                self.done(m, BUILTIN_CALL)
            }
            _ => {
                if kind.is_closer() || matches!(kind, EOF | COMMA | SEMI) || self.newline() {
                    self.expected(Code::E0112, "an expression");
                } else {
                    self.error_bump(Code::E0112, "an expression");
                }
                return None;
            }
        })
    }

    /// A lone name after `break` is a label when a value or the end follows.
    fn label_follows(&mut self) -> bool {
        let mark = self.checkpoint();
        self.bump();
        let ends = self.newline() || !infix(self.current()).is_some() || self.at(MINUS);
        let chained = matches!(
            self.current(),
            DOT | L_BRACKET | QUESTION | BANG | QUESTION_DOT
        ) || self.at(L_PAREN) && self.joined(0);
        self.rollback(mark);
        ends && !chained
    }

    fn label_ref(&mut self) {
        let m = self.start();
        self.name_ref();
        self.done(m, LABEL);
    }

    fn trailing_value(&mut self) {
        let brace = self.no_struct && self.at(L_BRACE);
        if self.starts_expr() && !self.newline() && !brace {
            self.expr();
        }
    }

    pub(crate) fn segment(&mut self, in_expr: bool) {
        let m = self.start();
        self.name_ref();
        if in_expr {
            self.expr_generics();
        } else if self.at(LT) {
            self.generic_args();
        }
        self.done(m, PATH_SEGMENT);
    }

    fn parenthesized(&mut self) -> Done {
        let m = self.start();
        self.open(R_PAREN, Lines::Ignored);
        let outer = std::mem::take(&mut self.no_struct);
        self.expr();
        let kind = if self.at(COMMA) {
            while self.eat(COMMA) && !self.at(R_PAREN) && !self.eof() {
                self.expr();
            }
            TUPLE_EXPR
        } else {
            PAREN_EXPR
        };
        self.no_struct = outer;
        self.close();
        self.done(m, kind)
    }

    fn array(&mut self) -> Done {
        let m = self.start();
        let outer = std::mem::take(&mut self.no_struct);
        let errors = self.error_count();
        self.open(R_BRACKET, Lines::Ignored);
        let mut kind = ARRAY_EXPR;
        if !self.at(R_BRACKET) && self.expr().is_some() {
            if self.eat(SEMI) {
                self.expr();
                kind = REPEAT_EXPR;
            } else if !self.eat(COMMA) && !self.current().is_closer() && !self.eof() {
                self.expected(Code::E0103, "`,`");
            }
        }
        if kind == ARRAY_EXPR {
            self.entries(R_BRACKET, errors, |p| p.expr().is_some());
        }
        self.close();
        self.no_struct = outer;
        self.done(m, kind)
    }

    pub(crate) fn arg_list(&mut self) {
        self.arguments(false);
    }

    /// An argument list; a built-in may also bind a name, `name => value`.
    fn arguments(&mut self, binds: bool) {
        let m = self.start();
        let outer = std::mem::take(&mut self.no_struct);
        let mut named = false;
        self.separated(R_PAREN, |p| {
            if p.current().is_word() && (p.nth(1) == COLON || binds && p.nth(1) == FAT_ARROW) {
                named = true;
                let arg = p.start();
                p.name_ref();
                p.bump();
                p.expr();
                p.done(arg, NAMED_ARG);
                return true;
            }
            if !p.starts_expr() {
                return false;
            }
            if named {
                p.error(Code::E0271);
            }
            p.marker_allowed();
            p.expr();
            true
        });
        self.no_struct = outer;
        self.done(m, ARG_LIST);
    }

    fn struct_literal(&mut self, lhs: Done) -> Done {
        let m = self.precede(lhs);
        let outer = std::mem::take(&mut self.no_struct);
        self.open(R_BRACE, Lines::Matter);
        let errors = self.error_count();
        while !self.eof() && !self.at(R_BRACE) && !self.at_outer_closer() && !self.resync(errors) {
            if self.eat(COMMA) || self.eat(SEMI) {
                continue;
            }
            let before = self.progress();
            if self.at(DOT2) {
                let base = self.start();
                self.bump();
                self.expr();
                self.done(base, STRUCT_LIT_BASE);
            } else if self.at(IDENT) || self.at(AT) {
                let field = self.start();
                self.attrs();
                self.name_ref();
                if self.eat(COLON) {
                    self.expr();
                }
                self.done(field, STRUCT_LIT_FIELD);
                if !matches!(self.current(), COMMA | SEMI | R_BRACE | EOF) && !self.newline() {
                    self.expected(Code::E0103, "`,` or a new line");
                }
            }
            if self.progress() == before {
                self.error_bump(Code::E0100, "a field");
            }
        }
        self.close();
        self.no_struct = outer;
        self.done(m, STRUCT_LIT)
    }

    fn closure(&mut self) -> Done {
        let m = self.start();
        if !self.eat(PIPE2) {
            self.open(PIPE, Lines::Ignored);
            while !self.eof() && !self.at(PIPE) {
                let before = self.progress();
                let param = self.start();
                if matches!(self.current(), KW_VAR | KW_MOVE) {
                    self.bump();
                }
                let refutable = self.at(DOT) || self.current().is_literal();
                let pattern = self.pattern_atom();
                if refutable && self.at(PIPE) && self.nth(1) == DOT {
                    self.error(Code::E0220);
                    if let Some(first) = pattern {
                        let or = self.precede(first);
                        while self.at(PIPE) && self.nth(1) == DOT {
                            self.bump();
                            self.pattern_atom();
                        }
                        self.done(or, OR_PAT);
                    }
                }
                if self.eat(COLON) {
                    self.ty();
                }
                self.done(param, CLOSURE_PARAM);
                if !self.eat(COMMA) || self.progress() == before {
                    break;
                }
            }
            self.close();
        }
        if self.at(ARROW) {
            let ret = self.start();
            self.bump();
            self.ty();
            self.done(ret, RET_TYPE);
            self.block();
        } else {
            self.expr();
        }
        self.done(m, CLOSURE)
    }

    fn if_expr(&mut self) -> Done {
        let m = self.start();
        self.bump();
        self.condition();
        self.block();
        if self.eat(KW_ELSE) {
            if self.at(KW_IF) {
                self.if_expr();
            } else {
                self.block();
            }
        }
        self.done(m, IF_EXPR)
    }

    /// Whether a `let` or `var` operand appears before the body.
    fn has_let(&self) -> bool {
        let start = self.position();
        let mut depth = 0i32;
        for index in start..start + PROBE_TOKENS {
            match self.kind_at(index) {
                KW_LET if depth == 0 => return true,
                // The `var` of a `match var` operand is no operand of its own.
                KW_VAR if depth == 0 && (index == start || self.kind_at(index - 1) != KW_MATCH) => {
                    return true;
                }
                L_PAREN | L_BRACKET => depth += 1,
                R_PAREN | R_BRACKET => depth -= 1,
                L_BRACE | EOF => return false,
                _ => {}
            }
        }
        false
    }

    fn condition(&mut self) {
        let outer = std::mem::replace(&mut self.no_struct, true);
        if self.has_let() {
            let chain = self.start();
            loop {
                if self.at(KW_LET) || self.at(KW_VAR) {
                    let atom = self.start();
                    let written_let = self.at(KW_LET);
                    self.bump();
                    // `let var` is not a form of a condition.
                    if written_let && self.at(KW_VAR) {
                        self.error(Code::E0100);
                        self.bump();
                    }
                    self.pattern();
                    self.expect(EQ);
                    self.expr_bp(COMPARE);
                    self.done(atom, LET_COND);
                } else {
                    self.expr_bp(COMPARE);
                }
                if self.at(PIPE2) {
                    self.error(Code::E0270);
                } else if !self.at(AMP2) {
                    break;
                }
                self.bump();
            }
            self.done(chain, COND_CHAIN);
        } else {
            self.expr();
        }
        self.no_struct = outer;
    }

    /// An expression whose `{` starts a body, not a struct literal.
    fn head_expr(&mut self) {
        let outer = std::mem::replace(&mut self.no_struct, true);
        self.expr();
        self.no_struct = outer;
    }

    fn match_expr(&mut self) -> Done {
        let m = self.start();
        self.bump();
        self.eat(KW_VAR);
        self.head_expr();
        if !self.at(L_BRACE) {
            self.expected(Code::E0100, "`{`");
            return self.done(m, MATCH_EXPR);
        }
        let errors = self.error_count();
        self.open(R_BRACE, Lines::Matter);
        let outer = std::mem::take(&mut self.no_struct);
        while !self.eof() && !self.at(R_BRACE) && !self.at_outer_closer() && !self.resync(errors) {
            if self.eat(COMMA) || self.eat(SEMI) {
                continue;
            }
            let before = self.progress();
            let arm = self.start();
            self.attrs();
            self.pattern();
            if self.at(KW_IF) {
                let guard = self.start();
                self.bump();
                self.expr();
                self.done(guard, MATCH_GUARD);
            }
            self.expect(FAT_ARROW);
            self.expr();
            self.done(arm, MATCH_ARM);
            if self.progress() == before {
                self.error_bump(Code::E0111, "a match arm");
            } else if !matches!(self.current(), COMMA | SEMI | R_BRACE | EOF) && !self.newline() {
                self.expected(Code::E0103, "`,` or a new line");
            }
        }
        self.no_struct = outer;
        self.close();
        self.done(m, MATCH_EXPR)
    }

    fn loop_expr(&mut self) -> Done {
        let m = self.start();
        if self.at(IDENT) {
            let label = self.start();
            self.name();
            self.bump();
            self.done(label, LABEL);
        }
        let kind = match self.current() {
            KW_WHILE => {
                self.bump();
                self.condition();
                WHILE_EXPR
            }
            KW_FOR => {
                self.bump();
                self.pattern();
                self.expect(KW_IN);
                self.head_expr();
                FOR_EXPR
            }
            _ => {
                self.bump();
                LOOP_EXPR
            }
        };
        self.block();
        self.done(m, kind)
    }

    fn with_expr(&mut self) -> Done {
        let m = self.start();
        self.bump();
        loop {
            let binding = self.start();
            self.name();
            self.expect(EQ);
            self.head_expr();
            self.done(binding, WITH_BINDING);
            if !self.eat(COMMA) || self.at(L_BRACE) {
                break;
            }
        }
        self.block();
        self.done(m, WITH_EXPR)
    }

    fn block_form(&mut self, kind: SyntaxKind) -> Done {
        let m = self.start();
        self.bump();
        self.block();
        self.done(m, kind)
    }

    fn fstring(&mut self) -> Done {
        let m = self.start();
        self.bump();
        let outer = std::mem::take(&mut self.no_struct);
        loop {
            match self.current() {
                FSTRING_TEXT => self.bump(),
                L_BRACE => self.interpolation(),
                FSTRING_END => {
                    self.bump();
                    break;
                }
                // The lexer reported an f-string left open.
                _ => break,
            }
        }
        self.no_struct = outer;
        self.done(m, FSTRING_EXPR)
    }

    /// `{ expr (: spec)? }` inside an f-string.
    fn interpolation(&mut self) {
        let m = self.start();
        self.open(R_BRACE, Lines::Ignored);
        self.expr();
        if self.eat(COLON) {
            loop {
                match self.current() {
                    FORMAT_SPEC => self.bump(),
                    L_BRACE => {
                        let nested = self.start();
                        self.open(R_BRACE, Lines::Ignored);
                        self.expr();
                        self.eat(FORMAT_SPEC);
                        self.close();
                        self.done(nested, FSPEC_INTERP);
                    }
                    _ => break,
                }
            }
        }
        self.close();
        self.done(m, FSTRING_INTERP);
    }
}
