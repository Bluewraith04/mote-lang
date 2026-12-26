//! Types, bounds and patterns.

use mote_base::Code;

use super::{Done, Lines, Parser};
use crate::kind::SyntaxKind::{self, *};
use crate::messages::diag;

impl Parser<'_> {
    pub(crate) fn ty(&mut self) {
        self.nested(|p| {
            let Some(mut done) = p.type_atom() else {
                return;
            };
            while p.current_text().starts_with('?') && !p.newline() {
                let m = p.precede(done);
                p.bump_part(QUESTION, 1);
                done = p.done(m, OPTION_TYPE);
            }
        });
    }

    fn type_atom(&mut self) -> Option<Done> {
        Some(match self.current() {
            IDENT | KW_SELF | KW_SELF_TYPE | KW_SUPER => {
                let m = self.start();
                self.path_segments();
                self.done(m, PATH_TYPE)
            }
            L_PAREN => self.paren_type(),
            L_BRACKET => {
                let m = self.start();
                self.open(R_BRACKET, Lines::Ignored);
                self.ty();
                self.expect(SEMI);
                self.expr();
                self.close();
                self.done(m, ARRAY_TYPE)
            }
            KW_FN | KW_NOSUSPEND => self.fn_type(true),
            KW_UNSAFE if matches!(self.nth(1), KW_FN | KW_NOSUSPEND) => self.fn_type(true),
            KW_DYN => {
                let m = self.start();
                self.bump();
                self.bounds();
                self.done(m, DYN_TYPE)
            }
            UNDERSCORE => {
                let m = self.start();
                self.bump();
                self.done(m, INFER_TYPE)
            }
            kind => {
                let stays = kind.is_closer()
                    || matches!(kind, EOF | COMMA | EQ | L_BRACE | SEMI | GT)
                    || self.newline();
                if stays {
                    self.expected(Code::E0110, "a type");
                } else {
                    self.error_bump(Code::E0110, "a type");
                }
                return None;
            }
        })
    }

    fn path_segments(&mut self) {
        self.segment(false);
        while self.at(DOT) && !self.newline() && self.nth(1).is_word() {
            self.bump();
            self.segment(false);
        }
    }

    pub(crate) fn path_type(&mut self) {
        if !matches!(self.current(), IDENT | KW_SELF | KW_SELF_TYPE | KW_SUPER) {
            self.expected(Code::E0110, "a type name");
            return;
        }
        let m = self.start();
        self.path_segments();
        self.done(m, PATH_TYPE);
    }

    /// `(T)`, a tuple type or `(T as Trait).Name`.
    fn paren_type(&mut self) -> Done {
        let m = self.start();
        if self.nth(1) == R_PAREN {
            let lo = self.span().lo();
            self.bump();
            let at = self.make_span(lo, self.span().hi());
            let error =
                diag(Code::E0240, at, None).suggest_machine(at, "write the unit type", "Null");
            self.push_error(lo, error);
            self.bump();
            return self.done(m, TUPLE_TYPE);
        }
        self.open(R_PAREN, Lines::Ignored);
        self.ty();
        let kind = if self.eat(KW_AS) {
            self.path_type();
            self.close();
            while self.at(DOT) {
                self.bump();
                self.segment(false);
            }
            return self.done(m, QUAL_PATH_TYPE);
        } else if self.at(COMMA) {
            while self.eat(COMMA) && !self.at(R_PAREN) && !self.eof() {
                self.ty();
            }
            TUPLE_TYPE
        } else {
            PAREN_TYPE
        };
        self.close();
        self.done(m, kind)
    }

    /// `fn(..) -> R`; `send` allows a trailing `+ Send`.
    fn fn_type(&mut self, send: bool) -> Done {
        let m = self.start();
        self.eat(KW_UNSAFE);
        self.eat(KW_NOSUSPEND);
        self.expect(KW_FN);
        if self.at(L_PAREN) {
            self.separated(R_PAREN, |p| {
                if matches!(p.current(), KW_VAR | KW_MOVE) {
                    p.bump();
                }
                p.ty();
                true
            });
        } else {
            self.expected(Code::E0100, "`(`");
        }
        if self.at(ARROW) {
            let ret = self.start();
            self.bump();
            self.ty();
            self.done(ret, RET_TYPE);
        }
        if send && self.at(PLUS) && self.nth_text(1) == "Send" {
            self.bump();
            self.bump();
        }
        self.done(m, FN_TYPE)
    }

    pub(crate) fn bounds(&mut self) {
        let m = self.start();
        loop {
            self.bound();
            if !self.eat(PLUS) {
                break;
            }
        }
        self.done(m, BOUND_LIST);
    }

    fn bound(&mut self) {
        let m = self.start();
        let marked = matches!(self.current(), KW_VAR | KW_MOVE);
        if marked || matches!(self.current(), KW_FN | KW_NOSUSPEND) {
            if marked {
                self.bump();
            }
            self.fn_type(false);
            self.done(m, CALLABLE_BOUND);
        } else {
            self.eat(QUESTION);
            self.path_type();
            self.done(m, BOUND);
        }
    }

    pub(crate) fn generic_args(&mut self) {
        let m = self.start();
        self.open(GT, Lines::Ignored);
        while !self.eof() && !self.current_text().starts_with('>') {
            let arg = self.start();
            let kind = if self.at(IDENT) && self.nth(1) == EQ {
                self.name_ref();
                self.bump();
                self.ty();
                ASSOC_BINDING
            } else if self.current().is_literal() || matches!(self.current(), MINUS | L_BRACE) {
                self.const_arg();
                GENERIC_ARG
            } else {
                self.ty();
                GENERIC_ARG
            };
            self.done(arg, kind);
            if !self.eat(COMMA) {
                break;
            }
        }
        self.close();
        self.done(m, GENERIC_ARG_LIST);
    }

    pub(crate) fn const_arg(&mut self) {
        let m = self.start();
        if self.at(L_BRACE) {
            self.block();
        } else {
            self.eat(MINUS);
            if self.literal().is_none() {
                self.expected(Code::E0112, "a constant");
            }
        }
        self.done(m, CONST_ARG);
    }

    // Patterns.

    pub(crate) fn pattern(&mut self) {
        self.nested(|p| {
            if let Some(first) = p.pattern_atom()
                && p.at(PIPE)
            {
                p.or_pattern(first);
            }
        });
    }

    pub(crate) fn or_pattern(&mut self, first: Done) {
        let m = self.precede(first);
        while self.eat(PIPE) {
            self.pattern_atom();
        }
        self.done(m, OR_PAT);
    }

    fn starts_bound(&self, n: usize) -> bool {
        matches!(self.nth(n), MINUS | IDENT) || self.nth(n).is_literal()
    }

    fn range_bound(&mut self) {
        if self.at(MINUS) || self.current().is_literal() {
            self.eat(MINUS);
            self.literal();
        } else {
            self.path_type();
        }
    }

    /// Continues a pattern that may be the start of a range.
    fn range_tail(&mut self, start: Done) -> Done {
        if !matches!(self.current(), DOT2 | DOT2_EQ) || self.newline() {
            return start;
        }
        let m = self.precede(start);
        let inclusive = self.at(DOT2_EQ);
        self.bump();
        if inclusive || self.starts_bound(0) {
            self.range_bound();
        }
        self.done(m, RANGE_PAT)
    }

    pub(crate) fn pattern_atom(&mut self) -> Option<Done> {
        Some(match self.current() {
            UNDERSCORE => {
                let m = self.start();
                self.bump();
                self.done(m, WILDCARD_PAT)
            }
            k if k.is_literal() || k == MINUS => {
                let m = self.start();
                self.eat(MINUS);
                if self.literal().is_none() {
                    self.expected(Code::E0111, "a number");
                }
                let done = self.done(m, LITERAL_PAT);
                self.range_tail(done)
            }
            DOT2 | DOT2_EQ => {
                let m = self.start();
                self.bump();
                self.range_bound();
                self.done(m, RANGE_PAT)
            }
            KW_VAR => {
                let m = self.start();
                self.bump();
                self.name();
                if self.eat(AT) {
                    self.pattern_atom();
                    self.done(m, BIND_AT_PAT)
                } else {
                    self.done(m, IDENT_PAT)
                }
            }
            IDENT if self.nth(1) == AT => {
                let m = self.start();
                self.name();
                self.bump();
                self.pattern_atom();
                self.done(m, BIND_AT_PAT)
            }
            IDENT if !matches!(self.nth(1), DOT | L_PAREN | L_BRACE | DOT2 | DOT2_EQ | LT) => {
                let m = self.start();
                self.name();
                self.done(m, IDENT_PAT)
            }
            IDENT | KW_SELF | KW_SELF_TYPE | KW_SUPER => {
                let m = self.start();
                self.path_type();
                match self.current() {
                    L_PAREN => {
                        self.pattern_list(R_PAREN);
                        self.done(m, TUPLE_STRUCT_PAT)
                    }
                    L_BRACE => {
                        self.field_patterns();
                        self.done(m, STRUCT_PAT)
                    }
                    _ => {
                        let done = self.done(m, PATH_PAT);
                        self.range_tail(done)
                    }
                }
            }
            DOT => {
                let m = self.start();
                self.bump();
                self.name_ref();
                if self.at(L_PAREN) && !self.newline() {
                    self.pattern_list(R_PAREN);
                } else if self.at(L_BRACE) {
                    self.field_patterns();
                }
                self.done(m, INFERRED_VARIANT_PAT)
            }
            L_PAREN => {
                let m = self.start();
                self.pattern_list(R_PAREN);
                self.done(m, TUPLE_PAT)
            }
            L_BRACKET => {
                let m = self.start();
                self.pattern_list(R_BRACKET);
                self.done(m, SLICE_PAT)
            }
            kind => {
                let stays = kind.is_closer()
                    || matches!(kind, EOF | COMMA | EQ | FAT_ARROW | KW_IF | KW_IN)
                    || self.newline();
                if stays {
                    self.expected(Code::E0111, "a pattern");
                } else {
                    self.error_bump(Code::E0111, "a pattern");
                }
                return None;
            }
        })
    }

    /// `..`, `..name` or `..var name`.
    fn rest_pattern(&mut self) {
        let m = self.start();
        self.bump();
        if self.eat(KW_VAR) || self.at(IDENT) {
            self.name();
        }
        self.done(m, REST_PAT);
    }

    fn pattern_list(&mut self, closer: SyntaxKind) {
        self.separated(closer, |p| {
            if p.at(DOT2) && (p.nth(1) == IDENT || !p.starts_bound(1)) {
                p.rest_pattern();
            } else {
                p.pattern();
            }
            true
        });
    }

    fn field_patterns(&mut self) {
        self.separated(R_BRACE, |p| {
            if p.at(DOT2) {
                let rest = p.start();
                p.bump();
                p.done(rest, REST_PAT);
                return true;
            }
            if !matches!(p.current(), IDENT | KW_VAR | AT) {
                return false;
            }
            let field = p.start();
            p.attrs();
            p.eat(KW_VAR);
            p.name_ref();
            if p.eat(COLON) {
                p.pattern();
            }
            p.done(field, FIELD_PAT);
            true
        });
    }
}
