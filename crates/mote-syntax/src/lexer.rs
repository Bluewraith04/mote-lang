//! Text to raw tokens. Every byte belongs to exactly one token.

use mote_base::Code;
use unicode_ident::{is_xid_continue, is_xid_start};

use crate::kind::SyntaxKind::{self, *};

/// Deepest nesting of f-strings.
const MAX_FSTRINGS: usize = 16;

/// The token is an identifier written between backticks.
pub const RAW_IDENT: u8 = 1;

#[derive(Debug, PartialEq, Eq)]
pub struct LexError {
    pub code: Code,
    pub lo: u32,
    pub hi: u32,
}

/// Parallel arrays of the tokens and the errors found while cutting them.
#[derive(Default)]
pub struct LexOutput {
    pub kinds: Vec<SyntaxKind>,
    pub lens: Vec<u32>,
    pub flags: Vec<u8>,
    pub errors: Vec<LexError>,
}

#[derive(Clone, Copy)]
enum Mode {
    /// Inside the literal part of an f-string.
    Text { triple: bool },
    /// Inside braces; `depth` counts open parentheses, brackets and braces.
    Expr { depth: u32, nested: bool },
    /// Inside a format spec.
    Spec,
}

struct Lexer<'a> {
    text: &'a str,
    pos: usize,
    modes: Vec<Mode>,
    out: LexOutput,
}

pub fn lex(text: &str) -> LexOutput {
    let mut lexer = Lexer {
        text,
        pos: 0,
        modes: Vec::new(),
        out: LexOutput {
            kinds: Vec::with_capacity(text.len() / 2),
            lens: Vec::with_capacity(text.len() / 2),
            flags: Vec::with_capacity(text.len() / 2),
            errors: Vec::new(),
        },
    };
    while lexer.pos < text.len() {
        match lexer.modes.last() {
            Some(&Mode::Text { triple }) => lexer.fstring_text(triple),
            Some(Mode::Spec) => lexer.spec(),
            _ => lexer.token(),
        }
    }
    if !lexer.modes.is_empty() {
        lexer.error(Code::E0045, text.len(), text.len());
    }
    lexer.out
}

impl<'a> Lexer<'a> {
    fn rest(&self) -> &'a str {
        &self.text[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn byte(&self, ahead: usize) -> u8 {
        *self.text.as_bytes().get(self.pos + ahead).unwrap_or(&0)
    }

    fn eat_while(&mut self, keep: impl Fn(char) -> bool) {
        let rest = self.rest();
        self.pos += rest.find(|c| !keep(c)).unwrap_or(rest.len());
    }

    fn error(&mut self, code: Code, lo: usize, hi: usize) {
        self.out.errors.push(LexError {
            code,
            lo: lo as u32,
            hi: hi as u32,
        });
    }

    fn push(&mut self, kind: SyntaxKind, start: usize, flags: u8) {
        self.out.kinds.push(kind);
        self.out.lens.push((self.pos - start) as u32);
        self.out.flags.push(flags);
    }

    /// Whether an enclosing f-string must end on its line.
    fn in_line_fstring(&self) -> bool {
        self.modes
            .iter()
            .any(|m| matches!(m, Mode::Text { triple: false }))
    }

    /// Leaves every f-string after one that reached the end of its line.
    fn abandon_fstrings(&mut self) {
        self.error(Code::E0045, self.pos, self.pos);
        self.modes.clear();
    }

    fn fstring_text(&mut self, triple: bool) {
        let start = self.pos;
        loop {
            let rest = self.rest();
            if rest.starts_with("{{") || rest.starts_with("}}") {
                self.pos += 2;
            } else if rest.starts_with('{') {
                self.flush_text(start);
                let open = self.pos;
                self.pos += 1;
                self.push(L_BRACE, open, 0);
                self.modes.push(Mode::Expr {
                    depth: 0,
                    nested: false,
                });
                return;
            } else if rest.starts_with(if triple { "\"\"\"" } else { "\"" }) {
                self.flush_text(start);
                let quote = self.pos;
                self.pos += if triple { 3 } else { 1 };
                self.push(FSTRING_END, quote, 0);
                self.modes.pop();
                return;
            } else if rest.is_empty() || (!triple && rest.starts_with(['\n', '\r'])) {
                self.flush_text(start);
                return self.abandon_fstrings();
            } else {
                if rest.starts_with('\\') && rest.len() > 1 && rest.as_bytes()[1] != b'\n' {
                    self.pos += 1;
                }
                self.pos += self.peek().map_or(0, char::len_utf8);
            }
        }
    }

    fn flush_text(&mut self, start: usize) {
        if self.pos > start {
            self.push(FSTRING_TEXT, start, 0);
        }
    }

    fn spec(&mut self) {
        let start = self.pos;
        let rest = self.rest();
        let end = rest.find(['{', '}', '"', '\n', '\r']).unwrap_or(rest.len());
        if rest[end..].starts_with("{{") || rest[end..].starts_with("}}{") {
            self.error(Code::E0046, start + end, start + end + 2);
        }
        self.pos += end;
        if self.pos > start {
            self.push(FORMAT_SPEC, start, 0);
        }
        let brace = self.pos;
        match self.peek() {
            Some('{') => {
                self.pos += 1;
                self.push(L_BRACE, brace, 0);
                self.modes.push(Mode::Expr {
                    depth: 0,
                    nested: true,
                });
            }
            Some('}') => {
                self.pos += 1;
                self.push(R_BRACE, brace, 0);
                self.modes.pop();
            }
            _ => self.abandon_fstrings(),
        }
    }

    /// Cuts the commonest tokens from their bytes alone.
    fn common(&mut self) -> bool {
        let bytes = self.text.as_bytes();
        let start = self.pos;
        let first = bytes[start];
        let run = |keep: fn(u8) -> bool| {
            let rest = &bytes[start + 1..];
            start + 1 + rest.iter().position(|&b| !keep(b)).unwrap_or(rest.len())
        };
        match first {
            b' ' | b'\t' => {
                self.pos = run(|b| b == b' ' || b == b'\t');
                self.push(WHITESPACE, start, 0);
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                let end = run(|b| b.is_ascii_alphanumeric() || b == b'_');
                // A longer name, or the prefix of a literal.
                let next = bytes.get(end).copied().unwrap_or(0);
                if !next.is_ascii() || matches!(next, b'"' | b'#') {
                    return false;
                }
                self.pos = end;
                let kind = match &self.text[start..end] {
                    "_" => UNDERSCORE,
                    text => SyntaxKind::keyword(text).unwrap_or(IDENT),
                };
                self.push(kind, start, 0);
            }
            b'\n' if self.modes.is_empty() => self.single(NEWLINE, 1),
            b'(' | b')' | b'[' | b']' | b'{' | b'}' | b',' | b':' | b'.' | b'='
                if self.modes.is_empty() =>
            {
                let Some((kind, len)) = punctuation(&bytes[start..]) else {
                    return false;
                };
                self.single(kind, len);
            }
            _ => return false,
        }
        true
    }

    fn token(&mut self) {
        if self.common() {
            return;
        }
        let start = self.pos;
        let first = self.peek().expect("not at the end");
        match first {
            ' ' | '\t' => {
                self.eat_while(|c| c == ' ' || c == '\t');
                self.push(WHITESPACE, start, 0);
            }
            '\n' | '\r' if self.in_line_fstring() => self.abandon_fstrings(),
            '\n' => self.single(NEWLINE, 1),
            '\r' if self.byte(1) == b'\n' => self.single(NEWLINE, 2),
            '\r' => {
                self.error(Code::E0003, start, start + 1);
                self.single(STRAY_CR, 1);
            }
            '\u{feff}' => {
                if start != 0 {
                    self.error(Code::E0002, start, start + 3);
                }
                self.single(BOM, 3);
            }
            '#' if self.byte(1) == b'!' && self.only_bom_before() => {
                self.eat_while(|c| c != '\n' && c != '\r');
                self.push(SHEBANG, start, 0);
            }
            '\\' if self.byte(1) == b'\n' => self.single(BACKSLASH_CONT, 2),
            '\\' if self.byte(1) == b'\r' && self.byte(2) == b'\n' => {
                self.single(BACKSLASH_CONT, 3)
            }
            '/' if self.byte(1) == b'/' => self.line_comment(),
            '/' if self.byte(1) == b'*' => self.block_comment(),
            '0'..='9' => self.number(),
            '"' => self.string(STRING),
            '\'' => self.character(),
            '`' => self.raw_ident(),
            'r' if self.byte(1) == b'"' || self.raw_hashes() => self.raw_string(),
            'b' if self.byte(1) == b'"' => {
                self.pos += 1;
                self.string(BYTE_STRING);
                self.fix_start(start);
            }
            'f' if self.byte(1) == b'"' => self.fstring_start(),
            c if c == '_' || is_xid_start(c) => self.ident(),
            c if c.is_control() => {
                self.error(Code::E0004, start, start + c.len_utf8());
                self.single(WHITESPACE, c.len_utf8());
            }
            _ => self.punct(),
        }
    }

    fn single(&mut self, kind: SyntaxKind, len: usize) {
        let start = self.pos;
        self.pos += len;
        self.push(kind, start, 0);
    }

    /// Moves the start of the last token back over its prefix.
    fn fix_start(&mut self, start: usize) {
        if let Some(len) = self.out.lens.last_mut() {
            *len = (self.pos - start) as u32;
        }
    }

    fn only_bom_before(&self) -> bool {
        matches!(&self.text[..self.pos], "" | "\u{feff}")
    }

    fn line_comment(&mut self) {
        let start = self.pos;
        let rest = self.rest();
        let kind = if rest.starts_with("///") && !rest.starts_with("////") {
            DOC_COMMENT
        } else if rest.starts_with("//!") {
            INNER_DOC_COMMENT
        } else {
            LINE_COMMENT
        };
        self.eat_while(|c| c != '\n' && c != '\r');
        self.push(kind, start, 0);
    }

    fn block_comment(&mut self) {
        let start = self.pos;
        self.pos += 2;
        let mut depth = 1;
        while depth > 0 && self.pos < self.text.len() {
            if self.rest().starts_with("/*") {
                depth += 1;
                self.pos += 2;
            } else if self.rest().starts_with("*/") {
                depth -= 1;
                self.pos += 2;
            } else {
                self.pos += self.peek().map_or(0, char::len_utf8);
            }
        }
        if depth > 0 {
            self.error(Code::E0010, start, start + 2);
        }
        self.push(BLOCK_COMMENT, start, 0);
    }

    fn number(&mut self) {
        let start = self.pos;
        let mut kind = INT;
        let mut hex = false;
        let prefix = (self.byte(0) == b'0')
            .then(|| self.byte(1))
            .filter(|b| matches!(b, b'x' | b'o' | b'b'));
        match prefix {
            Some(b'x') => {
                hex = true;
                self.pos += 2;
                self.eat_while(|c| c.is_ascii_hexdigit() || c == '_');
                if self.hex_exponent() {
                    kind = FLOAT;
                }
            }
            Some(base) => {
                self.pos += 2;
                let radix = if base == b'o' { 8 } else { 2 };
                self.eat_while(|c| c.is_digit(radix) || c == '_');
            }
            None => {
                self.eat_while(|c| c.is_ascii_digit() || c == '_');
                if self.byte(0) == b'.' && self.byte(1).is_ascii_digit() {
                    kind = FLOAT;
                    self.pos += 1;
                    self.eat_while(|c| c.is_ascii_digit() || c == '_');
                }
                if matches!(self.byte(0), b'e' | b'E') {
                    let sign = usize::from(matches!(self.byte(1), b'+' | b'-'));
                    if self.byte(1 + sign).is_ascii_digit() {
                        kind = FLOAT;
                        self.pos += 1 + sign;
                        self.eat_while(|c| c.is_ascii_digit() || c == '_');
                    }
                }
            }
        }
        let suffix = self.pos;
        if self.peek().is_some_and(|c| c == '_' || is_xid_start(c)) {
            self.eat_while(is_xid_continue);
        }
        let float_suffix = matches!(&self.text[suffix..self.pos], "f32" | "f64");
        if kind == INT && !hex && float_suffix {
            self.error(Code::E0031, start, self.pos);
        }
        self.push(kind, start, 0);
    }

    /// Consumes `(.hexdigits)?p[+-]digits` if it is there.
    fn hex_exponent(&mut self) -> bool {
        let rest = self.rest().as_bytes();
        let mut at = 0;
        if rest.first() == Some(&b'.') {
            at = 1;
            while rest
                .get(at)
                .is_some_and(|b| b.is_ascii_hexdigit() || *b == b'_')
            {
                at += 1;
            }
        }
        if rest.get(at) != Some(&b'p') {
            return false;
        }
        at += 1 + usize::from(matches!(rest.get(at + 1), Some(b'+' | b'-')));
        if !rest.get(at).is_some_and(u8::is_ascii_digit) {
            return false;
        }
        self.pos += at;
        self.eat_while(|c| c.is_ascii_digit());
        true
    }

    /// A plain or byte string, on one line or in triple quotes.
    fn string(&mut self, kind: SyntaxKind) {
        let start = self.pos;
        let triple = self.rest().starts_with("\"\"\"");
        let quote = if triple { "\"\"\"" } else { "\"" };
        self.pos += quote.len();
        loop {
            let rest = self.rest();
            if rest.starts_with(quote) {
                self.pos += quote.len();
                break;
            }
            if rest.is_empty() || (!triple && rest.starts_with(['\n', '\r'])) {
                self.error(Code::E0045, start, self.pos);
                break;
            }
            // An escape takes the next character, so a quote does not close.
            if rest.starts_with('\\') && rest.len() > 1 {
                self.pos += 1;
            }
            self.pos += self.peek().map_or(0, char::len_utf8);
        }
        self.push(kind, start, 0);
    }

    fn character(&mut self) {
        let start = self.pos;
        self.pos += 1;
        loop {
            match self.peek() {
                Some('\'') => {
                    self.pos += 1;
                    break;
                }
                None | Some('\n' | '\r') => {
                    self.error(Code::E0040, start, self.pos);
                    break;
                }
                Some('\\') if self.rest().len() > 1 => {
                    self.pos += 1;
                    self.pos += self.peek().map_or(0, char::len_utf8);
                }
                Some(c) => self.pos += c.len_utf8(),
            }
        }
        self.push(CHAR, start, 0);
    }

    fn raw_hashes(&self) -> bool {
        self.byte(1) == b'#' && self.rest()[1..].trim_start_matches('#').starts_with('"')
    }

    fn raw_string(&mut self) {
        let start = self.pos;
        self.pos += 1;
        let hashes = self.rest().len() - self.rest().trim_start_matches('#').len();
        self.pos += hashes + 1;
        let closer = format!("\"{}", "#".repeat(hashes));
        match self.rest().find(&closer) {
            Some(at) => self.pos += at + closer.len(),
            None => {
                self.error(Code::E0045, start, self.pos);
                self.pos = self.text.len();
            }
        }
        self.push(RAW_STRING, start, 0);
    }

    fn fstring_start(&mut self) {
        let start = self.pos;
        let depth = self
            .modes
            .iter()
            .filter(|m| matches!(m, Mode::Text { .. }))
            .count();
        self.pos += 1;
        if depth >= MAX_FSTRINGS {
            self.error(Code::E0044, start, start + 2);
            self.string(STRING);
            return self.fix_start(start);
        }
        let triple = self.rest().starts_with("\"\"\"");
        self.pos += if triple { 3 } else { 1 };
        self.push(FSTRING_START, start, 0);
        self.modes.push(Mode::Text { triple });
    }

    fn check_nfc(&mut self, start: usize) {
        if !mote_base::text::is_nfc(&self.text[start..self.pos]) {
            self.error(Code::E0005, start, self.pos);
        }
    }

    fn ident(&mut self) {
        let start = self.pos;
        self.pos += self.peek().map_or(0, char::len_utf8);
        self.eat_while(is_xid_continue);
        let text = &self.text[start..self.pos];
        let kind = match text {
            "_" => UNDERSCORE,
            _ => SyntaxKind::keyword(text).unwrap_or(IDENT),
        };
        if !text.is_ascii() {
            self.check_nfc(start);
        }
        self.push(kind, start, 0);
    }

    fn raw_ident(&mut self) {
        let start = self.pos;
        self.pos += 1;
        self.eat_while(is_xid_continue);
        if self.peek() == Some('`') && self.pos > start + 1 {
            self.pos += 1;
            self.check_nfc(start);
        } else {
            self.error(Code::E0045, start, self.pos);
        }
        self.push(IDENT, start, RAW_IDENT);
    }

    fn punct(&mut self) {
        let start = self.pos;
        // Inside an f-string hole, braces and the spec colon are tracked.
        if let Some(&Mode::Expr { depth, nested }) = self.modes.last() {
            let c = self.byte(0);
            if depth == 0 && c == b'}' {
                self.modes.pop();
                return self.single(R_BRACE, 1);
            }
            if depth == 0 && c == b':' {
                if nested {
                    let rest = self.rest();
                    let end = rest.find(['}', '"', '\n', '\r']).unwrap_or(rest.len());
                    self.error(Code::E0046, start, start + end);
                    return self.single(FORMAT_SPEC, end);
                }
                *self.modes.last_mut().expect("in a hole") = Mode::Spec;
                return self.single(COLON, 1);
            }
            let depth = match c {
                b'(' | b'[' | b'{' => depth + 1,
                b')' | b']' | b'}' => depth.saturating_sub(1),
                _ => depth,
            };
            *self.modes.last_mut().expect("in a hole") = Mode::Expr { depth, nested };
        }
        match punctuation(self.rest().as_bytes()) {
            Some((kind, len)) => self.single(kind, len),
            None => self.single(UNKNOWN, self.peek().map_or(1, char::len_utf8)),
        }
    }
}

/// The longest operator or delimiter that starts `rest`.
fn punctuation(rest: &[u8]) -> Option<(SyntaxKind, usize)> {
    let at = |i: usize| rest.get(i).copied().unwrap_or(0);
    Some(match (at(0), at(1), at(2)) {
        (b'>', b'>', b'=') => (SHR_EQ, 3),
        (b'<', b'<', b'=') => (SHL_EQ, 3),
        (b'?', b'?', b'=') => (QUESTION2_EQ, 3),
        (b'.', b'.', b'=') => (DOT2_EQ, 3),
        (b'>', b'>', _) => (SHR, 2),
        (b'<', b'<', _) => (SHL, 2),
        (b'?', b'?', _) => (QUESTION2, 2),
        (b'?', b'.', _) => (QUESTION_DOT, 2),
        (b'.', b'.', _) => (DOT2, 2),
        (b'-', b'>', _) => (ARROW, 2),
        (b'=', b'>', _) => (FAT_ARROW, 2),
        (b'&', b'&', _) => (AMP2, 2),
        (b'|', b'|', _) => (PIPE2, 2),
        (b'=', b'=', _) => (EQ2, 2),
        (b'!', b'=', _) => (NEQ, 2),
        (b'<', b'=', _) => (LE, 2),
        (b'>', b'=', _) => (GE, 2),
        (b'+', b'=', _) => (PLUS_EQ, 2),
        (b'-', b'=', _) => (MINUS_EQ, 2),
        (b'*', b'=', _) => (STAR_EQ, 2),
        (b'/', b'=', _) => (SLASH_EQ, 2),
        (b'%', b'=', _) => (PERCENT_EQ, 2),
        (b'&', b'=', _) => (AMP_EQ, 2),
        (b'|', b'=', _) => (PIPE_EQ, 2),
        (b'^', b'=', _) => (CARET_EQ, 2),
        (b'@', b'@', _) => (AT2, 2),
        (b'+', ..) => (PLUS, 1),
        (b'-', ..) => (MINUS, 1),
        (b'*', ..) => (STAR, 1),
        (b'/', ..) => (SLASH, 1),
        (b'%', ..) => (PERCENT, 1),
        (b'&', ..) => (AMP, 1),
        (b'|', ..) => (PIPE, 1),
        (b'^', ..) => (CARET, 1),
        (b'~', ..) => (TILDE, 1),
        (b'!', ..) => (BANG, 1),
        (b'<', ..) => (LT, 1),
        (b'>', ..) => (GT, 1),
        (b'=', ..) => (EQ, 1),
        (b'?', ..) => (QUESTION, 1),
        (b'.', ..) => (DOT, 1),
        (b',', ..) => (COMMA, 1),
        (b';', ..) => (SEMI, 1),
        (b':', ..) => (COLON, 1),
        (b'@', ..) => (AT, 1),
        (b'#', ..) => (HASH, 1),
        (b'(', ..) => (L_PAREN, 1),
        (b')', ..) => (R_PAREN, 1),
        (b'[', ..) => (L_BRACKET, 1),
        (b']', ..) => (R_BRACKET, 1),
        (b'{', ..) => (L_BRACE, 1),
        (b'}', ..) => (R_BRACE, 1),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(text: &str) -> Vec<SyntaxKind> {
        let out = lex(text);
        assert_eq!(out.lens.iter().sum::<u32>() as usize, text.len(), "{text}");
        out.kinds.into_iter().filter(|&k| k != WHITESPACE).collect()
    }

    #[test]
    fn numbers() {
        assert_eq!(kinds("1..2"), [INT, DOT2, INT]);
        assert_eq!(kinds("1.0 1e10 0x1.8p3 0xAp-2"), [FLOAT; 4]);
        assert_eq!(kinds("1. .5"), [INT, DOT, DOT, INT]);
        assert_eq!(kinds("0xFF.max 0b102"), [INT, DOT, IDENT, INT, INT]);
        assert_eq!(kinds("255u8 1_u8 10ms"), [INT; 3]);
    }

    #[test]
    fn format_specs() {
        assert_eq!(
            kinds(r#"f"{x:{w}.{p}}""#),
            [
                FSTRING_START,
                L_BRACE,
                IDENT,
                COLON,
                L_BRACE,
                IDENT,
                R_BRACE,
                FORMAT_SPEC,
                L_BRACE,
                IDENT,
                R_BRACE,
                R_BRACE,
                FSTRING_END
            ]
        );
        assert_eq!(
            kinds(r#"f"{a}{b}""#),
            [
                FSTRING_START,
                L_BRACE,
                IDENT,
                R_BRACE,
                L_BRACE,
                IDENT,
                R_BRACE,
                FSTRING_END
            ]
        );
    }

    #[test]
    fn errors() {
        let codes = |text: &str| lex(text).errors.iter().map(|e| e.code).collect::<Vec<_>>();
        assert_eq!(codes("/* /* */"), [Code::E0010]);
        assert_eq!(codes("\"a\nb"), [Code::E0045]);
        assert_eq!(codes("a\rb"), [Code::E0003]);
        assert_eq!(codes("a \u{feff}"), [Code::E0002]);
        assert_eq!(codes("1f32"), [Code::E0031]);
        assert_eq!(codes("e\u{301}"), [Code::E0005]);
        assert_eq!(codes(r#"f"{x:{w:2}}""#), [Code::E0046]);
        let deep = "f\"{".repeat(17) + &"}\"".repeat(17);
        assert_eq!(codes(&deep).first(), Some(&Code::E0044));
    }
}
