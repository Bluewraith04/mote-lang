//! Values of literal tokens and the checks on their contents.

use std::ops::Range;

use mote_base::Code;

use crate::kind::SyntaxKind::{self, *};

/// A fault inside a literal, with its bytes relative to the token.
#[derive(Debug, PartialEq, Eq)]
pub struct LiteralError {
    pub code: Code,
    pub at: Range<usize>,
}

fn fault(code: Code, lo: usize, hi: usize) -> LiteralError {
    LiteralError { code, at: lo..hi }
}

/// Every fault in a literal token.
pub fn validate(kind: SyntaxKind, text: &str) -> Vec<LiteralError> {
    let mut errors = Vec::new();
    match kind {
        INT => {
            let digits = split_suffix(kind, text).0;
            let decimal = !digits.starts_with("0x") && !digits.starts_with("0o");
            if decimal && !digits.starts_with("0b") && digits.len() > 1 && digits.starts_with('0') {
                errors.push(fault(Code::W0021, 0, text.len()));
            }
            let prefixed = digits.len() > 1 && matches!(&digits[1..2], "x" | "o" | "b");
            let body = if prefixed { &digits[2..] } else { digits };
            // A trailing underscore is allowed only before a suffix.
            let dangling = body.ends_with('_') && digits.len() == text.len();
            if prefixed && (body.is_empty() || body.starts_with('_')) || dangling {
                errors.push(fault(Code::E0100, 0, text.len()));
            }
        }
        CHAR => {
            if let Some(body) = text.strip_prefix('\'').and_then(|t| t.strip_suffix('\'')) {
                let mut count = 0;
                unescape(body, 1, false, &mut errors, |_| count += 1);
                if count != 1 && errors.is_empty() {
                    errors.push(fault(Code::E0040, 0, text.len()));
                }
            }
        }
        STRING | BYTE_STRING => {
            string_value(kind, text, &mut errors);
        }
        _ => {}
    }
    errors
}

/// Digits and suffix of a numeric token.
pub fn split_suffix(kind: SyntaxKind, text: &str) -> (&str, &str) {
    let bytes = text.as_bytes();
    let hex = text.starts_with("0x");
    let prefix = if hex || text.starts_with("0o") || text.starts_with("0b") {
        2
    } else {
        0
    };
    let mut at = prefix;
    let digit = |b: u8| b == b'_' || b.is_ascii_digit() || (hex && b.is_ascii_hexdigit());
    let run = |at: &mut usize| {
        while bytes.get(*at).is_some_and(|&b| digit(b)) {
            *at += 1;
        }
    };
    run(&mut at);
    if kind == FLOAT {
        if bytes.get(at) == Some(&b'.') {
            at += 1;
            run(&mut at);
        }
        let marks: &[u8] = if hex { b"p" } else { b"eE" };
        if bytes.get(at).is_some_and(|b| marks.contains(b)) {
            at += 1 + usize::from(matches!(bytes.get(at + 1), Some(b'+' | b'-')));
            while bytes
                .get(at)
                .is_some_and(|b| b.is_ascii_digit() || *b == b'_')
            {
                at += 1;
            }
        }
    }
    text.split_at(at)
}

/// Value of an integer token, or `None` if it does not fit 128 bits.
pub fn int_value(text: &str) -> Option<u128> {
    let digits = split_suffix(INT, text).0.replace('_', "");
    let (radix, body) = match digits.get(..2) {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, &digits[..]),
    };
    u128::from_str_radix(body, radix).ok()
}

/// Digits of a float token without separators.
pub fn float_text(text: &str) -> String {
    split_suffix(FLOAT, text).0.replace('_', "")
}

pub fn char_value(text: &str) -> Option<char> {
    let body = text.strip_prefix('\'')?.strip_suffix('\'')?;
    let mut value = None;
    unescape(body, 1, false, &mut Vec::new(), |c| value = Some(c));
    value
}

/// Decodes escapes of `body`, which starts `base` bytes into its token.
fn unescape(
    body: &str,
    base: usize,
    bytes_only: bool,
    errors: &mut Vec<LiteralError>,
    mut emit: impl FnMut(char),
) {
    let mut chars = body.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        let start = base + at;
        if c != '\\' {
            if c.is_control() && !matches!(c, '\t' | '\n' | '\r') {
                errors.push(fault(Code::E0004, start, start + c.len_utf8()));
            } else if bytes_only && !c.is_ascii() {
                errors.push(fault(Code::E0043, start, start + c.len_utf8()));
            }
            emit(c);
            continue;
        }
        let mut end = start + 1;
        let mut take = |chars: &mut std::iter::Peekable<std::str::CharIndices>| {
            let next = chars.next();
            if let Some((at, c)) = next {
                end = base + at + c.len_utf8();
            }
            next.map(|n| n.1)
        };
        let value = match take(&mut chars) {
            Some('n') => Some('\n'),
            Some('r') => Some('\r'),
            Some('t') => Some('\t'),
            Some('0') => Some('\0'),
            Some(c @ ('\\' | '\'' | '"')) => Some(c),
            Some('x') => {
                let high = take(&mut chars).and_then(|c| c.to_digit(16));
                let low = take(&mut chars).and_then(|c| c.to_digit(16));
                match (high, low) {
                    (Some(high), Some(low)) if bytes_only || high < 8 => {
                        char::from_u32(high * 16 + low)
                    }
                    _ => None,
                }
            }
            Some('u') if !bytes_only && take(&mut chars) == Some('{') => {
                let mut hex = String::new();
                while let Some(c) = take(&mut chars) {
                    if c == '}' {
                        break;
                    }
                    hex.push(c);
                }
                match hex.len() {
                    1..=6 => u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32),
                    _ => None,
                }
            }
            // A backslash at the end of a line joins the next one.
            Some('\n' | '\r') => {
                while chars.peek().is_some_and(|n| n.1.is_whitespace()) {
                    chars.next();
                }
                continue;
            }
            _ => None,
        };
        match value {
            Some(value) => emit(value),
            None => errors.push(fault(Code::E0041, start, end)),
        }
    }
}

/// Removes the closing line's indentation from each line of a triple string.
fn dedent(body: &str, base: usize, errors: &mut Vec<LiteralError>) -> String {
    let lines: Vec<&str> = body.split('\n').collect();
    let trim = |line: &str| line.strip_suffix('\r').unwrap_or(line).to_string();
    let prefix = lines.last().copied().unwrap_or("");
    let opening = trim(lines[0]);
    if lines.len() < 2 || !opening.is_empty() || !prefix.trim_matches([' ', '\t']).is_empty() {
        errors.push(fault(Code::E0042, base, base + body.len().min(1)));
        return body.to_string();
    }
    let mut at = base + lines[0].len() + 1;
    let mut out = Vec::new();
    for line in &lines[1..lines.len() - 1] {
        let text = trim(line);
        match text.strip_prefix(prefix) {
            Some(rest) => out.push(rest.to_string()),
            None if text.is_empty() => out.push(text),
            None => errors.push(fault(Code::E0042, at, at + text.len())),
        }
        at += line.len() + 1;
    }
    out.join("\n")
}

/// Value of a plain or byte string token, reporting its faults.
pub fn string_value(kind: SyntaxKind, text: &str, errors: &mut Vec<LiteralError>) -> String {
    let start = if kind == BYTE_STRING { 1 } else { 0 };
    let inner = text.get(start..).unwrap_or("");
    let (quote, triple) = match inner.starts_with("\"\"\"") {
        true => ("\"\"\"", true),
        false => ("\"", false),
    };
    // An unterminated token was reported by the lexer.
    let Some(body) = inner
        .strip_prefix(quote)
        .and_then(|rest| rest.strip_suffix(quote))
    else {
        return String::new();
    };
    let base = start + quote.len();
    let dedented;
    let body = if triple {
        dedented = dedent(body, base, errors);
        &dedented
    } else {
        body
    };
    let mut value = String::new();
    unescape(body, base, kind == BYTE_STRING, errors, |c| value.push(c));
    value
}

/// Value of a raw string token.
pub fn raw_string_value(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('r')?;
    let hashes = inner.len() - inner.trim_start_matches('#').len();
    inner.get(hashes + 1..inner.len().checked_sub(hashes + 1)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(text: &str) -> (String, Vec<Code>) {
        let mut errors = Vec::new();
        let value = string_value(STRING, text, &mut errors);
        (value, errors.into_iter().map(|e| e.code).collect())
    }

    #[test]
    fn escapes() {
        assert_eq!(
            value(r#""a\n\x41\u{1F600}""#),
            ("a\nA\u{1F600}".into(), vec![])
        );
        assert_eq!(value("\"a\\\n   b\""), ("ab".into(), vec![]));
        for bad in [r#""\q""#, r#""\x80""#, r#""\u{D800}""#] {
            assert_eq!(value(bad).1, [Code::E0041], "{bad}");
        }
    }

    #[test]
    fn dedent_rules() {
        let text = "\"\"\"\n    a\n      b\n\n    \"\"\"";
        assert_eq!(value(text), ("a\n  b\n".into(), vec![]));
        assert_eq!(value("\"\"\"\n  a\n    \"\"\"").1, [Code::E0042]);
        assert_eq!(value("\"\"\"a\n\"\"\"").1, [Code::E0042]);
    }

    #[test]
    fn numbers_and_characters() {
        assert_eq!(int_value("0xFFu32"), Some(255));
        assert_eq!(int_value("1_000i64"), Some(1000));
        assert_eq!(split_suffix(FLOAT, "1.5e-3f32"), ("1.5e-3", "f32"));
        assert_eq!(validate(INT, "007")[0].code, Code::W0021);
        assert_eq!(validate(CHAR, "'ab'")[0].code, Code::E0040);
        assert_eq!(validate(CHAR, "''")[0].code, Code::E0040);
        assert_eq!(char_value(r"'\''"), Some('\''));
        assert_eq!(raw_string_value("r#\"a\"#"), Some("a"));
    }
}
