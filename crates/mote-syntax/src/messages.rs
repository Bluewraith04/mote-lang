//! The rule and help text of each syntax diagnostic.

use mote_base::{Code, Diag, Severity, Span};

fn text(code: Code) -> (&'static str, &'static str) {
    match code {
        Code::E0002 => (
            "a byte order mark is only the first bytes of a file",
            "delete it",
        ),
        Code::E0003 => (
            "lines end with LF or CRLF",
            "replace the carriage return with a line break",
        ),
        Code::E0004 => (
            "control characters are not source text",
            "delete it or write an escape",
        ),
        Code::E0005 => (
            "identifiers are in Unicode normalization form C",
            "retype the name",
        ),
        Code::E0010 => (
            "every `/*` has a matching `*/`",
            "close the comment with `*/`",
        ),
        Code::E0011 => (
            "`///` documents the declaration after it; `//!` starts a file or block",
            "use `//` for an ordinary comment",
        ),
        Code::E0021 => (
            "an imported keyword name needs a local name",
            "add `as name`",
        ),
        Code::E0031 => (
            "an integer literal has an integer type",
            "write a float, such as `1.0f32`",
        ),
        Code::E0040 => (
            "a character literal holds one character",
            "use a string for longer text",
        ),
        Code::E0041 => (
            "escapes are `\\n \\r \\t \\\\ \\' \\\" \\0 \\xNN \\u{..}`",
            "write `\\\\` for a backslash",
        ),
        Code::E0042 => (
            "lines of a triple-quoted string start with the closing line's indentation",
            "align the lines with the closing quotes",
        ),
        Code::E0043 => ("byte strings hold ASCII", "write other bytes as `\\xNN`"),
        Code::E0044 => (
            "f-strings nest at most 16 deep",
            "bind an inner string with `let`",
        ),
        Code::E0045 => ("a string ends with its quote", "add the closing quote"),
        Code::E0046 => (
            "a format spec holds one level of braces",
            "compute the value with `let`",
        ),
        Code::E0100 => (
            "each construct has a fixed form",
            "remove or replace the token",
        ),
        Code::E0101 => ("a file holds items", "move the code into a function"),
        Code::E0102 => (
            "every opening delimiter is closed",
            "add the closing delimiter",
        ),
        Code::E0103 => (
            "entries are separated by `,`, and statements by `;` or a new line",
            "add the separator",
        ),
        Code::E0104 => (
            "delimiters close in the order they open",
            "use the matching delimiter",
        ),
        Code::E0110 => ("a type is required here", "write a type"),
        Code::E0111 => ("a pattern is required here", "write a name or a pattern"),
        Code::E0112 => ("an expression is required here", "write an expression"),
        Code::E0120 => ("imports name what they bring in", "list the names in `{ }`"),
        Code::E0130 => (
            "a `{` after a condition, scrutinee or iterable opens the body",
            "wrap the struct literal in parentheses",
        ),
        Code::E0131 => (
            "a body is a block, not a map",
            "wrap the map in a second pair of braces",
        ),
        Code::E0200 => (
            "two expressions need an operator between them",
            "add an operator or a new line",
        ),
        Code::E0210 => ("comparisons do not chain", "join two comparisons with `&&`"),
        Code::E0220 => (
            "a closure parameter or-pattern is parenthesized",
            "write `|(a | b)|`",
        ),
        Code::E0230 => (
            "`var` and `own` mark a call argument or a method receiver",
            "remove the marker",
        ),
        Code::E0240 => ("a tuple type has at least one element", "write `Null`"),
        Code::E0250 => (
            "attributes go on items, fields, variants, parameters, statements and arms",
            "move or remove the attribute",
        ),
        Code::E0252 => (
            "trait members and trait implementations take the trait's visibility",
            "remove `pub`",
        ),
        Code::E0253 => (
            "each qualifier is written once",
            "remove the repeated qualifier",
        ),
        Code::E0254 => ("`self` is the first parameter", "move `self` to the front"),
        Code::E0255 => ("a function has a body", "add `{ }`"),
        Code::E0260 => ("a tuple index is a plain number", "remove the suffix"),
        Code::E0261 => (
            "an attribute precedes what it applies to",
            "remove the attribute",
        ),
        Code::E0262 => ("ranges do not chain", "use parentheses or one range"),
        Code::E0263 => (
            "variant names start with a capital letter",
            "capitalize the name",
        ),
        Code::E0270 => (
            "`let` conditions are joined only by `&&`",
            "nest the `if` or use `match`",
        ),
        Code::E0271 => (
            "positional arguments come before named ones",
            "name the argument",
        ),
        Code::E9013 => (
            "the parser consumes input as it runs",
            "report this as a compiler bug with the source file",
        ),
        Code::W0020 => (
            "look-alike letters hide differences",
            "write the name in one script",
        ),
        Code::W0021 => (
            "a leading zero does not mean octal",
            "remove the zero, or write `0o`",
        ),
        Code::W0030 => (
            "`a<b>(c)` is a generic call",
            "parenthesize the comparisons",
        ),
        Code::W0040 => (
            "a new line before `-` starts a statement",
            "end the line above with the `-` to subtract",
        ),
        _ => unreachable!("not a syntax diagnostic"),
    }
}

/// The diagnostic of `code` at `at`.
pub(crate) fn diag(code: Code, at: Span, label: Option<String>) -> Diag {
    let info = code.info();
    let (rule, help) = text(code);
    let build = match info.severity {
        Severity::Error => Diag::error,
        Severity::Warning => Diag::warning,
    };
    build(code, info.title)
        .primary(at, label.unwrap_or_else(|| "here".to_string()))
        .rule(rule)
        .help(help)
}
