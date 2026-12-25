//! The formatter of Mote source: a tree to a layout document to text, with a
//! check that nothing but the layout changed.

mod doc;
mod edits;
mod print;
mod range;
mod trivia;
mod verify;

use mote_base::{Code, Diag, DiagSink, Diagnostic, FileId, Limits, Severity, Span};
use mote_syntax::{Parse, parse_file};

pub use crate::doc::WIDTH;
pub use crate::edits::{Edit, apply, diff, edits};
pub use crate::range::{RangeError, format_range};
pub use crate::verify::Failure;

use crate::print::{Builder, Notes, Settings};

/// What a caller asks for.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// Format a text with parse errors, copying what holds them.
    pub force: bool,
    /// Remove imports that are written twice.
    pub fix_imports: bool,
    /// Check that only the layout changed.
    pub verify: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            force: false,
            fix_imports: false,
            verify: true,
        }
    }
}

/// A formatted text and what was found on the way.
#[derive(Debug)]
pub struct Formatted {
    pub text: String,
    /// The diagnostics of the parse, and W0311 and W0312, with spans in the
    /// text given.
    pub diagnostics: Vec<Diagnostic>,
    pub has_errors: bool,
}

/// Why a text is not formatted.
#[derive(Debug)]
pub enum Error {
    /// The text does not parse.
    Parse(Vec<Diagnostic>),
    /// The result failed the self check.
    Check(Failure),
}

fn parse(text: &str, file: FileId) -> Parse {
    parse_file(text, file, &Limits::default(), None).expect("nothing cancels the parse")
}

/// A text apart from what stays as it is around the formatting.
struct Source {
    /// The byte order mark and the shebang line, as they are written back.
    header: String,
    /// The bytes of the text before its body.
    skipped: usize,
    /// The body with `\n` line ends.
    body: String,
    crlf: bool,
}

impl Source {
    fn new(text: &str) -> Source {
        let windows = text.matches("\r\n").count();
        let crlf = windows > text.matches('\n').count() - windows;
        let mut rest = text;
        let mut header = String::new();
        if let Some(after) = rest.strip_prefix('\u{feff}') {
            header.push('\u{feff}');
            rest = after;
        }
        if rest.starts_with("#!") {
            let end = rest.find('\n').map_or(rest.len(), |at| at + 1);
            header.push_str(rest[..end].trim_end());
            header.push('\n');
            rest = &rest[end..];
            let blank = rest.starts_with('\n') || rest.starts_with("\r\n");
            if blank && !rest.trim().is_empty() {
                header.push('\n');
            }
        }
        Source {
            header,
            skipped: text.len() - rest.len(),
            body: rest.replace("\r\n", "\n"),
            crlf,
        }
    }

    fn finish(&self, body: &str) -> String {
        let text = format!("{}{body}", self.header);
        if self.crlf {
            text.replace('\n', "\r\n")
        } else {
            text
        }
    }

    /// The place in the text of a place in the body.
    fn outside(&self, at: u32) -> u32 {
        let lines = if self.crlf {
            self.body[..at as usize].matches('\n').count()
        } else {
            0
        };
        at + (self.skipped + lines) as u32
    }
}

/// The layout of a body without errors, or with errors to be copied.
fn lay_out(body: &str, parsed: &Parse, options: &Options) -> (String, Notes) {
    let root = parsed.syntax();
    let settings = Settings {
        errors: parsed
            .diags
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| (d.primary.span.lo(), d.primary.span.hi()))
            .collect(),
        fix_imports: options.fix_imports,
    };
    let mut builder = Builder::new(body, &root, settings);
    let doc = builder.node(&root);
    let mut text = builder.docs.print(doc, 0);
    text.truncate(text.trim_end_matches([' ', '\n']).len());
    if !text.is_empty() {
        text.push('\n');
    }
    if parsed.has_errors() {
        keep_end(body, &mut text);
    }
    (text, builder.notes)
}

/// Puts back the end of `body` if an unterminated token or comment reads it.
fn keep_end(body: &str, text: &mut String) {
    if verify::token_texts(body) != verify::token_texts(text)
        || verify::comments(body) != verify::comments(text)
    {
        text.truncate(text.trim_end_matches('\n').len());
        text.push_str(&body[body.trim_end().len()..]);
    }
}

/// Checks that `output` is a formatting of `body`.
fn check(body: &str, old: &Parse, output: &str, options: &Options) -> Result<(), Failure> {
    let new = parse(output, FileId::from_u32(0));
    if verify::comments(body) != verify::comments(output) {
        return Err(verify::failure(Code::E9031, "comments"));
    }
    if old.has_errors() {
        return if verify::token_texts(body) == verify::token_texts(output) {
            Ok(())
        } else {
            Err(verify::failure(Code::E9030, "tokens"))
        };
    }
    if new.has_errors() {
        return Err(verify::failure(Code::E9030, "parse"));
    }
    let fix = options.fix_imports;
    if verify::shape(&old.green, fix) != verify::shape(&new.green, fix) {
        return Err(verify::failure(Code::E9030, "tree"));
    }
    if lay_out(output, &new, options).0 != output {
        return Err(verify::failure(Code::E9030, "idempotence"));
    }
    Ok(())
}

/// The formatting of a file.
pub fn format(text: &str, file: FileId, options: &Options) -> Result<Formatted, Error> {
    let whole = parse(text, file);
    if whole.has_errors() && !options.force {
        return Err(Error::Parse(whole.diags));
    }
    let source = Source::new(text);
    let apart = (source.body != text).then(|| parse(&source.body, file));
    let parsed = apart.as_ref().unwrap_or(&whole);
    let (body, notes) = lay_out(&source.body, parsed, options);
    // The layout depends on the text alone, so an unchanged text needs no check.
    if options.verify && body != source.body {
        check(&source.body, parsed, &body, options).map_err(Error::Check)?;
    }
    let has_errors = whole.has_errors();
    let mut diagnostics = whole.diags;
    let mut sink = DiagSink::new();
    for (lo, hi) in notes.unbalanced {
        Diag::warning(Code::W0311, "unbalanced \"fmt: off/on\" comment")
            .primary(
                Span::new(file, source.outside(lo), source.outside(hi)),
                "closes nothing",
            )
            .rule("`// fmt: on` ends a region that `// fmt: off` starts")
            .help("remove this comment, or write `// fmt: off` above the region")
            .emit_warning(&mut sink);
    }
    for (lo, hi) in notes.duplicates {
        Diag::warning(Code::W0312, "duplicate import removed")
            .primary(
                Span::new(file, source.outside(lo), source.outside(hi)),
                "written above",
            )
            .rule("`--fix-imports` keeps one of two imports that are alike")
            .help("nothing is left to do")
            .emit_warning(&mut sink);
    }
    diagnostics.extend(sink.into_diagnostics());
    Ok(Formatted {
        text: source.finish(&body),
        diagnostics,
        has_errors,
    })
}
