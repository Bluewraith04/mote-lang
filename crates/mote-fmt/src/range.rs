//! Formatting of the statements, items or members that cover a range.

use std::ops::Range;

use mote_base::{FileId, Severity};
use mote_syntax::SyntaxKind::*;
use mote_syntax::{SyntaxElement, SyntaxNode};

use crate::doc::INDENT;
use crate::edits::{Edit, edits};
use crate::print::{Builder, Settings, list_of};
use crate::trivia::{line_indent, tokens};
use crate::verify;

/// Why a range is not formatted.
#[derive(Debug, PartialEq, Eq)]
pub enum RangeError {
    /// An error in or around the statements of the range.
    Damaged,
    /// The result failed the self check.
    Check(verify::Failure),
}

/// The edits that format the units covering `range` and nothing else.
pub fn format_range(text: &str, range: Range<usize>) -> Result<Vec<Edit>, RangeError> {
    let parsed = crate::parse(text, FileId::from_u32(0));
    let root = parsed.syntax();
    let lo = range.start.min(text.len()) as u32;
    let hi = (range.end.min(text.len()) as u32).max(lo);
    let covers = |unit: &Range<u32>| {
        if lo == hi {
            unit.start <= lo && lo <= unit.end
        } else {
            unit.start < hi && unit.end > lo
        }
    };
    // The innermost list whose delimiters hold the range and whose entries
    // meet it.
    let found = root
        .descendants()
        .filter_map(|node| {
            let list = list_of(&node)?;
            let inside = list.inside.start <= lo && hi <= list.inside.end;
            let met = list.units.iter().any(|u| covers(&written(u)));
            (inside && met).then_some((node, list))
        })
        .last();
    let Some((node, list)) = found else {
        return Ok(Vec::new());
    };
    let first = list.units.iter().position(|u| covers(&written(u)));
    let last = list.units.iter().rposition(|u| covers(&written(u)));
    let (Some(first), Some(last)) = (first, last) else {
        return Ok(Vec::new());
    };
    let start = written(&list.units[first]).start as usize;
    let end = list.units[last].text_range().end as usize;
    let enclosing = if node.kind() == SOURCE_FILE {
        start as u32..end as u32
    } else {
        node.text_range()
    };
    let damaged = parsed.diags.iter().any(|d| {
        d.severity == Severity::Error
            && d.primary.span.lo() < enclosing.end
            && d.primary.span.hi() >= enclosing.start
    }) || list.units[first..=last].iter().any(holds_error);
    if damaged {
        return Err(RangeError::Damaged);
    }
    let crlf = text.contains("\r\n");
    let base = (line_indent(text, start) + INDENT / 2) / INDENT * INDENT;
    let mut builder = Builder::new(text, &root, Settings::default());
    let (doc, stop) = builder.units(&node, first..last + 1);
    let mut printed = builder.docs.print(doc, base);
    printed.truncate(printed.trim_end().len());
    let line = text[..start].rfind('\n').map_or(0, |at| at + 1);
    let from = if text[line..start].trim().is_empty() {
        line
    } else {
        printed = printed.trim_start().to_string();
        start
    };
    if crlf {
        printed = printed.replace("\r\n", "\n").replace('\n', "\r\n");
    }
    let stop = (stop as usize).max(end);
    let result = format!("{}{printed}{}", &text[..from], &text[stop..]);
    check(text, &result)?;
    Ok(edits(text, &result))
}

/// The bytes of an entry without the trivia before it.
fn written(unit: &SyntaxElement) -> Range<u32> {
    let whole = unit.text_range();
    let start = match unit {
        SyntaxElement::Node(node) => tokens(node)
            .iter()
            .find(|t| !t.kind().is_trivia())
            .map_or(whole.start, |t| t.text_range().start),
        SyntaxElement::Token(_) => whole.start,
    };
    start..whole.end
}

fn holds_error(unit: &SyntaxElement) -> bool {
    match unit {
        SyntaxElement::Node(node) => node.descendants().any(|n: SyntaxNode| n.kind() == ERROR),
        SyntaxElement::Token(_) => true,
    }
}

fn check(old: &str, new: &str) -> Result<(), RangeError> {
    let failed = |code, what| Err(RangeError::Check(verify::failure(code, what)));
    let normal = |t: &str| t.replace("\r\n", "\n");
    let (old, new) = (normal(old), normal(new));
    if verify::comments(&old) != verify::comments(&new) {
        return failed(mote_base::Code::E9031, "comments");
    }
    let (a, b) = (
        crate::parse(&old, FileId::from_u32(0)),
        crate::parse(&new, FileId::from_u32(0)),
    );
    if verify::shape(&a.green, false) != verify::shape(&b.green, false) {
        return failed(mote_base::Code::E9030, "tree");
    }
    Ok(())
}
