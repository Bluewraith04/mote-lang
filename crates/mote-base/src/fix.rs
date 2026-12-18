//! Applying suggested edits to file texts.

use std::collections::BTreeMap;

use crate::diag::{Applicability, Diagnostic, Edit, Suggestion};
use crate::source::{FileId, SourceProvider};
use crate::span::Span;

#[derive(Debug, Default)]
pub struct FixResult {
    /// The changed files and their new text.
    pub new_texts: BTreeMap<FileId, String>,
    pub applied: Vec<Suggestion>,
    /// Suggestions that overlap an applied one.
    pub skipped: Vec<Suggestion>,
}

/// Two edits conflict if they share a byte or one inserts inside the other.
fn conflict(a: Span, b: Span) -> bool {
    let inside = |point: Span, range: Span| {
        point.is_empty() && range.lo() < point.lo() && point.lo() < range.hi()
    };
    a.file == b.file
        && (a.overlaps(b) == Some(true) && !a.is_empty() && !b.is_empty()
            || inside(a, b)
            || inside(b, a))
}

/// Runs one round over the suggestions at least as safe as `least`, which is
/// never looser than maybe-incorrect. Nothing is written to disk.
pub fn apply_fixes(
    diagnostics: &[Diagnostic],
    src: &dyn SourceProvider,
    least: Applicability,
) -> FixResult {
    let least = least.min(Applicability::MaybeIncorrect);
    let mut candidates: Vec<&Suggestion> = diagnostics
        .iter()
        .flat_map(|diag| &diag.suggestions)
        .filter(|s| s.applicability <= least && !s.edits.is_empty())
        .collect();
    let start = |s: &Suggestion| s.edits.iter().map(|e| (e.span.file, e.span.lo())).min();
    candidates.sort_by_key(|s| start(s));

    let mut result = FixResult::default();
    let mut edits: Vec<&Edit> = Vec::new();
    for suggestion in candidates {
        let clashes = suggestion
            .edits
            .iter()
            .any(|new| edits.iter().any(|old| conflict(new.span, old.span)));
        if clashes {
            result.skipped.push(suggestion.clone());
        } else {
            edits.extend(&suggestion.edits);
            result.applied.push(suggestion.clone());
        }
    }

    // Stable, so inserts at one offset keep the order of emission.
    edits.sort_by_key(|edit| (edit.span.file, edit.span.lo(), edit.span.hi()));
    let mut by_file: BTreeMap<FileId, Vec<&Edit>> = BTreeMap::new();
    for edit in edits {
        by_file.entry(edit.span.file).or_default().push(edit);
    }
    for (file, edits) in by_file {
        let old = src.text(file);
        let mut new = String::with_capacity(old.len());
        let mut copied = 0;
        for edit in edits {
            let (lo, hi) = (edit.span.lo() as usize, edit.span.hi() as usize);
            let (Some(kept), true) = (old.get(copied..lo), old.is_char_boundary(hi)) else {
                crate::ice!("an edit splits a character or leaves the file");
            };
            new.push_str(kept);
            new.push_str(&edit.replacement);
            copied = hi;
        }
        new.push_str(&old[copied..]);
        result.new_texts.insert(file, new);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diag::{Diag, DiagSink};
    use crate::registry::Code;
    use crate::source::{NormPath, SourceMap};

    #[test]
    fn overlaps_are_skipped_whole_and_inserts_keep_order() {
        let mut src = SourceMap::new();
        let file = src
            .add_file(NormPath::new("a"), "héllo world".into())
            .unwrap();
        let edit = |lo, hi, text: &str| Edit {
            span: Span::new(file, lo, hi),
            replacement: text.into(),
        };
        use Applicability::{HasPlaceholders, MachineApplicable, MaybeIncorrect};
        let mut sink = DiagSink::new();
        let _ = Diag::error(Code::E2001, "m")
            .primary(Span::new(file, 0, 1), "")
            .rule("r")
            .suggest("first", MachineApplicable, vec![edit(0, 6, "HELLO")])
            .suggest(
                "clash",
                MachineApplicable,
                vec![edit(3, 4, "x"), edit(7, 12, "y")],
            )
            .suggest("one", MachineApplicable, vec![edit(12, 12, "1")])
            .suggest("two", MachineApplicable, vec![edit(12, 12, "2")])
            .suggest("unsure", MaybeIncorrect, vec![edit(7, 12, "there")])
            .suggest("holes", HasPlaceholders, vec![edit(6, 7, "<sep>")])
            .emit(&mut sink);
        let report = sink.finish(&src, 0, false);

        let safe = apply_fixes(&report.diagnostics, &src, MachineApplicable);
        assert_eq!(safe.new_texts[&file], "HELLO world12");
        assert_eq!((safe.applied.len(), safe.skipped.len()), (3, 1));

        let all = apply_fixes(&report.diagnostics, &src, Applicability::Manual);
        assert_eq!(all.new_texts[&file], "HELLO there12");
    }
}
