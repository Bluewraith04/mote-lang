//! The diagnostic object, its builder and the sink that collects it.

use crate::hash::FxHashSet;

use crate::hash::{Fingerprint, StableHash, StableHasher};
use crate::lint::{Level, LintLevels};
use crate::registry::Code;
use crate::source::SourceProvider;
use crate::span::{DUMMY_SPAN, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub span: Span,
    pub text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteKind {
    Rule,
    Info,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    pub kind: NoteKind,
    pub text: String,
}

/// How safely a suggestion can be applied, safest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Applicability {
    MachineApplicable,
    MaybeIncorrect,
    HasPlaceholders,
    Manual,
}

impl Applicability {
    pub fn as_str(self) -> &'static str {
        match self {
            Applicability::MachineApplicable => "machine-applicable",
            Applicability::MaybeIncorrect => "maybe-incorrect",
            Applicability::HasPlaceholders => "has-placeholders",
            Applicability::Manual => "manual",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    pub span: Span,
    pub replacement: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Suggestion {
    pub message: String,
    pub applicability: Applicability,
    pub edits: Vec<Edit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainStep {
    pub span: Span,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: Code,
    pub severity: Severity,
    pub lint: Option<&'static str>,
    pub message: String,
    pub primary: Label,
    pub secondary: Vec<Label>,
    pub notes: Vec<Note>,
    pub help: Vec<String>,
    pub suggestions: Vec<Suggestion>,
    pub chain: Vec<ChainStep>,
    pub related: Vec<Label>,
    pub promoted: bool,
}

impl Diagnostic {
    /// Every span the diagnostic holds.
    fn spans(&self) -> impl Iterator<Item = Span> + '_ {
        let labels = std::iter::once(&self.primary)
            .chain(&self.secondary)
            .chain(&self.related)
            .map(|label| label.span);
        let edits = self.suggestions.iter().flat_map(|s| &s.edits);
        labels
            .chain(edits.map(|edit| edit.span))
            .chain(self.chain.iter().map(|step| step.span))
    }

    fn identity(&self) -> Fingerprint {
        let mut hasher = StableHasher::new();
        self.code.as_str().stable_hash(&mut hasher);
        self.primary.span.stable_hash(&mut hasher);
        self.message.stable_hash(&mut hasher);
        hasher.finish()
    }
}

/// Proof that an error was reported. Only `Diag::emit` creates one.
///
/// ```compile_fail
/// let proof = mote_base::ErrorGuaranteed(());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ErrorGuaranteed(());

/// Builder of a `Diagnostic`.
#[must_use = "a diagnostic is reported only when emitted"]
#[derive(Debug)]
pub struct Diag {
    inner: Diagnostic,
    primaries: u32,
}

impl Diag {
    pub fn error(code: Code, message: impl Into<String>) -> Diag {
        Diag::new(code, Severity::Error, message.into())
    }

    pub fn warning(code: Code, message: impl Into<String>) -> Diag {
        Diag::new(code, Severity::Warning, message.into())
    }

    fn new(code: Code, severity: Severity, message: String) -> Diag {
        Diag {
            inner: Diagnostic {
                code,
                severity,
                lint: code.info().lint.map(|lint| lint.name),
                message,
                primary: Label {
                    span: DUMMY_SPAN,
                    text: String::new(),
                },
                secondary: Vec::new(),
                notes: Vec::new(),
                help: Vec::new(),
                suggestions: Vec::new(),
                chain: Vec::new(),
                related: Vec::new(),
                promoted: false,
            },
            primaries: 0,
        }
    }

    pub fn code(&self) -> Code {
        self.inner.code
    }

    pub fn primary(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.primaries += 1;
        self.inner.primary = Label {
            span,
            text: text.into(),
        };
        self
    }

    pub fn secondary(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.inner.secondary.push(Label {
            span,
            text: text.into(),
        });
        self
    }

    /// The rule that was broken; every diagnostic has one.
    pub fn rule(mut self, text: impl Into<String>) -> Diag {
        let note = Note {
            kind: NoteKind::Rule,
            text: text.into(),
        };
        self.inner.notes.insert(0, note);
        self
    }

    pub fn note(mut self, text: impl Into<String>) -> Diag {
        self.inner.notes.push(Note {
            kind: NoteKind::Info,
            text: text.into(),
        });
        self
    }

    pub fn help(mut self, text: impl Into<String>) -> Diag {
        self.inner.help.push(text.into());
        self
    }

    pub fn suggest(
        mut self,
        message: impl Into<String>,
        applicability: Applicability,
        edits: Vec<Edit>,
    ) -> Diag {
        self.inner.suggestions.push(Suggestion {
            message: message.into(),
            applicability,
            edits,
        });
        self
    }

    fn suggest_one(
        self,
        span: Span,
        message: impl Into<String>,
        replacement: impl Into<String>,
        applicability: Applicability,
    ) -> Diag {
        let edit = Edit {
            span,
            replacement: replacement.into(),
        };
        self.suggest(message, applicability, vec![edit])
    }

    pub fn suggest_machine(
        self,
        span: Span,
        message: impl Into<String>,
        replacement: impl Into<String>,
    ) -> Diag {
        self.suggest_one(span, message, replacement, Applicability::MachineApplicable)
    }

    pub fn suggest_maybe(
        self,
        span: Span,
        message: impl Into<String>,
        replacement: impl Into<String>,
    ) -> Diag {
        self.suggest_one(span, message, replacement, Applicability::MaybeIncorrect)
    }

    pub fn suggest_placeholder(
        self,
        span: Span,
        message: impl Into<String>,
        replacement: impl Into<String>,
    ) -> Diag {
        self.suggest_one(span, message, replacement, Applicability::HasPlaceholders)
    }

    pub fn suggest_manual(self, message: impl Into<String>) -> Diag {
        self.suggest(message, Applicability::Manual, Vec::new())
    }

    pub fn chain_step(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.inner.chain.push(ChainStep {
            span,
            text: text.into(),
        });
        self
    }

    pub fn related(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.inner.related.push(Label {
            span,
            text: text.into(),
        });
        self
    }

    /// Reports an error.
    pub fn emit(self, sink: &mut DiagSink) -> ErrorGuaranteed {
        assert_eq!(
            self.inner.severity,
            Severity::Error,
            "warnings are reported with emit_warning"
        );
        sink.accept(self);
        ErrorGuaranteed(())
    }

    /// Reports a warning, subject to its lint level.
    pub fn emit_warning(self, sink: &mut DiagSink) {
        assert_eq!(
            self.inner.severity,
            Severity::Warning,
            "errors are reported with emit"
        );
        sink.accept(self);
    }

    fn violation(&self, known_files: Option<usize>) -> Option<&'static str> {
        let diag = &self.inner;
        if self.primaries != 1 || diag.primary.span == DUMMY_SPAN {
            return Some("a diagnostic needs exactly one primary span");
        }
        if !diag.notes.iter().any(|note| note.kind == NoteKind::Rule) {
            return Some("a diagnostic needs a rule note");
        }
        if diag.help.is_empty() && diag.suggestions.is_empty() {
            return Some("a diagnostic needs a suggestion or a help line");
        }
        for suggestion in &diag.suggestions {
            let mut spans: Vec<Span> = suggestion.edits.iter().map(|e| e.span).collect();
            spans.sort_by_key(|span| (span.file, span.lo(), span.hi()));
            if spans.windows(2).any(|w| w[0].overlaps(w[1]) == Some(true)) {
                return Some("edits of one suggestion overlap");
            }
        }
        if let Some(count) = known_files
            && diag.spans().any(|span| span.file.as_usize() >= count)
        {
            return Some("a span names an unknown file");
        }
        if diag.code.info().severity != diag.severity {
            return Some("the severity differs from the registry");
        }
        None
    }
}

/// Collects the diagnostics of one thread or query; sinks are merged.
#[derive(Debug, Default)]
pub struct DiagSink {
    pub levels: LintLevels,
    /// Whether lints set to allow are kept, for the reporting sink to decide.
    keeps_allowed: bool,
    diagnostics: Vec<Diagnostic>,
    seen: FxHashSet<Fingerprint>,
    errors: usize,
    known_files: Option<usize>,
}

/// The diagnostics of a run, ready to render.
#[derive(Debug, Default)]
pub struct Report {
    pub diagnostics: Vec<Diagnostic>,
    pub errors: usize,
    pub warnings: usize,
    /// Errors left out by the error limit.
    pub suppressed: usize,
}

impl DiagSink {
    pub fn new() -> DiagSink {
        DiagSink::default()
    }

    /// A sink that drops nothing, for diagnostics that are reported again
    /// under the levels in force.
    pub fn collecting() -> DiagSink {
        DiagSink {
            keeps_allowed: true,
            ..DiagSink::default()
        }
    }

    /// Makes spans that name a file past `count` invalid.
    pub fn set_file_count(&mut self, count: usize) {
        self.known_files = Some(count);
    }

    /// Errors collected so far.
    pub fn error_count(&self) -> usize {
        self.errors
    }

    /// Invalid diagnostics panic in debug builds and carry a note in release.
    fn accept(&mut self, mut diag: Diag) {
        if let Some(violation) = diag.violation(self.known_files) {
            if cfg!(debug_assertions) {
                crate::ice!("{}: {violation}", diag.inner.code.as_str());
            }
            diag = diag.note(format!("internal compiler error: {violation}"));
        }
        let mut diag = diag.inner;
        match self.levels.resolve(diag.code) {
            Some(Level::Allow) if !self.keeps_allowed => return,
            Some(Level::Deny | Level::Forbid) => diag.severity = Severity::Error,
            Some(Level::Allow | Level::Warn) | None => {}
        }
        self.add(diag);
    }

    /// Adds a diagnostic that another sink accepted, under this sink's levels.
    pub fn replay(&mut self, diag: &Diagnostic) {
        let mut diag = diag.clone();
        match self.levels.resolve(diag.code) {
            Some(Level::Allow) if !self.keeps_allowed => return,
            Some(Level::Deny | Level::Forbid) => diag.severity = Severity::Error,
            Some(Level::Allow | Level::Warn) | None => {}
        }
        self.add(diag);
    }

    fn add(&mut self, diag: Diagnostic) {
        if !self.seen.insert(diag.identity()) {
            return;
        }
        self.errors += usize::from(diag.severity == Severity::Error);
        self.diagnostics.push(diag);
    }

    /// The diagnostics in the order first reported.
    pub fn into_diagnostics(self) -> Vec<Diagnostic> {
        self.diagnostics
    }

    pub fn merge(&mut self, other: DiagSink) {
        for diag in other.diagnostics {
            self.add(diag);
        }
    }

    /// Sorts, promotes warnings if asked and applies the error limit.
    pub fn finish(
        self,
        src: &dyn SourceProvider,
        max_errors: usize,
        deny_warnings: bool,
    ) -> Report {
        let mut diagnostics = self.diagnostics;
        if deny_warnings {
            for diag in &mut diagnostics {
                if diag.severity == Severity::Warning {
                    diag.severity = Severity::Error;
                    diag.promoted = true;
                }
            }
        }
        let path = |diag: &Diagnostic| {
            let file = diag.primary.span.file;
            src.contains(file).then(|| src.path(file))
        };
        diagnostics.sort_by(|a, b| {
            (
                path(a),
                a.primary.span.lo(),
                a.severity,
                a.code.as_str(),
                &a.message,
            )
                .cmp(&(
                    path(b),
                    b.primary.span.lo(),
                    b.severity,
                    b.code.as_str(),
                    &b.message,
                ))
        });
        let mut report = Report::default();
        for diag in diagnostics {
            match diag.severity {
                Severity::Warning => report.warnings += 1,
                Severity::Error if max_errors != 0 && report.errors == max_errors => {
                    report.suppressed += 1;
                    continue;
                }
                Severity::Error => report.errors += 1,
            }
            report.diagnostics.push(diag);
        }
        report
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::{FileId, NormPath, SourceMap};

    fn at(file: u32, lo: u32) -> Span {
        Span::new(FileId::from_u32(file), lo, lo + 1)
    }

    fn error(span: Span) -> Diag {
        Diag::error(Code::E2001, "mismatched types")
            .primary(span, "here")
            .rule("types must match")
            .help("change one")
    }

    fn warning(span: Span) -> Diag {
        Diag::warning(Code::W1002, "unused import")
            .primary(span, "here")
            .rule("imports are used")
            .help("remove it")
    }

    #[test]
    fn invalid_diagnostics_panic() {
        let edit = |lo| Edit {
            span: at(0, lo),
            replacement: String::new(),
        };
        let bare = || Diag::error(Code::E2001, "m").rule("r").help("h");
        let cases = [
            bare(),
            bare().primary(DUMMY_SPAN, ""),
            bare().primary(at(0, 0), "").primary(at(0, 0), ""),
            Diag::error(Code::E2001, "m")
                .primary(at(0, 0), "")
                .help("h"),
            Diag::error(Code::E2001, "m")
                .primary(at(0, 0), "")
                .rule("r"),
            error(at(0, 0)).suggest("s", Applicability::MaybeIncorrect, vec![edit(1), edit(1)]),
            error(at(7, 0)),
            Diag::error(Code::W1002, "m")
                .primary(at(0, 0), "")
                .rule("r")
                .help("h"),
        ];
        for diag in cases {
            let result = std::panic::catch_unwind(|| {
                let mut sink = DiagSink::new();
                sink.set_file_count(1);
                let _ = diag.emit(&mut sink);
            });
            assert_eq!(result.is_err(), cfg!(debug_assertions));
        }
    }

    #[test]
    fn report_does_not_depend_on_merge_order() {
        let mut src = SourceMap::new();
        for name in ["b", "a"] {
            src.add_file(NormPath::new(name), "0123456789".into())
                .unwrap();
        }
        let spans: Vec<Span> = (0..2)
            .flat_map(|f| (0..4).map(move |lo| at(f, lo)))
            .collect();
        let report = |seed: usize| {
            let mut all = DiagSink::new();
            for i in 0..spans.len() {
                let span = spans[(i * (2 * seed + 1) + seed) % spans.len()];
                let mut sink = DiagSink::new();
                warning(span).emit_warning(&mut sink);
                let _ = error(span).emit(&mut sink);
                let _ = error(span).emit(&mut sink);
                all.merge(sink);
            }
            let report = all.finish(&src, 5, false);
            let order: Vec<_> = report
                .diagnostics
                .iter()
                .map(|d| (d.primary.span.file.index(), d.primary.span.lo(), d.severity))
                .collect();
            (order, report.errors, report.warnings, report.suppressed)
        };
        let first = report(0);
        assert_eq!((first.1, first.2, first.3), (5, 8, 3));
        assert_eq!(first.0[0], (1, 0, Severity::Error));
        assert_eq!(first.0[1], (1, 0, Severity::Warning));
        for seed in 1..100 {
            assert_eq!(report(seed), first);
        }
    }

    #[test]
    fn levels_drop_deny_and_promote() {
        let mut src = SourceMap::new();
        src.add_file(NormPath::new("a"), "0123".into()).unwrap();
        let mut sink = DiagSink::new();
        let mark = sink.levels.push("unused-import", Level::Allow).unwrap();
        warning(at(0, 0)).emit_warning(&mut sink);
        sink.levels.pop(mark);
        sink.levels.push("unused-import", Level::Deny).unwrap();
        warning(at(0, 1)).emit_warning(&mut sink);
        assert_eq!(sink.error_count(), 1);
        sink.levels.pop(0);
        warning(at(0, 2)).emit_warning(&mut sink);
        let report = sink.finish(&src, 0, true);
        let promoted: Vec<bool> = report.diagnostics.iter().map(|d| d.promoted).collect();
        assert_eq!(promoted, [false, true]);
        assert_eq!(report.errors, 2);
    }
}
