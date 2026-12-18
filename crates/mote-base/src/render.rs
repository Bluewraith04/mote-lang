//! Human and JSON forms of diagnostics. Neither reads the disk or the terminal.

use std::fmt::Write;
use std::ops::Range;

use crate::diag::{Applicability, Diagnostic, Edit, NoteKind, Report, Severity};
use crate::source::SourceProvider;
use crate::span::Span;
use crate::text::{BytePos, TAB_WIDTH, crop_line, display_width};

const SCHEMA: &str = "mote-diagnostic/1";
const MAX_SPAN_LINES: u32 = 5;
const MAX_CHAIN: usize = 8;

/// Whether to colour, as decided by the caller.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ColorChoice {
    #[default]
    Never,
    Always,
}

#[derive(Clone, Copy, Debug)]
pub struct RenderOptions {
    pub color: ColorChoice,
    pub width: usize,
    pub unicode: bool,
}

impl Default for RenderOptions {
    fn default() -> Self {
        RenderOptions {
            color: ColorChoice::Never,
            width: 100,
            unicode: false,
        }
    }
}

const RED: &str = "31";
const YELLOW: &str = "33";
const BLUE: &str = "34";
const GREEN: &str = "32";
const BOLD: &str = "1";

struct Style {
    bar: &'static str,
    arrow: &'static str,
    primary: char,
    secondary: char,
    top: &'static str,
    bottom: char,
    options: RenderOptions,
}

impl Style {
    fn new(options: RenderOptions) -> Style {
        let unicode = options.unicode;
        Style {
            bar: if unicode { "│" } else { "|" },
            arrow: if unicode { "──▶" } else { "-->" },
            primary: if unicode { '━' } else { '^' },
            secondary: if unicode { '─' } else { '-' },
            top: if unicode { "╭" } else { "/" },
            bottom: if unicode { '─' } else { '_' },
            options,
        }
    }

    fn paint(&self, color: &str, text: &str) -> String {
        match self.options.color {
            ColorChoice::Always => format!("\x1b[{color}m{text}\x1b[0m"),
            ColorChoice::Never => text.to_string(),
        }
    }
}

/// A span moved inside its file, and whether it had to be.
struct Place {
    first: u32,
    last: u32,
    lo: u32,
    hi: u32,
    adjusted: bool,
}

fn place(src: &dyn SourceProvider, span: Span) -> Option<Place> {
    if !src.contains(span.file) {
        return None;
    }
    let index = src.line_index(span.file);
    let lo = index.floor_boundary(BytePos(span.lo()));
    let hi = index.floor_boundary(BytePos(span.hi()));
    let first = index.line_of(lo);
    // A span that ends just after a line break ends on the line before it.
    let mut last = index.line_of(hi);
    if last > first && index.line_range(last).start == hi.0 as usize {
        last -= 1;
    }
    Some(Place {
        first,
        last,
        lo: lo.0,
        hi: hi.0,
        adjusted: lo.0 != span.lo() || hi.0 != span.hi(),
    })
}

/// `file:line:col` of a span's start.
fn location(src: &dyn SourceProvider, span: Span) -> String {
    match place(src, span) {
        Some(at) => format!(
            "{}:{}:{}",
            src.display_name(span.file),
            at.first,
            src.line_index(span.file).col_scalar(BytePos(at.lo)).0
        ),
        None => "<unknown>".to_string(),
    }
}

/// A line as shown: tabs expanded and control characters written as `^X`.
fn visible(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '\t' => out.push_str(&" ".repeat(TAB_WIDTH)),
            '\u{feff}' => {}
            _ if ch.is_ascii_control() => {
                out.push('^');
                out.push(char::from(ch as u8 ^ 0x40));
            }
            _ => out.push(ch),
        }
    }
    out
}

/// Columns of bytes `lo..hi` of a line in its visible form.
fn columns(line: &str, lo: usize, hi: usize) -> Range<usize> {
    let width = |end: usize| display_width(&visible(&line[..end.min(line.len())]));
    width(lo)..width(hi).max(width(lo) + 1)
}

struct Annotation<'a> {
    span: Span,
    place: Place,
    /// Byte offset of the first line.
    line_start: usize,
    text: &'a str,
    primary: bool,
}

struct Snippet<'a> {
    style: &'a Style,
    gutter: usize,
    out: &'a mut String,
}

impl Snippet<'_> {
    fn row(&mut self, number: Option<u32>, rest: &str) {
        let number = number.map(|n| n.to_string()).unwrap_or_default();
        let bar = self.style.paint(BLUE, self.style.bar);
        let line = format!(" {number:>width$} {bar}", width = self.gutter);
        if rest.is_empty() {
            writeln!(self.out, "{line}").unwrap();
        } else {
            writeln!(self.out, "{line} {rest}").unwrap();
        }
    }

    /// A source line with one underline row per label, the primary last.
    fn single_line(&mut self, number: u32, line: &str, labels: &[&Annotation], color: &str) {
        let start = labels
            .iter()
            .find(|a| a.primary)
            .or(labels.first())
            .map(|a| columns(line, a.from(line), a.to(line)));
        let shown = visible(line);
        let width = self.style.options.width;
        let cropped = crop_line(&shown, start.clone().unwrap_or(0..0), width);
        // Every column moves by the amount the first one moved.
        let shift = start.map_or(0, |s| s.start as isize - cropped.span.start as isize);
        self.row(Some(number), &cropped.text);
        for label in labels {
            let cols = columns(line, label.from(line), label.to(line));
            let from = (cols.start as isize - shift).max(0) as usize;
            let (mark, color) = match label.primary {
                true => (self.style.primary, color),
                false => (self.style.secondary, BLUE),
            };
            let marks = mark.to_string().repeat(cols.len());
            let pad = " ".repeat(from);
            let fits = from + cols.len() + 1 + display_width(label.text) <= width;
            if label.text.is_empty() {
                self.row(None, &format!("{pad}{}", self.style.paint(color, &marks)));
            } else if fits {
                let text = format!("{marks} {}", label.text);
                self.row(None, &format!("{pad}{}", self.style.paint(color, &text)));
            } else {
                self.row(None, &format!("{pad}{}", self.style.paint(color, &marks)));
                let text = format!("{} {}", self.style.bar, label.text);
                self.row(None, &format!("{pad}{}", self.style.paint(color, &text)));
            }
        }
    }

    /// A span over several lines, marked by a bracket in the gutter.
    fn multi_line(&mut self, src: &dyn SourceProvider, label: &Annotation, color: &str) {
        let index = src.line_index(label.span.file);
        let (first, last) = (label.place.first, label.place.last);
        let color = if label.primary { color } else { BLUE };
        let total = last - first + 1;
        for number in first..=last {
            if total > MAX_SPAN_LINES && number > first + 1 && number < last - 1 {
                if number == first + 2 {
                    writeln!(self.out, " ...").unwrap();
                }
                continue;
            }
            let lead = if number == first {
                self.style.top
            } else {
                self.style.bar
            };
            let shown = visible(index.line_text(number));
            let text = crop_line(&shown, 0..0, self.style.options.width).text;
            let lead = self.style.paint(color, lead);
            self.row(Some(number), format!("{lead} {text}").trim_end());
        }
        let line = index.line_text(last);
        let end = (label.place.hi as usize).saturating_sub(index.line_range(last).start);
        let col = columns(line, end, end)
            .start
            .saturating_sub(1)
            .min(self.style.options.width);
        let mark = if label.primary {
            self.style.primary
        } else {
            self.style.secondary
        };
        let tail = format!(
            "{}{}{mark} {}",
            self.style.bar,
            self.style.bottom.to_string().repeat(col + 1),
            label.text
        );
        self.row(None, &self.style.paint(color, tail.trim_end()));
    }
}

impl Annotation<'_> {
    /// Byte offset of the start within its line.
    fn from(&self, line: &str) -> usize {
        self.offset_in(line, self.place.lo)
    }

    fn to(&self, line: &str) -> usize {
        self.offset_in(line, self.place.hi)
    }

    fn offset_in(&self, line: &str, offset: u32) -> usize {
        (offset as usize)
            .saturating_sub(self.line_start)
            .min(line.len())
    }
}

/// Labels of a diagnostic, the primary file first, in source order.
fn annotations<'a>(src: &dyn SourceProvider, diag: &'a Diagnostic) -> Vec<Annotation<'a>> {
    let labels = std::iter::once((&diag.primary, true))
        .chain(diag.secondary.iter().map(|label| (label, false)));
    let mut found: Vec<Annotation> = labels
        .filter_map(|(label, primary)| {
            let place = place(src, label.span)?;
            let line_start = src
                .line_index(label.span.file)
                .line_range(place.first)
                .start;
            Some(Annotation {
                span: label.span,
                place,
                line_start,
                text: &label.text,
                primary,
            })
        })
        .collect();
    // On one line the primary comes last.
    found.sort_by_key(|a| {
        let elsewhere = a.span.file != diag.primary.span.file;
        (elsewhere, a.span.file, a.place.first, a.primary, a.place.lo)
    });
    found
}

/// The lines a suggestion changes: number, new text and marked columns.
fn preview(src: &dyn SourceProvider, edits: &[Edit]) -> Option<Vec<(u32, String, String)>> {
    let mut sorted: Vec<&Edit> = edits.iter().collect();
    sorted.sort_by_key(|edit| (edit.span.file, edit.span.lo()));
    let mut lines: Vec<(u32, String, String)> = Vec::new();
    let file = sorted.first()?.span.file;
    let mut rest = sorted.as_slice();
    while let Some(first) = rest.first() {
        let at = place(src, first.span)?;
        let index = src.line_index(file);
        let range = index.line_range(at.first);
        let old = index.line_text(at.first);
        let count = rest
            .iter()
            .take_while(|edit| edit.span.lo() as usize <= range.end)
            .count();
        let (here, after) = rest.split_at(count.max(1));
        let (mut new, mut marked, mut copied) = (String::new(), Vec::new(), 0);
        for edit in here {
            let lo = (edit.span.lo() as usize).checked_sub(range.start)?;
            let hi = (edit.span.hi() as usize).checked_sub(range.start)?;
            if edit.span.file != file || hi > old.len() || edit.replacement.contains('\n') {
                return None;
            }
            new.push_str(old.get(copied..lo)?);
            let from = new.len();
            new.push_str(&edit.replacement);
            let mark = if edit.replacement.is_empty() {
                '~'
            } else {
                '+'
            };
            marked.push((from, new.len(), mark));
            copied = hi;
        }
        new.push_str(old.get(copied..)?);
        let mut marks = String::new();
        for (from, to, mark) in marked {
            let cols = columns(&new, from, to);
            let pad = cols.start.saturating_sub(marks.len());
            marks.push_str(&" ".repeat(pad));
            marks.push_str(&mark.to_string().repeat(cols.len()));
        }
        lines.push((at.first, visible(&new), marks));
        rest = after;
    }
    Some(lines)
}

/// Keeps the first and last steps of a long chain.
fn chain_lines(src: &dyn SourceProvider, diag: &Diagnostic) -> Vec<String> {
    let step = |s: &crate::diag::ChainStep| format!("{} at {}", s.text, location(src, s.span));
    let chain = &diag.chain;
    if chain.len() <= MAX_CHAIN {
        return chain.iter().map(step).collect();
    }
    let hidden = format!("... {} more steps ...", chain.len() - 6);
    let head = chain[..3].iter().map(step);
    let tail = chain[chain.len() - 3..].iter().map(step);
    head.chain([hidden]).chain(tail).collect()
}

fn warn_adjusted() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        eprintln!("internal compiler error[E9000]: a diagnostic span does not fit its file");
    });
}

fn render_one(out: &mut String, diag: &Diagnostic, src: &dyn SourceProvider, style: &Style) {
    let color = match diag.severity {
        Severity::Error => RED,
        Severity::Warning => YELLOW,
    };
    let head = format!("{}[{}]", diag.severity.as_str(), diag.code.as_str());
    let message = style.paint(BOLD, &format!(": {}", diag.message));
    writeln!(out, "{}{message}", style.paint(color, &head)).unwrap();

    let labels = annotations(src, diag);
    let previews: Vec<_> = diag
        .suggestions
        .iter()
        .map(|suggestion| (suggestion, preview(src, &suggestion.edits)))
        .collect();
    let edited = previews.iter().filter_map(|(_, lines)| lines.as_ref());
    let highest = labels
        .iter()
        .map(|a| a.place.last)
        .chain(edited.flatten().map(|line| line.0))
        .max()
        .unwrap_or(1);
    let gutter = highest.to_string().len();
    let pad = " ".repeat(gutter + 1);
    let arrow = style.paint(BLUE, style.arrow);
    writeln!(out, "{pad}{arrow} {}", location(src, diag.primary.span)).unwrap();

    let mut snippet = Snippet { style, gutter, out };
    snippet.row(None, "");
    let (single, multi): (Vec<_>, Vec<_>) =
        labels.iter().partition(|a| a.place.first == a.place.last);
    let mut shown: Option<(Span, u32)> = None;
    for group in
        single.chunk_by(|a, b| (a.span.file, a.place.first) == (b.span.file, b.place.first))
    {
        let (span, number) = (group[0].span, group[0].place.first);
        match shown {
            Some((before, _)) if before.file != span.file => {
                let at = location(src, span);
                writeln!(snippet.out, "{pad}::: {at}").unwrap();
                snippet.row(None, "");
            }
            Some((_, line)) if number > line + 1 => writeln!(snippet.out, "...").unwrap(),
            _ => {}
        }
        let index = src.line_index(span.file);
        snippet.single_line(number, index.line_text(number), group, color);
        shown = Some((span, number));
    }
    for label in multi {
        if label.span.file != diag.primary.span.file {
            let at = location(src, label.span);
            writeln!(snippet.out, "{pad}::: {at}").unwrap();
        }
        snippet.multi_line(src, label, color);
    }
    snippet.row(None, "");

    let indent = " ".repeat(gutter + 2);
    let footer = |out: &mut String, kind: &str, text: &str| {
        writeln!(out, "{indent}= {kind}: {text}").unwrap();
    };
    for note in &diag.notes {
        match note.kind {
            NoteKind::Rule => footer(snippet.out, "note", &format!("rule: {}", note.text)),
            NoteKind::Info => footer(snippet.out, "note", &note.text),
        }
    }
    for line in chain_lines(src, diag) {
        footer(snippet.out, "note", &line);
    }
    for label in &diag.related {
        let text = format!("{} at {}", label.text, location(src, label.span));
        footer(snippet.out, "note", &text);
    }
    if labels.iter().any(|a| a.place.adjusted) || labels.len() <= diag.secondary.len() {
        footer(snippet.out, "note", "(span adjusted)");
        warn_adjusted();
    }
    for help in &diag.help {
        footer(snippet.out, "help", &style.paint(GREEN, help));
    }
    for (suggestion, lines) in &previews {
        if lines.is_none() {
            footer(
                snippet.out,
                "help",
                &style.paint(GREEN, &suggestion.message),
            );
        }
    }
    for (suggestion, lines) in previews {
        let Some(lines) = lines else { continue };
        snippet.row(None, "");
        if suggestion.applicability == Applicability::HasPlaceholders {
            let text = format!("{}: fill in the <...> parts", suggestion.message);
            writeln!(snippet.out, "{indent}= help: {text}").unwrap();
        }
        for (number, text, marks) in lines {
            snippet.row(Some(number), &text);
            snippet.row(None, &style.paint(GREEN, &marks));
        }
    }
    let code = diag.code.as_str();
    writeln!(snippet.out, "{indent}= explain: mote explain {code}").unwrap();
}

fn counted(count: usize, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

/// The human form of a report, ending in its summary line.
pub fn render_human(report: &Report, src: &dyn SourceProvider, options: RenderOptions) -> String {
    let style = Style::new(options);
    let mut out = String::new();
    for diag in &report.diagnostics {
        render_one(&mut out, diag, src, &style);
        out.push('\n');
    }
    if report.suppressed > 0 {
        let more = report.suppressed;
        writeln!(
            out,
            "{}: too many errors; {more} more not shown",
            style.paint(RED, "error")
        )
        .unwrap();
    }
    let warnings = counted(report.warnings, "warning");
    if report.errors > 0 {
        let errors = counted(report.errors, "error");
        let tail = match report.warnings {
            0 => String::new(),
            _ => format!("; {warnings} emitted"),
        };
        let head = style.paint(RED, "error");
        writeln!(out, "{head}: aborting due to {errors}{tail}").unwrap();
    } else if report.warnings > 0 {
        writeln!(
            out,
            "{}: {warnings} emitted",
            style.paint(YELLOW, "warning")
        )
        .unwrap();
    }
    out
}

fn string(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            _ if ch < ' ' => write!(out, "\\u{:04x}", u32::from(ch)).unwrap(),
            _ => out.push(ch),
        }
    }
    out.push('"');
}

/// Writes `[a,b,...]`.
fn array<T>(out: &mut String, items: &[T], mut each: impl FnMut(&mut String, &T)) {
    out.push('[');
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        each(out, item);
    }
    out.push(']');
}

fn file_and_offsets(out: &mut String, src: &dyn SourceProvider, span: Span) {
    out.push_str("{\"file\":");
    let name = match src.contains(span.file) {
        true => src.display_name(span.file),
        false => "<unknown>".to_string(),
    };
    string(out, &name);
    write!(out, ",\"lo\":{},\"hi\":{}", span.lo(), span.hi()).unwrap();
}

/// A span with its lines, columns and label.
fn labelled(out: &mut String, src: &dyn SourceProvider, span: Span, label: &str) {
    file_and_offsets(out, src, span);
    let position = |offset: u32| match src.contains(span.file) {
        true => {
            let index = src.line_index(span.file);
            let at = BytePos(offset);
            (
                index.line_of(index.floor_boundary(at)),
                index.col_scalar(at).0,
            )
        }
        false => (1, 1),
    };
    let (line, col) = position(span.lo());
    let (end_line, end_col) = position(span.hi());
    write!(
        out,
        ",\"line\":{line},\"col\":{col},\"end_line\":{end_line},\"end_col\":{end_col},\"label\":"
    )
    .unwrap();
    string(out, label);
    out.push('}');
}

/// One diagnostic as a JSON line without its newline.
pub fn render_json_line(diag: &Diagnostic, src: &dyn SourceProvider) -> String {
    let mut out = format!(
        "{{\"schema\":\"{SCHEMA}\",\"kind\":\"diagnostic\",\"code\":\"{}\",\
         \"severity\":\"{}\",\"lint\":",
        diag.code.as_str(),
        diag.severity.as_str()
    );
    match diag.lint {
        Some(lint) => string(&mut out, lint),
        None => out.push_str("null"),
    }
    write!(out, ",\"promoted\":{},\"message\":", diag.promoted).unwrap();
    string(&mut out, &diag.message);
    out.push_str(",\"primary\":");
    labelled(&mut out, src, diag.primary.span, &diag.primary.text);
    out.push_str(",\"secondary\":");
    array(&mut out, &diag.secondary, |out, l| {
        labelled(out, src, l.span, &l.text)
    });
    out.push_str(",\"notes\":");
    array(&mut out, &diag.notes, |out, note| {
        let kind = match note.kind {
            NoteKind::Rule => "rule",
            NoteKind::Info => "info",
        };
        write!(out, "{{\"kind\":\"{kind}\",\"text\":").unwrap();
        string(out, &note.text);
        out.push('}');
    });
    out.push_str(",\"help\":");
    array(&mut out, &diag.help, |out, help| string(out, help));
    out.push_str(",\"suggestions\":");
    array(&mut out, &diag.suggestions, |out, suggestion| {
        out.push_str("{\"message\":");
        string(out, &suggestion.message);
        let applicability = suggestion.applicability.as_str();
        write!(out, ",\"applicability\":\"{applicability}\",\"edits\":").unwrap();
        array(out, &suggestion.edits, |out, edit| {
            file_and_offsets(out, src, edit.span);
            out.push_str(",\"replacement\":");
            string(out, &edit.replacement);
            out.push('}');
        });
        out.push('}');
    });
    out.push_str(",\"chain\":");
    array(&mut out, &diag.chain, |out, s| {
        labelled(out, src, s.span, &s.text)
    });
    if !diag.related.is_empty() {
        out.push_str(",\"related\":");
        array(&mut out, &diag.related, |out, l| {
            labelled(out, src, l.span, &l.text)
        });
    }
    write!(
        out,
        ",\"explain\":\"mote explain {}\"}}",
        diag.code.as_str()
    )
    .unwrap();
    out
}

/// The last JSON line of a run.
pub fn render_json_summary(report: &Report) -> String {
    format!(
        "{{\"schema\":\"{SCHEMA}\",\"kind\":\"summary\",\"errors\":{},\"warnings\":{},\
         \"suppressed\":{}}}",
        report.errors, report.warnings, report.suppressed
    )
}
