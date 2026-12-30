//! What a command prints: diagnostics in the format asked for, and the
//! records of a build.

use std::io::{IsTerminal, Write};

use mote_base::{
    ColorChoice, Diag, DiagSink, RenderOptions, Report, SourceProvider, render_human,
    render_json_line, trace,
};

use crate::args::{Color, Format, Global};

/// Diagnostics rendered in both formats.
#[derive(Clone, Debug, Default)]
pub struct Rendered {
    pub human: String,
    /// One JSON object per diagnostic.
    pub json: Vec<String>,
    pub errors: usize,
    pub warnings: usize,
}

impl Rendered {
    pub fn is_empty(&self) -> bool {
        self.json.is_empty()
    }

    pub fn merge(&mut self, other: Rendered) {
        self.human.push_str(&other.human);
        self.json.extend(other.json);
        self.errors += other.errors;
        self.warnings += other.warnings;
    }
}

/// A report in both formats.
pub fn render_report(
    report: &Report,
    src: &dyn SourceProvider,
    options: RenderOptions,
) -> Rendered {
    Rendered {
        human: if report.diagnostics.is_empty() {
            String::new()
        } else {
            render_human(report, src, options)
        },
        json: report
            .diagnostics
            .iter()
            .map(|d| render_json_line(d, src))
            .collect(),
        errors: report.errors,
        warnings: report.warnings,
    }
}

/// One diagnostic in both formats.
pub fn render_diag(diag: Diag, src: &dyn SourceProvider, options: RenderOptions) -> Rendered {
    let mut sink = DiagSink::new();
    diag.emit(&mut sink);
    render_report(&sink.finish(src, usize::MAX, false), src, options)
}

/// Where a command writes, and how.
pub struct Output<'a> {
    pub global: Global,
    out: &'a mut dyn Write,
    err: &'a mut dyn Write,
    errors: usize,
    warnings: usize,
}

impl<'a> Output<'a> {
    pub fn new(global: Global, out: &'a mut dyn Write, err: &'a mut dyn Write) -> Output<'a> {
        Output {
            global,
            out,
            err,
            errors: 0,
            warnings: 0,
        }
    }

    pub fn json(&self) -> bool {
        self.global.format == Format::Json
    }

    pub fn render_options(&self) -> RenderOptions {
        let color = match self.global.color {
            Color::Always => ColorChoice::Always,
            Color::Never => ColorChoice::Never,
            Color::Auto => {
                if std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none() {
                    ColorChoice::Always
                } else {
                    ColorChoice::Never
                }
            }
        };
        RenderOptions {
            color,
            ..RenderOptions::default()
        }
    }

    /// Prints diagnostics.
    pub fn diagnostics(&mut self, rendered: &Rendered) {
        self.errors += rendered.errors;
        self.warnings += rendered.warnings;
        if self.json() {
            for line in &rendered.json {
                let _ = writeln!(self.out, "{line}");
            }
        } else if !(self.global.quiet && rendered.errors == 0) {
            let _ = self.err.write_all(rendered.human.as_bytes());
        }
    }

    /// Prints requested data.
    pub fn data(&mut self, text: &str) {
        let _ = self.out.write_all(text.as_bytes());
    }

    /// Prints one record of the machine format.
    pub fn record(&mut self, line: &str) {
        if self.json() {
            let _ = writeln!(self.out, "{line}");
        }
    }

    /// Prints a line of detail, when the command was asked for it.
    pub fn detail(&mut self, text: &str) {
        if self.global.verbose > 0 && !self.json() {
            let _ = writeln!(self.err, "{text}");
        }
    }

    /// Prints text to the error stream.
    pub fn error_text(&mut self, text: &str) {
        let _ = self.err.write_all(text.as_bytes());
    }

    /// Sends what was written.
    pub fn flush(&mut self) {
        let _ = self.out.flush();
        let _ = self.err.flush();
    }

    /// Ends the output of a command: the summary line of the machine format.
    pub fn finish(&mut self) {
        if self.json() {
            let summary = format!(
                "{{\"schema\":\"mote-diagnostic/1\",\"kind\":\"summary\",\"errors\":{},\
                 \"warnings\":{}}}",
                self.errors, self.warnings
            );
            let _ = writeln!(self.out, "{summary}");
        }
        if self.global.time_passes {
            self.time_passes();
        }
        let _ = self.out.flush();
        let _ = self.err.flush();
    }

    /// Prints the self time of each step, summed over the threads.
    fn time_passes(&mut self) {
        let times = trace::self_times(trace::drain());
        let total: u64 = times.iter().map(|t| t.nanos).sum();
        let ms = |nanos: u64| nanos as f64 / 1e6;
        let _ = writeln!(self.err, "{:>10} {:>8}  step", "ms", "count");
        for time in times.iter().filter(|t| t.nanos >= 100_000) {
            let _ = writeln!(
                self.err,
                "{:>10.1} {:>8}  {} {}",
                ms(time.nanos),
                time.count,
                time.phase,
                time.name
            );
        }
        let _ = writeln!(self.err, "{:>10.1} {:>8}  total", ms(total), "");
    }
}

/// Quotes a string for JSON.
pub fn json_string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
