//! `mote fmt`: formats source files, or reports what would change.

use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use mote_base::{
    Code, Diag, Diagnostic, NormPath, RenderOptions, Report, Severity, SourceMap, Span,
};
use mote_fmt::{Edit, Error, Options, RangeError};

use crate::args::{FmtFlags, Position};
use crate::command::FAILED;
use crate::output::{Output, Rendered, json_string, render_diag, render_report};

/// The exit status of a formatter that failed its own check.
const BROKEN: u8 = 2;

/// The name standard input has when no path is given for it.
const STDIN: &str = "<stdin>";

/// What became of one file.
#[derive(Default)]
struct Done {
    path: String,
    diagnostics: Rendered,
    /// Text for standard output.
    data: String,
    /// A line for standard error that is not a diagnostic.
    note: String,
    changed: bool,
    edits: Vec<Edit>,
    status: u8,
}

pub fn command(flags: &FmtFlags, out: &mut Output<'_>) -> u8 {
    let render = out.render_options();
    let json = out.json();
    let results = if flags.stdin {
        vec![standard_input(flags, json, render)]
    } else {
        match files(&flags.paths) {
            Ok(files) => each(&files, out.global.jobs, |path| {
                one_file(path, flags, json, render)
            }),
            Err((path, error)) => vec![unreadable(&path, &error.to_string(), render)],
        }
    };
    let mut status = 0;
    let mut changed = 0;
    for done in &results {
        status = status.max(done.status);
        changed += usize::from(done.changed);
        out.diagnostics(&done.diagnostics);
        if !done.note.is_empty() {
            out.error_text(&done.note);
        }
        if json {
            out.record(&record(done));
        } else {
            out.data(&done.data);
        }
    }
    out.record(&format!(
        "{{\"schema\":\"mote-fmt/1\",\"kind\":\"summary\",\"files\":{},\"changed\":{changed}}}",
        results.len()
    ));
    out.flush();
    status
}

fn record(done: &Done) -> String {
    let edits: Vec<String> = done
        .edits
        .iter()
        .map(|e| {
            format!(
                "{{\"start\":{},\"end\":{},\"text\":{}}}",
                e.range.start,
                e.range.end,
                json_string(&e.text)
            )
        })
        .collect();
    let state = match (done.status, done.changed) {
        (0, false) => "unchanged",
        (_, true) => "changed",
        _ => "failed",
    };
    format!(
        "{{\"schema\":\"mote-fmt/1\",\"kind\":\"file\",\"path\":{},\"state\":\"{state}\",\
         \"edits\":[{}]}}",
        json_string(&done.path),
        edits.join(",")
    )
}

/// The files the paths name: each file, and the sources under each folder.
fn files(paths: &[PathBuf]) -> Result<Vec<PathBuf>, (PathBuf, std::io::Error)> {
    let mut out = Vec::new();
    let here = [PathBuf::from(".")];
    let paths = if paths.is_empty() { &here[..] } else { paths };
    for path in paths {
        let found = fs::metadata(path).map_err(|e| (path.clone(), e))?;
        if found.is_dir() {
            walk(path, &mut out).map_err(|e| (path.clone(), e))?;
        } else {
            out.push(path.clone());
        }
    }
    Ok(out)
}

/// The sources under a folder, but for build output, hidden folders and
/// generated files.
fn walk(folder: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let mut entries = fs::read_dir(folder)?.collect::<std::io::Result<Vec<_>>>()?;
    entries.sort_by_key(fs::DirEntry::file_name);
    for entry in entries {
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if entry.file_type()?.is_dir() {
            if name != "target" && !name.starts_with('.') {
                walk(&path, out)?;
            }
        } else if path.extension().is_some_and(|e| e == "mote") && !generated(&path) {
            out.push(path);
        }
    }
    Ok(())
}

fn generated(path: &Path) -> bool {
    let mut start = [0; 32];
    fs::File::open(path)
        .and_then(|mut file| file.read(&mut start))
        .is_ok_and(|read| start[..read].starts_with(b"// @generated"))
}

/// `work` on every file, on several threads, in the order of the files.
fn each(files: &[PathBuf], jobs: Option<usize>, work: impl Fn(&Path) -> Done + Sync) -> Vec<Done> {
    let threads = jobs
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
        .min(files.len())
        .max(1);
    let next = AtomicUsize::new(0);
    let mut results: Vec<(usize, Done)> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut own = Vec::new();
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        let Some(path) = files.get(at) else {
                            return own;
                        };
                        own.push((at, work(path)));
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|w| {
                w.join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    });
    results.sort_by_key(|r| r.0);
    results.into_iter().map(|r| r.1).collect()
}

fn failure(path: &str, diag: Rendered) -> Done {
    Done {
        path: path.to_string(),
        diagnostics: diag,
        status: FAILED,
        ..Done::default()
    }
}

/// An error about a whole file.
fn about_file(
    path: &str,
    code: Code,
    message: &str,
    rule: &str,
    help: &str,
    render: RenderOptions,
) -> Rendered {
    let mut map = SourceMap::new();
    let Ok(file) = map.add_file(NormPath::new(path), String::new()) else {
        return Rendered {
            human: format!("error[{}]: {message}: {path}\n", code.as_str()),
            errors: 1,
            ..Rendered::default()
        };
    };
    let diag = Diag::error(code, message)
        .primary(Span::new(file, 0, 0), "this file")
        .rule(rule)
        .help(help);
    render_diag(diag, &map, render)
}

fn unreadable(path: &Path, error: &str, render: RenderOptions) -> Done {
    let path = path.to_string_lossy();
    let diag = about_file(
        &path,
        Code::E8012,
        &format!("cannot read source file: {error}"),
        "every source file must be readable",
        "check that the file exists and its permissions allow reading",
        render,
    );
    failure(&path, diag)
}

fn not_utf8(path: &str, render: RenderOptions) -> Done {
    let diag = about_file(
        path,
        Code::E8011,
        "source file is not valid UTF-8",
        "source files are UTF-8",
        "save the file as UTF-8",
        render,
    );
    failure(path, diag)
}

fn render(diagnostics: Vec<Diagnostic>, map: &SourceMap, options: RenderOptions) -> Rendered {
    let errors = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let report = Report {
        warnings: diagnostics.len() - errors,
        errors,
        suppressed: 0,
        diagnostics,
    };
    render_report(&report, map, options)
}

fn one_file(path: &Path, flags: &FmtFlags, json: bool, options: RenderOptions) -> Done {
    let name = path.to_string_lossy().into_owned();
    let bytes = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) => return unreadable(path, &error.to_string(), options),
    };
    let Ok(text) = String::from_utf8(bytes) else {
        return not_utf8(&name, options);
    };
    let (mut done, formatted) = formatted(&name, &text, flags, options);
    let Some(formatted) = formatted else {
        return done;
    };
    done.changed = formatted != text;
    if done.changed && json {
        done.edits = mote_fmt::edits(&text, &formatted);
    }
    if flags.diff {
        done.data = mote_fmt::diff(&name, &text, &formatted);
    }
    if flags.check {
        if done.changed {
            done.status = done.status.max(FAILED);
            if !flags.diff {
                done.data = format!("{name}\n");
            }
        }
    } else if done.changed
        && !flags.diff
        && let Err(error) = replace(path, &formatted)
    {
        let diag = about_file(
            &name,
            Code::E8013,
            &format!("cannot write the file: {error}"),
            "a formatted file is written back to its place",
            "allow the current user to write it",
            options,
        );
        done.diagnostics.merge(diag);
        done.status = done.status.max(FAILED);
    }
    done
}

/// Writes a file whole: another file takes its place.
fn replace(path: &Path, text: &str) -> std::io::Result<()> {
    let permissions = fs::metadata(path)?.permissions();
    if permissions.readonly() {
        return Err(std::io::Error::from(std::io::ErrorKind::PermissionDenied));
    }
    // A link stays a link, and what it names is replaced.
    let path = fs::canonicalize(path)?;
    let mut temporary = path.clone().into_os_string();
    temporary.push(format!(".{}.tmp", std::process::id()));
    let temporary = PathBuf::from(temporary);
    let written = fs::File::create(&temporary)
        .and_then(|mut file| file.write_all(text.as_bytes()))
        .and_then(|()| fs::set_permissions(&temporary, permissions))
        .and_then(|()| fs::rename(&temporary, &path));
    if written.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    written
}

fn standard_input(flags: &FmtFlags, json: bool, options: RenderOptions) -> Done {
    let name = flags
        .stdin_path
        .as_ref()
        .map_or(STDIN.to_string(), |p| p.to_string_lossy().into_owned());
    let mut bytes = Vec::new();
    if let Err(error) = std::io::stdin().read_to_end(&mut bytes) {
        return unreadable(Path::new(&name), &error.to_string(), options);
    }
    let Ok(text) = String::from_utf8(bytes) else {
        return not_utf8(&name, options);
    };
    let (mut done, formatted) = formatted(&name, &text, flags, options);
    let Some(formatted) = formatted else {
        return done;
    };
    done.changed = formatted != text;
    if done.changed && json {
        done.edits = mote_fmt::edits(&text, &formatted);
    }
    if flags.check && done.changed {
        done.status = done.status.max(FAILED);
    }
    done.data = if flags.diff {
        mote_fmt::diff(&name, &text, &formatted)
    } else if flags.check {
        String::new()
    } else {
        formatted
    };
    done
}

/// The byte of a line and column, both from 1, the column in characters.
fn offset(text: &str, (line, column): Position) -> usize {
    let start: usize = text
        .split_inclusive('\n')
        .take(line - 1)
        .map(str::len)
        .sum();
    let rest = text[start..].split(['\n', '\r']).next().unwrap_or("");
    let within = rest
        .char_indices()
        .nth(column - 1)
        .map_or(rest.len(), |(at, _)| at);
    start + within
}

/// The formatting of a text, if it has one, and what was said about it.
fn formatted(
    name: &str,
    text: &str,
    flags: &FmtFlags,
    options: RenderOptions,
) -> (Done, Option<String>) {
    let mut done = Done {
        path: name.to_string(),
        ..Done::default()
    };
    if let Some((from, to)) = flags.range {
        let range = offset(text, from)..offset(text, to);
        return match mote_fmt::format_range(text, range) {
            Ok(edits) => {
                let result = mote_fmt::apply(text, &edits);
                (done, Some(result))
            }
            Err(RangeError::Damaged) => {
                done.note = format!("{name}: the range is not formatted: it holds parse errors\n");
                done.status = FAILED;
                (done, None)
            }
            Err(RangeError::Check(failure)) => {
                done.diagnostics = broken(name, &failure, options);
                done.status = BROKEN;
                (done, None)
            }
        };
    }
    let mut map = SourceMap::new();
    let Ok(file) = map.add_file(NormPath::new(name), text.to_string()) else {
        return (
            unreadable(Path::new(name), "the file is too large", options),
            None,
        );
    };
    let settings = Options {
        force: flags.force,
        fix_imports: flags.fix_imports,
        verify: !flags.no_verify,
    };
    match mote_fmt::format(text, file, &settings) {
        Ok(result) => {
            done.diagnostics = render(result.diagnostics, &map, options);
            (done, Some(result.text))
        }
        Err(Error::Parse(diagnostics)) => {
            done.diagnostics = render(diagnostics, &map, options);
            done.status = FAILED;
            (done, None)
        }
        Err(Error::Check(failure)) => {
            done.diagnostics = broken(name, &failure, options);
            done.status = BROKEN;
            (done, None)
        }
    }
}

fn broken(name: &str, failure: &mote_fmt::Failure, options: RenderOptions) -> Rendered {
    about_file(
        name,
        failure.code,
        &format!(
            "formatter self check of {} failed; the file is unchanged",
            failure.check
        ),
        "the formatter changes only the layout",
        "report this as a compiler bug with the source file",
        options,
    )
}
