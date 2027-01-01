//! The steps the commands share: loading the package, checking and lowering
//! it, and rendering what goes wrong.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use mote_base::text::{LINE_WIDTH, display_width};
use mote_base::trace::span;
use mote_base::{
    BytePos, Code, Diag, DiagSink, FileId, Level, Limits, LintLevels, NormPath, RenderOptions,
    Report, Severity, SourceMap, SourceProvider, Span, Target,
};
use mote_db::syntax::{Sources, file_text};
use mote_db::{Cx, Db, DbOptions, Durability, Root};
use mote_ir::lints::LargeCopies;
use mote_ir::lower::instance_name;
use mote_ir::lower::{START, Test, lower_start, lower_tests};
use mote_ir::mono::{MonoSet, mono_set, note_instantiations};
use mote_ir::ownership::InsertOwnership;
use mote_ir::pass::run_pipeline;
use mote_ir::queries::{LayoutMarkers, ir_of_instance, owned_ir};
use mote_ir::text::{parse_module, print_module};
use mote_ir::{Function, Loc, Module};
use mote_legalize::legalize;
use mote_legalize::{LegalizedIr, legalized_ir};
use mote_syntax::SyntaxKind;
use mote_types::comptime::{set_embedded_file, set_engine};
use mote_types::config::{BuildConfig, Profile, set_build_config};
use mote_types::entry::{MainForm, leak_report, main_form, main_function, test_functions};
use mote_types::set_derive_store;
use mote_types::ty::DefKind;
use mote_types::{PackageSources, TyList, def_map, generics_of, package, set_package};

use crate::args::{IrLevel, TestFilter};
use crate::cache::{Cache, KeyBuilder};
use crate::output::{Rendered, render_diag, render_report};

/// The name of the function a program starts in.
pub(crate) const ENTRY: &str = "pkg.main";

/// The function the program of `module` starts in.
pub(crate) fn entry(module: &Module) -> &'static str {
    if module.get(START).is_some() {
        START
    } else {
        ENTRY
    }
}

/// Adds the function a program starts in when something follows its `main`:
/// the report of an error it returns, or of the blocks it did not free.
fn add_start(cx: &Cx<'_>, target: Target, module: &mut Module) {
    let map = def_map(cx, ());
    let Some(main) = main_function(&map) else {
        return;
    };
    if !generics_of(cx, main).params.is_empty() {
        return;
    }
    let finish = match main_form(cx, main) {
        MainForm::Reports { finish, error } => Some((finish, error)),
        MainForm::Unit => None,
        MainForm::Invalid => return,
    };
    let report = leak_report(cx);
    if finish.is_none() && report.is_none() {
        return;
    }
    let Some(start) = lower_start(cx, main, finish, report, target) else {
        mote_base::ice!("`main` has no signature");
    };
    insert_start(start, module);
}

/// Adds the function that runs the tests `filter` selects.
fn add_tests(cx: &Cx<'_>, filter: &TestFilter, target: Target, module: &mut Module) {
    let map = def_map(cx, ());
    let tests: Vec<Test> = test_functions(cx)
        .into_iter()
        .filter_map(|def| {
            let full = instance_name(cx, &map, def, TyList::EMPTY);
            let name = full.strip_prefix("pkg.").unwrap_or(&full).to_string();
            let error = match main_form(cx, def) {
                MainForm::Reports { error, .. } => Some(error),
                _ => None,
            };
            filter.selects(&name).then_some(Test { def, name, error })
        })
        .collect();
    let Some(start) = lower_tests(cx, &tests, target) else {
        mote_base::ice!("`std` has nothing to run tests with");
    };
    insert_start(start, module);
}

fn insert_start(mut start: Function, module: &mut Module) {
    let finished = run_pipeline(&[&InsertOwnership], &mut start, |_, _| {})
        .and_then(|()| legalize(&mut start, |_, _| {}));
    if let Err(error) = finished {
        mote_base::ice!("the start of the program is invalid: {error:?}");
    }
    module.insert(start);
}

/// What a package is checked and lowered for.
pub(crate) struct Settings<'c> {
    pub target: Target,
    pub profile: Profile,
    pub check_unsafe: bool,
    pub detect_leaks: bool,
    pub deny_leaks: bool,
    pub leak_json: bool,
    pub std_internals: bool,
    pub tests: Option<TestFilter>,
    pub levels: Vec<(String, Level)>,
    pub deny_warnings: bool,
    pub error_limit: Option<usize>,
    pub comptime_steps: Option<u64>,
    pub jobs: Option<usize>,
    /// Where lowered modules are kept between runs.
    pub cache: Option<&'c Cache>,
    pub render: RenderOptions,
}

impl Settings<'_> {
    fn lint_levels(&self) -> LintLevels {
        let mut levels = LintLevels::default();
        for (name, level) in &self.levels {
            // The command line names only lints that exist.
            let _ = levels.set_command_line(name, *level);
        }
        levels
    }
}

/// A package after the checks and lowering.
pub(crate) struct Analysis {
    pub db: Db,
    pub sources: Sources,
    pub root_file: FileId,
    /// Every diagnostic found; empty when the lowered module came from the cache.
    pub rendered: Rendered,
    /// The lowered functions, when there is no error.
    pub module: Option<Module>,
    /// The module was read from the cache.
    pub cached: bool,
}

/// The files of the package: the root file and every `.mote` file under its folder.
fn package_paths(root: &Path) -> Result<Vec<PathBuf>, std::io::Error> {
    let folder = root.parent().unwrap_or(Path::new("."));
    let mut paths = Vec::new();
    collect(folder, &mut paths)?;
    if !paths.iter().any(|p| p == root) {
        paths.push(root.to_path_buf());
    }
    paths.sort();
    Ok(paths)
}

/// A database holding the files of a package.
struct Loaded {
    db: Db,
    root_file: FileId,
    /// The name and bytes of every file.
    inputs: Vec<(String, Vec<u8>)>,
}

fn load(root: &Path, s: &Settings<'_>) -> Result<Loaded, Rendered> {
    let _timer = span("pass", "load");
    let render = s.render;
    // A bare file name has an empty parent. Under `.`, it has a folder to read
    // and is spelled as the files found there are.
    let root = &match root.parent() {
        Some(parent) if parent.as_os_str().is_empty() => Path::new(".").join(root),
        _ => root.to_path_buf(),
    };
    let folder = root.parent().unwrap_or(Path::new("."));
    let paths = package_paths(root).map_err(|e| unreadable_file(folder, &e.to_string(), render))?;
    let mut options = DbOptions::from_env();
    if let Some(limit) = s.error_limit {
        options.limits.max_errors = limit;
    }
    if let Some(steps) = s.comptime_steps {
        options.limits.comptime_steps = steps;
    }
    if let Some(jobs) = s.jobs {
        options.threads = jobs;
    }
    let limits = options.limits;
    let mut db = Db::new(options);
    let mut files = Vec::new();
    let mut root_file = None;
    let mut embeds = BTreeSet::new();
    let mut inputs = Vec::new();
    for path in &paths {
        let name = NormPath::from_path(path)
            .map_err(|e| unreadable_file(path, &format!("{e:?}"), render))?;
        let bytes = fs::read(path).map_err(|e| unreadable_file(path, &e.to_string(), render))?;
        inputs.push((name.to_string(), bytes.clone()));
        let mut map = SourceMap::new();
        // The map checks that the bytes are text the compiler takes.
        let text = match map.add_bytes(name.clone(), bytes) {
            Ok(file) => map.text(file),
            Err(error) => return Err(unreadable_load(path, &error, render)),
        };
        let file = db.write(|w| {
            let file = w.file_id(name);
            w.set_file_text(file, Arc::clone(&text), Durability::Low);
            file
        });
        if path == root {
            root_file = Some(file);
        }
        embeds.extend(embedded_paths(&text, file, &limits));
        files.push(file);
    }
    let Some(root_file) = root_file else {
        return Err(unreadable_file(root, "the root file is missing", render));
    };
    db.write(|w| {
        set_package(
            w,
            PackageSources {
                root: root_file,
                files,
                prelude: true,
            },
        );
        set_build_config(
            w,
            BuildConfig {
                target: s.target,
                profile: s.profile,
                check_unsafe: s.check_unsafe,
                detect_leaks: s.detect_leaks,
                deny_leaks: s.deny_leaks,
                leak_json: s.leak_json,
                std_internals: s.std_internals,
                test: s.tests.is_some(),
            },
        );
        set_engine(w, mote_ir::interp::engine);
        if let Some(cache) = s.cache {
            set_derive_store(w, Arc::new(cache.clone()));
        }
    });
    for path in embeds {
        // A file that cannot be read is reported where it is named.
        if let Ok(bytes) = fs::read(folder.join(&path)) {
            inputs.push((format!("embed:{path}"), bytes.clone()));
            db.write(|w| set_embedded_file(w, path, bytes));
        }
    }
    Ok(Loaded {
        db,
        root_file,
        inputs,
    })
}

/// The files inside the package that a source file embeds.
fn embedded_paths(text: &Arc<str>, file: FileId, limits: &Limits) -> Vec<String> {
    if !text.contains("@embed_") {
        return Vec::new();
    }
    let Ok(parse) = mote_syntax::parse_file(text, file, limits, None) else {
        return Vec::new();
    };
    let tree = parse.syntax();
    let calls = tree.descendants();
    calls
        .filter(|node| node.kind() == SyntaxKind::BUILTIN_CALL)
        .filter(|node| node.text().trim_start().starts_with("@embed_"))
        .filter_map(|node| {
            let written = node.text();
            let path = written.split('"').nth(1)?.to_string();
            let inside = !path.starts_with('/')
                && !path.contains(['\\', ':'])
                && path.split('/').all(|part| part != "..");
            inside.then_some(path)
        })
        .collect()
}

/// Every `.mote` file under a folder.
fn collect(folder: &Path, found: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(folder)? {
        let entry = entry?;
        let path = entry.path();
        // The listing gives the type of all but a link without asking again.
        let kind = entry.file_type()?;
        if kind.is_dir() || (kind.is_symlink() && path.is_dir()) {
            collect(&path, found)?;
        } else if path.extension().is_some_and(|e| e == "mote") {
            found.push(path);
        }
    }
    Ok(())
}

/// The key of the lowered module of a package: its files and every setting
/// that changes what is lowered.
fn lowered_key(inputs: &[(String, Vec<u8>)], s: &Settings<'_>) -> mote_base::Fingerprint {
    let _timer = span("pass", "cache key");
    let mut key = KeyBuilder::new("lowered")
        .text(s.target.spec().triple)
        .text(s.profile.name())
        .text(&format!("{}", s.check_unsafe))
        .text(&format!(
            "{:?}",
            (s.detect_leaks, s.deny_leaks, s.leak_json)
        ))
        .text(&format!("{}", s.std_internals))
        .text(&format!("{}", s.deny_warnings))
        .text(&format!("{:?}", s.comptime_steps));
    if let Some(filter) = &s.tests {
        key = key.text("tests").bytes(&[u8::from(filter.exact)]);
        key = key.bytes(&(filter.names.len() as u64).to_le_bytes());
        for name in &filter.names {
            key = key.text(name);
        }
    }
    for (name, level) in &s.levels {
        key = key.text(name).text(&format!("{level:?}"));
    }
    for (name, bytes) in inputs {
        key = key.text(name).bytes(bytes);
    }
    key.finish()
}

fn db_sources(db: &Db) -> Sources {
    db.run(|cx| cx.sources())
        .unwrap_or_else(|_| mote_base::ice!("the sources are read without a query running"))
}

/// Loads, checks and lowers the package whose root module is `root`.
///
/// An error found in the files themselves is the `Err`; an error found in the
/// program is in the `Analysis`, with no module.
pub(crate) fn analyze(root: &Path, s: &Settings<'_>) -> Result<Analysis, Rendered> {
    let Loaded {
        db,
        root_file,
        inputs,
    } = load(root, s)?;
    let sources = db_sources(&db);
    let key = lowered_key(&inputs, s);
    if let Some(cache) = s.cache
        && let Some(bytes) = cache.get("lowered", key)
    {
        match std::str::from_utf8(&bytes)
            .ok()
            .and_then(|text| parse_module(text).ok())
        {
            Some(module) => {
                return Ok(Analysis {
                    db,
                    sources,
                    root_file,
                    rendered: Rendered::default(),
                    module: Some(module),
                    cached: true,
                });
            }
            None => cache.reject("lowered", key),
        }
    }
    let (rendered, module) = db.run(|cx| lower(cx, s)).map_err(|_| cancelled(s.render))?;
    let analysis = Analysis {
        db,
        sources,
        root_file,
        rendered,
        module,
        cached: false,
    };
    // A module from the cache is not asked for the form of its `main` again,
    // so one with a `main` of no valid form is not kept.
    if let (Some(cache), Some(module), true) =
        (s.cache, &analysis.module, analysis.rendered.is_empty())
        && form_of_main(&analysis) != Some(MainForm::Invalid)
    {
        let _timer = span("pass", "write lowered cache");
        let text = print_module(module);
        // A module is kept only when reading it back gives the same module.
        if parse_module(&text).is_ok_and(|read| read == *module) {
            cache.put("lowered", key, text.as_bytes());
        }
    }
    Ok(analysis)
}

fn cancelled(render: RenderOptions) -> Rendered {
    unreadable(
        Path::new("."),
        Code::E8012,
        "the command was cancelled",
        "a command runs to its end",
        "run the command again",
        render,
    )
}

/// Checks the package and lowers every function to the form the code
/// generator takes.
fn lower(cx: &Cx<'_>, s: &Settings<'_>) -> (Rendered, Option<Module>) {
    let sources = cx.sources();
    let timer = span("pass", "check");
    let mut checked = mote_types::check(cx, s.lint_levels(), s.deny_warnings);
    note_instantiations(cx, &mut checked);
    drop(timer);
    let checked = merge(checked, long_lines(cx, s));
    if checked.errors > 0 {
        return (render_report(&checked, &sources, s.render), None);
    }
    let map = def_map(cx, ());
    let timer = span("pass", "monomorphize");
    let instances = mono_set(cx, ());
    drop(timer);
    let mut roots: Vec<Root> = [
        Root::new::<MonoSet>(()),
        Root::new::<LayoutMarkers>(s.target),
    ]
    .into_iter()
    .chain(
        instances
            .0
            .iter()
            .map(|&instance| Root::new::<LegalizedIr>((instance, s.target))),
    )
    .collect();
    if s.lint_levels().resolve(Code::W4005) != Some(Level::Allow) {
        let own = instances.0.iter().filter(|(def, _)| {
            map.def(*def)
                .is_some_and(|d| !map.is_std(d.module) && d.kind == DefKind::Function)
        });
        roots.extend(own.map(|&instance| Root::new::<LargeCopies>((instance, s.target))));
    }
    let timer = span("pass", "lower");
    let mut lowered = cx.all_diagnostics(&roots, s.lint_levels(), s.deny_warnings);
    note_instantiations(cx, &mut lowered);
    drop(timer);
    let report = merge(checked, lowered);
    if report.errors > 0 {
        return (render_report(&report, &sources, s.render), None);
    }
    let mut module = Module::default();
    for &instance in &instances.0 {
        match legalized_ir(cx, (instance, s.target)).0.clone() {
            Some(function) => module.insert(function),
            None => mote_base::ice!(
                "`{}` has no IR and no error",
                instance_name(cx, &map, instance.0, instance.1)
            ),
        }
    }
    let timer = span("pass", "start function");
    match &s.tests {
        Some(filter) => add_tests(cx, filter, s.target, &mut module),
        None => add_start(cx, s.target, &mut module),
    }
    drop(timer);
    (render_report(&report, &sources, s.render), Some(module))
}

/// The lines of the package that are wider than the limit, if the lint is on.
fn long_lines(cx: &Cx<'_>, s: &Settings<'_>) -> Report {
    let _timer = span("pass", "long lines lint");
    let mut sink = DiagSink::new();
    sink.levels = s.lint_levels();
    let files = match sink.levels.resolve(Code::W0310) {
        Some(Level::Allow) => Vec::new(),
        _ => package(cx, ()).map_or_else(Vec::new, |p| p.files.clone()),
    };
    for file in files {
        let Some(text) = file_text(cx, file) else {
            continue;
        };
        let mut start = 0;
        for line in text.split_inclusive('\n') {
            let shown = line.trim_end_matches(['\r', '\n']);
            if display_width(shown) > LINE_WIDTH {
                let span = Span::new(file, start as u32, (start + shown.len()) as u32);
                Diag::warning(Code::W0310, "line is longer than 100 columns")
                    .primary(span, "this line")
                    .rule("a line of source fits in 100 columns")
                    .help("break the line, or run `mote fmt`")
                    .emit_warning(&mut sink);
            }
            start += line.len();
        }
    }
    sink.finish(&cx.sources(), usize::MAX, s.deny_warnings)
}

/// The diagnostics of two reports, each once.
fn merge(first: Report, second: Report) -> Report {
    let mut report = first;
    for diagnostic in second.diagnostics {
        if !report.diagnostics.contains(&diagnostic) {
            report.diagnostics.push(diagnostic);
        }
    }
    report.suppressed = report.suppressed.max(second.suppressed);
    let count = |severity| {
        report
            .diagnostics
            .iter()
            .filter(|d| d.severity == severity)
            .count()
    };
    report.errors = count(Severity::Error) + report.suppressed;
    report.warnings = count(Severity::Warning);
    report
}

/// The functions of the package at an earlier level, printed.
pub(crate) fn ir_text(analysis: &Analysis, s: &Settings<'_>, level: IrLevel) -> String {
    if level == IrLevel::L2 {
        return analysis
            .module
            .as_ref()
            .map(print_module)
            .unwrap_or_default();
    }
    let module = analysis
        .db
        .run(|cx| {
            let mut module = Module::default();
            for &instance in &mono_set(cx, ()).0 {
                let function = if level == IrLevel::L0 {
                    ir_of_instance(cx, (instance, s.target)).0.clone()
                } else {
                    owned_ir(cx, (instance, s.target)).0.clone()
                };
                if let Some(function) = function {
                    module.insert(function);
                }
            }
            module
        })
        .unwrap_or_default();
    print_module(&module)
}

/// Whether the root module has a `main` with type parameters.
fn generic_main(analysis: &Analysis) -> bool {
    analysis
        .db
        .run(|cx| {
            let map = def_map(cx, ());
            map.defs.iter().any(|d| {
                d.kind == DefKind::Function
                    && d.owner.is_none()
                    && !map.is_std(d.module)
                    && instance_name(cx, &map, d.def, TyList::EMPTY) == ENTRY
                    && !generics_of(cx, d.def).params.is_empty()
            })
        })
        .unwrap_or(false)
}

fn form_of_main(analysis: &Analysis) -> Option<MainForm> {
    let _timer = span("pass", "check main");
    let form = analysis.db.run(|cx| {
        let main = main_function(&def_map(cx, ()))?;
        Some(main_form(cx, main))
    });
    form.ok().flatten()
}

/// The program needs a `main` that takes nothing and gives nothing or a
/// `Result` of an error.
pub(crate) fn check_main(
    module: &Module,
    analysis: &Analysis,
    render: RenderOptions,
) -> Result<(), Rendered> {
    let problem = match module.get(ENTRY) {
        None if generic_main(analysis) => Some("`main` takes no type parameters"),
        None => Some("the program has no `main` function"),
        Some(_) if !analysis.cached && form_of_main(analysis) == Some(MainForm::Invalid) => {
            Some("`main` takes no parameters and gives nothing or a `Result<Null, E>` of an error")
        }
        Some(_) => None,
    };
    match problem {
        Some(problem) => Err(render_diag(
            Diag::error(Code::E5101, problem)
                .primary(
                    Span::new(analysis.root_file, 0, 0),
                    "the program starts at the root module",
                )
                .rule("a program starts at `fn main()` in its root module")
                .help("write `fn main() {}` in the root module"),
            &analysis.sources,
            render,
        )),
        None => Ok(()),
    }
}

/// `file:line:column` of a place in the source.
pub(crate) fn place(sources: &Sources, loc: Loc) -> String {
    let file = FileId::from_u32(loc.file);
    if !sources.contains(file) {
        return format!("<file {}>:{}", loc.file, loc.offset);
    }
    let index = sources.line_index(file);
    let at = BytePos(loc.offset);
    format!(
        "{}:{}:{}",
        sources.display_name(file),
        index.line_of(at),
        index.col_scalar(at).0
    )
}

/// An error about a file that is not in the database, placed at the start of
/// an empty stand-in for the file.
pub(crate) fn unreadable(
    path: &Path,
    code: Code,
    message: &str,
    rule: &str,
    help: &str,
    render: RenderOptions,
) -> Rendered {
    let mut map = SourceMap::new();
    let name = NormPath::new(&path.to_string_lossy());
    let Ok(file) = map.add_file(name, String::new()) else {
        let text = format!("error[{}]: {message}\n", code.as_str());
        return Rendered {
            human: text,
            json: Vec::new(),
            errors: 1,
            warnings: 0,
        };
    };
    let diag = Diag::error(code, message)
        .primary(Span::new(file, 0, 0), "this file is not read")
        .rule(rule)
        .help(help);
    render_diag(diag, &map, render)
}

pub(crate) fn unreadable_file(path: &Path, message: &str, render: RenderOptions) -> Rendered {
    unreadable(
        path,
        Code::E8012,
        &format!("cannot read source file: {message}"),
        "every source file of a module must be readable",
        "check that the file exists and its permissions allow reading",
        render,
    )
}

pub(crate) fn unreadable_load(
    path: &Path,
    error: &mote_base::LoadError,
    render: RenderOptions,
) -> Rendered {
    let mut map = SourceMap::new();
    let name = NormPath::new(&path.to_string_lossy());
    let Ok(file) = map.add_file(name, String::new()) else {
        return Rendered {
            human: format!("cannot read `{}`\n", path.display()),
            json: Vec::new(),
            errors: 1,
            warnings: 0,
        };
    };
    render_diag(error.diagnostic(Span::new(file, 0, 0)), &map, render)
}

/// An error placed at the start of the root file of an analysis.
pub(crate) fn at_root(
    analysis: &Analysis,
    diag: impl FnOnce(Span) -> Diag,
    render: RenderOptions,
) -> Rendered {
    render_diag(
        diag(Span::new(analysis.root_file, 0, 0)),
        &analysis.sources,
        render,
    )
}
