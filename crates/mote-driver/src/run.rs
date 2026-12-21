//! `mote run`: compiles a package into memory and runs its `main`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use mote_base::{
    BytePos, Code, Diag, DiagSink, FileId, LintLevels, NormPath, RenderOptions, Report, SourceMap,
    SourceProvider, Span, Target, render_human,
};
use mote_codegen_cranelift::{compile, host_target};
use mote_db::syntax::Sources;
use mote_db::{Cx, Db, DbOptions, Durability, Root};
use mote_ir::lower::qualified_name;
use mote_ir::{Loc, Module};
use mote_legalize::{LegalizedIr, legalized_ir};
use mote_types::ty::DefKind;
use mote_types::{PackageSources, def_map, set_package};

/// The name of the function a program starts in.
const ENTRY: &str = "pkg.main";

/// The exit status of a run that did not start the program.
const FAILED: u8 = 1;

pub fn command(args: &[String]) -> ExitCode {
    let [path] = args else {
        eprintln!("usage: mote run <file.mote>");
        return ExitCode::from(3);
    };
    match run(Path::new(path)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(rendered) => {
            eprint!("{rendered}");
            ExitCode::from(FAILED)
        }
    }
}

/// Compiles the package whose root module is `root` and runs it.
fn run(root: &Path) -> Result<(), String> {
    let Some(target) = host_target() else {
        return Err(unreadable(
            root,
            Code::E7005,
            "the JIT does not run on this machine",
            "the JIT runs programs for the host target only",
            "build the program for a target the JIT runs",
        ));
    };
    let (db, root_file) = load(root)?;
    let at = Span::new(root_file, 0, 0);
    let (module, sources) = db
        .run(|cx| lower(cx, target, at))
        .map_err(|_| "the run was cancelled\n".to_string())??;
    let program = compile(&module, &|loc| place(&sources, loc)).map_err(|errors| {
        errors
            .iter()
            .map(|e| render_one(e.diag(at), &sources))
            .collect::<String>()
    })?;
    program.run(ENTRY).map_err(|error| format!("{error}\n"))
}

/// A database holding the files of the package, and the id of the root file.
fn load(root: &Path) -> Result<(Db, FileId), String> {
    let folder = root.parent().unwrap_or(Path::new("."));
    let mut paths = Vec::new();
    collect(folder, &mut paths).map_err(|e| unreadable_file(folder, &e.to_string()))?;
    if !paths.iter().any(|p| p == root) {
        paths.push(root.to_path_buf());
    }
    paths.sort();
    let mut db = Db::new(DbOptions::from_env());
    let mut files = Vec::new();
    let mut root_file = None;
    for path in &paths {
        let name =
            NormPath::from_path(path).map_err(|e| unreadable_file(path, &format!("{e:?}")))?;
        let bytes = fs::read(path).map_err(|e| unreadable_file(path, &e.to_string()))?;
        let mut map = SourceMap::new();
        // The map checks that the bytes are text the compiler takes.
        let text = match map.add_bytes(name.clone(), bytes) {
            Ok(file) => map.text(file),
            Err(error) => return Err(unreadable_load(path, &error)),
        };
        let file = db.write(|w| {
            let file = w.file_id(name);
            w.set_file_text(file, Arc::clone(&text), Durability::Low);
            file
        });
        if path == root {
            root_file = Some(file);
        }
        files.push(file);
    }
    let Some(root_file) = root_file else {
        return Err(unreadable_file(root, "the root file is missing"));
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
    });
    Ok((db, root_file))
}

/// Every `.mote` file under a folder.
fn collect(folder: &Path, found: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(folder)? {
        let path = entry?.path();
        if path.is_dir() {
            collect(&path, found)?;
        } else if path.extension().is_some_and(|e| e == "mote") {
            found.push(path);
        }
    }
    Ok(())
}

/// Checks the package and lowers every function to the form the code
/// generator takes.
fn lower(cx: &Cx<'_>, target: Target, at: Span) -> Result<(Module, Sources), String> {
    let levels = LintLevels::default();
    let sources = cx.sources();
    let report = mote_types::check(cx, levels.clone(), false);
    if report.errors > 0 {
        return Err(render(&report, &sources));
    }
    let map = def_map(cx, ());
    let defs: Vec<_> = map
        .defs
        .iter()
        .filter(|d| d.kind == DefKind::Function)
        .map(|d| d.def)
        .collect();
    let roots: Vec<Root> = defs
        .iter()
        .map(|&def| Root::new::<LegalizedIr>((def, target)))
        .collect();
    let report = cx.all_diagnostics(&roots, levels, false);
    if report.errors > 0 {
        return Err(render(&report, &sources));
    }
    let mut module = Module::default();
    for &def in &defs {
        match legalized_ir(cx, (def, target)).0.clone() {
            Some(function) => module.insert(function),
            None => mote_base::ice!("`{}` has no IR and no error", qualified_name(&map, def)),
        }
    }
    let main_problem = match module.get(ENTRY) {
        None => Some("the program has no `main` function"),
        Some(main) if !main.sig.params.is_empty() || !main.sig.rets.is_empty() => {
            Some("`main` takes no parameters and gives no value")
        }
        Some(_) => None,
    };
    match main_problem {
        Some(problem) => Err(render_one(
            Diag::error(Code::E5101, problem)
                .primary(at, "the program starts at the root module")
                .rule("a program starts at `fn main()` in its root module")
                .help("write `fn main() {}` in the root module"),
            &sources,
        )),
        None => Ok((module, sources)),
    }
}

/// `file:line:column` of a place in the source.
fn place(sources: &Sources, loc: Loc) -> String {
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

fn render(report: &Report, sources: &Sources) -> String {
    render_human(report, sources, RenderOptions::default())
}

/// One diagnostic as text.
fn render_one(diag: Diag, sources: &dyn SourceProvider) -> String {
    let mut sink = DiagSink::new();
    diag.emit(&mut sink);
    let report = sink.finish(sources, usize::MAX, false);
    render_human(&report, sources, RenderOptions::default())
}

/// An error about a file that is not in the database, placed at the start of
/// an empty stand-in for the file.
fn unreadable(path: &Path, code: Code, message: &str, rule: &str, help: &str) -> String {
    let mut map = SourceMap::new();
    let name = NormPath::new(&path.to_string_lossy());
    let Ok(file) = map.add_file(name, String::new()) else {
        return format!("error[{}]: {message}\n", code.as_str());
    };
    let diag = Diag::error(code, message)
        .primary(Span::new(file, 0, 0), "this file is not read")
        .rule(rule)
        .help(help);
    render_one(diag, &map)
}

fn unreadable_file(path: &Path, message: &str) -> String {
    unreadable(
        path,
        Code::E8012,
        &format!("cannot read source file: {message}"),
        "every source file of a module must be readable",
        "check that the file exists and its permissions allow reading",
    )
}

fn unreadable_load(path: &Path, error: &mote_base::LoadError) -> String {
    let mut map = SourceMap::new();
    let name = NormPath::new(&path.to_string_lossy());
    let Ok(file) = map.add_file(name, String::new()) else {
        return format!("cannot read `{}`\n", path.display());
    };
    render_one(error.diagnostic(Span::new(file, 0, 0)), &map)
}
