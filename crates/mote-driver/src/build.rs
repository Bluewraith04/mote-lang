//! `mote build`: compiles a program into an executable file or a Wasm module.

use std::fs;
use std::path::{Path, PathBuf};

use mote_base::trace::span;
use mote_base::{Code, Diag, RenderOptions, Target};
use mote_codegen_cranelift::{
    BuildTarget, ObjectFormat, check_module, data_object, function_object, host_target,
    runtime_object,
};
use mote_ir::Module;
use mote_ld::{Flavor, Input, Plan, link};

use crate::args::CompileFlags;
use crate::cache::{Cache, KeyBuilder};
use crate::command::{FAILED, Prepared, prepare};
use crate::output::{Output, Rendered, json_string, render_diag};
use crate::pipeline::{Analysis, at_root, entry, place};
use mote_codegen_cranelift::Opt;

pub fn command(flags: &CompileFlags, out: &mut Output<'_>) -> u8 {
    let cache = Cache::open();
    let prepared = match prepare(flags, out, &cache, Opt::Speed, true) {
        Ok(prepared) => prepared,
        Err(status) => return status,
    };
    let result = if flags.target == Target::Wasm32Wasi {
        build_wasm(flags, &prepared)
    } else {
        build_native(flags, &prepared, &cache)
    };
    match result {
        Ok(artifact) => {
            for note in cache.take_notes() {
                out.detail(&note);
            }
            out.record(&format!(
                "{{\"schema\":\"mote-build/1\",\"artifact\":{},\"kind\":\"{}\",\
                 \"target\":\"{}\",\"profile\":\"{}\"}}",
                json_string(&artifact.path.to_string_lossy()),
                artifact.kind,
                flags.target.spec().triple,
                prepared.opt.name(),
            ));
            out.finish();
            0
        }
        Err(rendered) => {
            out.diagnostics(&rendered);
            out.finish();
            FAILED
        }
    }
}

struct Artifact {
    path: PathBuf,
    kind: &'static str,
}

/// The Wasm module of a program.
pub(crate) fn wasm_module(
    module: &Module,
    analysis: &Analysis,
    render: RenderOptions,
) -> Result<Vec<u8>, Rendered> {
    let _timer = span("pass", "Wasm code generation");
    mote_codegen_wasm::compile(module, entry(module), &|loc| place(&analysis.sources, loc)).map_err(
        |errors| {
            let mut all = Rendered::default();
            for error in errors {
                all.merge(at_root(analysis, |span| error.diag(span), render));
            }
            all
        },
    )
}

fn output_path(flags: &CompileFlags, extension: &str) -> PathBuf {
    flags.output.clone().unwrap_or_else(|| {
        let stem = flags.file.file_stem().unwrap_or_default();
        Path::new(stem).with_extension(extension)
    })
}

fn build_wasm(flags: &CompileFlags, prepared: &Prepared<'_>) -> Result<Artifact, Rendered> {
    let analysis = &prepared.analysis;
    let module = analysis.module.as_ref().expect("a module to build");
    let bytes = wasm_module(module, analysis, prepared.settings.render)?;
    let path = output_path(flags, "wasm");
    write_file(&path, &bytes, false).map_err(|e| write_error(prepared, &path, &e))?;
    Ok(Artifact {
        path,
        kind: "wasm-module",
    })
}

fn write_error(prepared: &Prepared<'_>, path: &Path, error: &std::io::Error) -> Rendered {
    let analysis = &prepared.analysis;
    render_diag(
        Diag::error(
            Code::E8013,
            format!("cannot write `{}`: {error}", path.display()),
        )
        .primary(
            mote_base::Span::new(analysis.root_file, 0, 0),
            "the program is written from here",
        )
        .rule("the output of a build is a file the compiler can write")
        .help("check that the folder exists and can be written"),
        &analysis.sources,
        prepared.settings.render,
    )
}

/// The objects of a program: the runtime, the data and one per function,
/// each read from the cache or made and kept there.
fn native_objects(
    module: &Module,
    target: &BuildTarget,
    prepared: &Prepared<'_>,
    cache: Option<&Cache>,
) -> Result<Vec<Input>, Vec<mote_codegen_cranelift::CodegenError>> {
    let timer = span("pass", "check module");
    let errors = check_module(module);
    if !errors.is_empty() {
        return Err(errors);
    }
    drop(timer);
    let triple = target.target.spec().triple;
    let opt = prepared.opt.name();
    let locate = |loc| place(&prepared.analysis.sources, loc);
    let cached = |kind: &str,
                  key: KeyBuilder,
                  make: &dyn Fn() -> Result<Vec<u8>, Vec<mote_codegen_cranelift::CodegenError>>|
     -> Result<Vec<u8>, Vec<mote_codegen_cranelift::CodegenError>> {
        let key = key.finish();
        if let Some(cache) = cache
            && let Some(bytes) = cache.get(kind, key)
        {
            return Ok(bytes);
        }
        let bytes = make()?;
        if let Some(cache) = cache {
            cache.put(kind, key, &bytes);
        }
        Ok(bytes)
    };

    let mut inputs = Vec::new();
    let timer = span("pass", "runtime object");
    let runtime = cached(
        "runtime",
        KeyBuilder::new("runtime")
            .text(triple)
            .text(opt)
            .text(entry(module)),
        &|| runtime_object(target, entry(module)).map_err(|e| vec![e]),
    )?;
    inputs.push(Input {
        name: "runtime".to_string(),
        bytes: runtime,
    });
    drop(timer);
    let timer = span("pass", "data object");
    let globals: Vec<_> = module.functions().iter().map(|f| &f.globals).collect();
    let data = cached(
        "data",
        KeyBuilder::new("data")
            .text(triple)
            .text(opt)
            .text(&format!("{globals:?}")),
        &|| data_object(module, target),
    )?;
    inputs.push(Input {
        name: "data".to_string(),
        bytes: data,
    });
    drop(timer);
    let _timer = span("pass", "function objects");
    for function in module.functions() {
        let mut key = KeyBuilder::new("function")
            .text(triple)
            .text(opt)
            .text(&format!("{function:?}"));
        for &loc in &function.locs {
            key = key.text(&locate(loc));
        }
        let bytes = cached("function", key, &|| {
            function_object(function, target, &locate)
        })?;
        inputs.push(Input {
            name: function.name.clone(),
            bytes,
        });
    }
    Ok(inputs)
}

fn build_native(
    flags: &CompileFlags,
    prepared: &Prepared<'_>,
    cache: &Cache,
) -> Result<Artifact, Rendered> {
    let analysis = &prepared.analysis;
    let render = prepared.settings.render;
    let module = analysis.module.as_ref().expect("a module to build");
    let host = host_target().filter(|&h| h == flags.target);
    let target = host
        .map(BuildTarget::of)
        .unwrap_or_else(|| BuildTarget::of(flags.target))
        .map_err(|e| at_root(analysis, |span| e.diag(span), render))?
        .with_opt(prepared.opt);
    let render_codegen = |errors: Vec<mote_codegen_cranelift::CodegenError>| {
        let mut all = Rendered::default();
        for error in errors {
            all.merge(at_root(analysis, |span| error.diag(span), render));
        }
        all
    };
    let inputs = native_objects(
        module,
        &target,
        prepared,
        flags.object_cache.then_some(cache),
    )
    .map_err(render_codegen)?;
    let (flavor, extension) = match target.format {
        ObjectFormat::Coff => (Flavor::Pe, "exe"),
        ObjectFormat::Elf => (Flavor::Elf, ""),
    };
    let plan = Plan {
        flavor,
        entry: target.entry().to_string(),
        inputs,
    };
    let timer = span("pass", "link");
    let image = link(&plan).map_err(|e| at_root(analysis, |span| e.diag(span), render))?;
    drop(timer);
    let path = output_path(flags, extension);
    write_file(&path, &image, true).map_err(|e| write_error(prepared, &path, &e))?;
    Ok(Artifact {
        path,
        kind: "executable",
    })
}

/// Writes the file next to its place and moves it there, so a failed write
/// leaves no half file.
fn write_file(output: &Path, image: &[u8], executable: bool) -> std::io::Result<()> {
    let _timer = span("pass", "write output");
    let mut temporary = output.as_os_str().to_owned();
    temporary.push(".tmp");
    let temporary = PathBuf::from(temporary);
    fs::write(&temporary, image)?;
    #[cfg(unix)]
    if executable {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&temporary, fs::Permissions::from_mode(0o755))?;
    }
    #[cfg(not(unix))]
    let _ = executable;
    fs::rename(&temporary, output).inspect_err(|_| {
        let _ = fs::remove_file(&temporary);
    })
}
