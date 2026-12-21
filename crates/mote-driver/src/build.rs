//! `mote build`: compiles a package into an executable file.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use mote_base::{Code, Diag, Span, Target};
use mote_codegen_cranelift::{
    BuildTarget, ObjectFormat, compile_object, host_target, runtime_object,
};
use mote_ld::{Flavor, Input, Plan, link};

use crate::pipeline::{ENTRY, load, lower, place, render_one, unreadable};

/// The exit status of a build that did not make a file.
const FAILED: u8 = 1;

/// The exit status of a command line that is not understood.
const USAGE: u8 = 3;

const USAGE_TEXT: &str = "usage: mote build <file.mote> [-o <output>]";

pub fn command(args: &[String]) -> ExitCode {
    let (root, output) = match parse(args) {
        Ok(parsed) => parsed,
        Err(message) => {
            eprintln!("{message}\n{USAGE_TEXT}");
            return ExitCode::from(USAGE);
        }
    };
    let Some(host) = host_target() else {
        eprint!(
            "{}",
            unreadable(
                &root,
                Code::E7005,
                "programs are not built on this machine",
                "a program is built for the targets the compiler has a back end for",
                "build the program on x86_64 Windows or x86_64 Linux",
            )
        );
        return ExitCode::from(FAILED);
    };
    match build(&root, host, output.as_deref()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(rendered) => {
            eprint!("{rendered}");
            ExitCode::from(FAILED)
        }
    }
}

/// The source file and the output path the command line names.
fn parse(args: &[String]) -> Result<(PathBuf, Option<PathBuf>), String> {
    let mut root = None;
    let mut output = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == "-o" {
            let Some(path) = args.next() else {
                return Err("`-o` needs a path".to_string());
            };
            if output.replace(PathBuf::from(path)).is_some() {
                return Err("`-o` is given twice".to_string());
            }
        } else if arg.starts_with('-') {
            return Err(format!("`{arg}` is not an option of `mote build`"));
        } else if root.replace(PathBuf::from(arg)).is_some() {
            return Err("`mote build` takes one source file".to_string());
        }
    }
    let root = root.ok_or("`mote build` needs a source file")?;
    Ok((root, output))
}

/// Compiles the package whose root module is `root` for `host` and writes its
/// program.
fn build(root: &Path, host: Target, output: Option<&Path>) -> Result<(), String> {
    let (db, root_file) = load(root)?;
    let at = Span::new(root_file, 0, 0);
    let target = BuildTarget::of(host).map_err(|e| render_one(e.diag(at), &db_sources(&db)))?;
    let (module, sources) = db
        .run(|cx| lower(cx, host, at))
        .map_err(|_| "the build was cancelled\n".to_string())??;
    let render_codegen = |errors: Vec<mote_codegen_cranelift::CodegenError>| {
        errors
            .iter()
            .map(|e| render_one(e.diag(at), &sources))
            .collect::<String>()
    };
    let program =
        compile_object(&module, &target, &|loc| place(&sources, loc)).map_err(render_codegen)?;
    let runtime = runtime_object(&target, ENTRY).map_err(|e| render_codegen(vec![e]))?;

    let (flavor, extension) = match target.format {
        ObjectFormat::Coff => (Flavor::Pe, "exe"),
        ObjectFormat::Elf => (Flavor::Elf, ""),
    };
    let plan = Plan {
        flavor,
        entry: target.entry().to_string(),
        inputs: vec![
            Input {
                name: "runtime".to_string(),
                bytes: runtime,
            },
            Input {
                name: "program".to_string(),
                bytes: program,
            },
        ],
    };
    let image = link(&plan).map_err(|e| render_one(e.diag(at), &sources))?;

    let output = output.map_or_else(
        || {
            let stem = root.file_stem().unwrap_or_default();
            Path::new(stem).with_extension(extension)
        },
        Path::to_path_buf,
    );
    write_image(&output, &image)
        .map_err(|e| render_one(write_error(&output, &e.to_string(), at), &sources))
}

/// The sources of a database that has only its files.
fn db_sources(db: &mote_db::Db) -> mote_db::syntax::Sources {
    db.run(|cx| cx.sources())
        .unwrap_or_else(|_| mote_base::ice!("the sources are read without a query running"))
}

/// Writes the file next to its place and moves it there, so a failed write
/// leaves no half file.
fn write_image(output: &Path, image: &[u8]) -> std::io::Result<()> {
    let mut temporary = output.as_os_str().to_owned();
    temporary.push(".tmp");
    let temporary = PathBuf::from(temporary);
    fs::write(&temporary, image)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&temporary, fs::Permissions::from_mode(0o755))?;
    }
    fs::rename(&temporary, output).inspect_err(|_| {
        let _ = fs::remove_file(&temporary);
    })
}

fn write_error(output: &Path, message: &str, at: Span) -> Diag {
    Diag::error(
        Code::E8013,
        format!("cannot write `{}`: {message}", output.display()),
    )
    .primary(at, "the program is written from here")
    .rule("the output of a build is a file the compiler can write")
    .help("check that the folder exists and can be written")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn programs() -> PathBuf {
        [env!("CARGO_MANIFEST_DIR"), "tests", "programs"]
            .iter()
            .collect()
    }

    /// Builds the program `name` for `target` and gives the file.
    fn image(name: &str, target: Target) -> Vec<u8> {
        let folder = std::env::temp_dir().join(format!("mote-build-test-{}", std::process::id()));
        fs::create_dir_all(&folder).unwrap();
        let output = folder.join(format!("{name}-{}", target.spec().triple));
        let root = programs().join(name).join("main.mote");
        build(&root, target, Some(&output)).unwrap_or_else(|e| panic!("{e}"));
        let bytes = fs::read(&output).unwrap();
        let _ = fs::remove_file(&output);
        bytes
    }

    #[test]
    fn linux_images_are_static_elf_executables_with_the_entry_in_the_code() {
        for target in [Target::X86_64LinuxMusl, Target::X86_64LinuxGnu] {
            for name in ["hello", "structs", "fault_shift"] {
                let bytes = image(name, target);
                assert_eq!(&bytes[..4], b"\x7fELF", "{name}");
                assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 2, "executable");
                assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62, "x86_64");
                let entry = u64::from_le_bytes(bytes[24..32].try_into().unwrap());
                let count = usize::from(u16::from_le_bytes([bytes[56], bytes[57]]));
                let holds_entry = (0..count).any(|i| {
                    let at = 64 + 56 * i;
                    let word = |o: usize| {
                        u64::from_le_bytes(bytes[at + o..at + o + 8].try_into().unwrap())
                    };
                    let flags = u32::from_le_bytes(bytes[at + 4..at + 8].try_into().unwrap());
                    flags & 1 != 0 && word(16) <= entry && entry < word(16) + word(40)
                });
                assert!(holds_entry, "{name}: the entry is outside the code");
                assert_eq!(bytes, image(name, target), "{name}: not deterministic");
            }
        }
    }

    #[test]
    fn windows_images_are_pe_executables() {
        let bytes = image("hello", Target::X86_64WindowsMsvc);
        assert_eq!(&bytes[..2], b"MZ");
        assert_eq!(&bytes[0x40..0x44], b"PE\0\0");
        assert_eq!(bytes, image("hello", Target::X86_64WindowsMsvc));
    }

    #[test]
    fn a_target_without_a_back_end_is_refused_with_e7005() {
        let root = programs().join("hello").join("main.mote");
        let error = build(&root, Target::Aarch64LinuxGnu, None).unwrap_err();
        assert!(error.starts_with("error[E7005]"), "{error}");
    }
}
