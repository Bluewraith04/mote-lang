//! The IR of each corpus program at every level, against a stored copy.
//!
//! `BLESS=1 cargo test -p mote-legalize --test golden` rewrites the copies.

mod support;

use std::fs;
use std::path::PathBuf;

use mote_base::Target;
use mote_ir::text::{parse_module, print_module};
use support::{At, Package};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests")
}

fn render(package: &Package) -> String {
    let mut text = String::new();
    let sections = [
        (At::L0, Target::X86_64LinuxGnu),
        (At::L1, Target::X86_64LinuxGnu),
        (At::L2, Target::X86_64LinuxGnu),
        (At::L2, Target::Wasm32Freestanding),
    ];
    for (at, target) in sections {
        let module = package.module(at, target);
        assert_eq!(module.verify(), vec![], "{at:?} on {target:?}");
        let printed = print_module(&module);
        let parsed = parse_module(&printed).expect("the printed IR parses");
        assert_eq!(print_module(&parsed), printed, "{at:?} round trip");
        assert_eq!(parsed, module, "{at:?} parsed module");
        text.push_str(&format!("; {at:?} on {target:?}\n{printed}\n"));
    }
    text
}

#[test]
fn corpus_matches_stored_ir() {
    let bless = std::env::var_os("BLESS").is_some();
    let mut names: Vec<String> = fs::read_dir(root().join("corpus"))
        .expect("the corpus")
        .map(|e| {
            let path = e.expect("an entry").path();
            path.file_stem()
                .expect("a name")
                .to_string_lossy()
                .to_string()
        })
        .collect();
    names.sort();
    assert!(names.len() >= 6);
    let mut stale = Vec::new();
    for name in names {
        let source =
            fs::read_to_string(root().join(format!("corpus/{name}.mote"))).expect("source");
        let package = Package::new(&source);
        assert_eq!(package.errors(), Vec::<String>::new(), "{name}");
        assert_eq!(
            package.codes(Target::X86_64LinuxGnu),
            Vec::<String>::new(),
            "{name}"
        );
        let actual = render(&package);
        let path = root().join(format!("golden/{name}.moteir"));
        if bless {
            fs::create_dir_all(path.parent().expect("a directory")).expect("directory");
            fs::write(&path, &actual).expect("write");
            continue;
        }
        let expected = fs::read_to_string(&path).unwrap_or_default();
        if expected.replace("\r\n", "\n") != actual {
            stale.push(name);
        }
    }
    assert_eq!(
        stale,
        Vec::<String>::new(),
        "stored IR differs; run with BLESS=1"
    );
}
