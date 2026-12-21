//! Compiles IR written as text into object files.

use mote_base::Target;
use mote_codegen_cranelift::{
    BuildTarget, CodegenError, ObjectFormat, compile_object, runtime_object,
};
use mote_ir::text::parse_module;

const MAIN: &str = "func @pkg.main() -> () level=L2 ptr=64 abi {\nb0():\n  ret\n}\n";

fn contains(haystack: &[u8], needle: &str) -> bool {
    haystack
        .windows(needle.len())
        .any(|window| window == needle.as_bytes())
}

fn object(target: Target) -> Vec<u8> {
    let module = parse_module(MAIN).expect("the module parses");
    let target = BuildTarget::of(target).expect("the target has a back end");
    compile_object(&module, &target, &|loc| loc.offset.to_string()).expect("the module compiles")
}

#[test]
fn the_formats_follow_the_target() {
    let windows = BuildTarget::of(Target::X86_64WindowsMsvc).unwrap();
    assert_eq!(windows.format, ObjectFormat::Coff);
    assert_eq!(windows.entry(), "mote_start");
    for target in [Target::X86_64LinuxGnu, Target::X86_64LinuxMusl] {
        let linux = BuildTarget::of(target).unwrap();
        assert_eq!(linux.format, ObjectFormat::Elf);
        assert_eq!(linux.entry(), "_start");
    }
}

#[test]
fn a_target_without_a_back_end_is_refused() {
    for target in [
        Target::Aarch64LinuxGnu,
        Target::Aarch64WindowsMsvc,
        Target::X86_64Macos,
        Target::Wasm32Wasi,
    ] {
        let error = BuildTarget::of(target).expect_err("no back end");
        assert!(matches!(error, CodegenError::Unsupported { .. }), "{error}");
    }
}

#[test]
fn the_object_names_a_function_by_its_symbol() {
    for target in [Target::X86_64WindowsMsvc, Target::X86_64LinuxMusl] {
        let bytes = object(target);
        assert!(contains(&bytes, "_M1N23pkg4main"), "{target:?}");
        assert!(!contains(&bytes, "pkg.main"), "{target:?}");
    }
}

#[test]
fn the_runtime_object_starts_the_program() {
    for (target, entry) in [
        (Target::X86_64WindowsMsvc, "mote_start"),
        (Target::X86_64LinuxMusl, "_start"),
    ] {
        let target = BuildTarget::of(target).unwrap();
        let bytes = runtime_object(&target, "pkg.main").expect("the runtime compiles");
        for name in [entry, "mote_sys_write", "mote_fault", "_M1N23pkg4main"] {
            assert!(contains(&bytes, name), "{name}");
        }
    }
}

#[test]
fn equal_input_gives_equal_bytes() {
    for target in [Target::X86_64WindowsMsvc, Target::X86_64LinuxMusl] {
        assert_eq!(object(target), object(target), "{target:?}");
        let built = BuildTarget::of(target).unwrap();
        assert_eq!(
            runtime_object(&built, "pkg.main").unwrap(),
            runtime_object(&built, "pkg.main").unwrap()
        );
    }
}

#[test]
fn a_path_of_36_members_has_no_symbol() {
    let name = vec!["a"; 36].join(".");
    let text = format!("func @{name}() -> () level=L2 ptr=64 abi {{\nb0():\n  ret\n}}\n");
    let module = parse_module(&text).expect("the module parses");
    let target = BuildTarget::of(Target::X86_64LinuxMusl).unwrap();
    let errors = compile_object(&module, &target, &|_| String::new()).expect_err("no symbol");
    assert!(matches!(errors[0], CodegenError::Symbol(_)), "{errors:?}");
}

#[test]
fn a_function_for_another_pointer_width_is_refused() {
    let text = "func @pkg.main() -> () level=L2 ptr=32 abi {\nb0():\n  ret\n}\n";
    let module = parse_module(text).expect("the module parses");
    let target = BuildTarget::of(Target::X86_64LinuxMusl).unwrap();
    let errors = compile_object(&module, &target, &|_| String::new()).expect_err("32 bit");
    assert!(
        matches!(errors[0], CodegenError::Target { .. }),
        "{errors:?}"
    );
}
