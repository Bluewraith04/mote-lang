//! The report of an internal error, seen from outside the process.

use std::process::Command;

use mote_base::{ice, ice_context, install_ice_hook};

const CHILD: &str = "MOTE_BASE_ICE_CHILD";

#[test]
fn report_and_exit_status() {
    if std::env::var_os(CHILD).is_some() {
        install_ice_hook("1.2.3", "test-target");
        let _outer = ice_context("check", "body", "fn#1".to_string());
        let _inner = ice_context("check", "type_of", "expr#2".to_string());
        mote_base::ice::ice_source("main.mote".to_string(), "fn main() {}".into());
        ice!("forced {}", 7);
    }
    let directory = std::env::temp_dir().join(format!("mote-ice-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["report_and_exit_status", "--exact", "--nocapture"])
        .env(CHILD, "1")
        .env("MOTE_ICE_DUMP", "1")
        .env_remove("MOTE_BACKTRACE")
        .current_dir(&directory)
        .output()
        .unwrap();
    let shown = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{shown}");
    let expected = "internal compiler error[E9000]: forced 7\n\
                    compiler: 1.2.3\n\
                    target: test-target\n\
                    phase: check\n\
                    queries:\n  type_of(expr#2)\n  body(fn#1)\n\
                    note: this is a bug in the compiler; please report it with this output\n";
    assert!(shown.starts_with(expected), "{shown}");
    let bundles = directory.join("target").join("ice");
    let bundle = std::fs::read_dir(bundles).unwrap().next().unwrap().unwrap();
    assert!(bundle.path().join("command.txt").exists());
    assert!(bundle.path().join("0-main.mote").exists());
    std::fs::remove_dir_all(&directory).unwrap();
}
