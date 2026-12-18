//! The code samples of each syntax explanation behave as they say.

use std::fs;
use std::path::Path;

use mote_base::{FileId, Limits};
use mote_syntax::parse_file;

/// The sample under `header`: its lines indented by eight spaces.
fn sample(page: &str, header: &str) -> String {
    page.lines()
        .skip_while(|line| *line != header)
        .skip(1)
        .take_while(|line| line.is_empty() || line.starts_with(' '))
        .filter_map(|line| line.strip_prefix("        "))
        .map(|line| format!("{line}\n"))
        .collect()
}

fn codes(text: &str) -> Vec<&'static str> {
    let parsed = parse_file(text, FileId::from_u32(0), &Limits::default(), None).unwrap();
    parsed.diags.iter().map(|d| d.code.as_str()).collect()
}

#[test]
fn wrong_samples_report_and_right_samples_do_not() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/errors");
    let mut checked = 0;
    for entry in fs::read_dir(folder).expect("explanations") {
        let path = entry.expect("an explanation").path();
        let code = path.file_stem().and_then(|s| s.to_str()).expect("a name");
        if !["E0", "W0", "E9013"].iter().any(|p| code.starts_with(p)) {
            continue;
        }
        let page = fs::read_to_string(&path)
            .expect("UTF-8")
            .replace("\r\n", "\n");
        let wrong = sample(&page, "WRONG");
        if !wrong.is_empty() {
            let found = codes(&wrong);
            assert!(found.contains(&code), "{code} WRONG reported {found:?}");
        }
        let right = sample(&page, "RIGHT");
        assert!(
            codes(&right).is_empty(),
            "{code} RIGHT reported {:?}",
            codes(&right)
        );
        checked += 1;
    }
    assert!(checked >= 47, "only {checked} explanations");
}
