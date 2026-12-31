//! The code samples of each explanation behave as they say.
//!
//! A sample is the lines of a section indented by eight spaces. In a sample
//! of a package, `// file: name.mote` starts another file.

mod support;

use std::fs;
use std::path::Path;

/// The files of the sample under `header`.
fn sample(page: &str, header: &str) -> Vec<(String, String)> {
    let lines = page
        .lines()
        .skip_while(|line| *line != header)
        .skip(1)
        .take_while(|line| line.is_empty() || line.starts_with(' '))
        .filter_map(|line| line.strip_prefix("        "));
    let mut files = vec![("main.mote".to_string(), String::new())];
    for line in lines {
        match line.strip_prefix("// file: ") {
            Some(name) => files.push((name.to_string(), String::new())),
            None => {
                let text = &mut files.last_mut().expect("a file").1;
                text.push_str(line);
                text.push('\n');
            }
        }
    }
    files
}

const LOWERED: [&str; 4] = ["E3021", "E4015", "E4206", "E4207"];

fn codes(files: &[(String, String)]) -> Vec<String> {
    let found = support::check(files);
    found.into_iter().map(|(_, _, code)| code).collect()
}

/// The codes this crate reports have the prefixes of names, types and traits.
fn is_ours(code: &str) -> bool {
    ["E1", "E2", "E3", "E4", "W1", "W2", "W3", "E8775"]
        .iter()
        .any(|prefix| code.starts_with(prefix))
}

#[test]
fn wrong_samples_report_and_right_samples_do_not() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/errors");
    let mut checked = 0;
    let mut failures = Vec::new();
    for entry in fs::read_dir(folder).expect("explanations") {
        let path = entry.expect("an explanation").path();
        let code = path.file_stem().and_then(|s| s.to_str()).expect("a name");
        // These are reported when a program is built, not when it is checked.
        if !is_ours(code) || LOWERED.contains(&code) {
            continue;
        }
        let page = fs::read_to_string(&path)
            .expect("UTF-8")
            .replace("\r\n", "\n");
        let wrong = sample(&page, "WRONG");
        let written = wrong.iter().any(|(_, text)| !text.is_empty());
        if written {
            let found = codes(&wrong);
            if !found.iter().any(|f| f == code) {
                failures.push(format!("{code} WRONG reported {found:?}"));
            }
        }
        let found = codes(&sample(&page, "RIGHT"));
        if !found.is_empty() {
            failures.push(format!("{code} RIGHT reported {found:?}"));
        }
        checked += 1;
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(checked >= 104, "only {checked} explanations");
}
