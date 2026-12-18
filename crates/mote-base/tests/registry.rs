//! The checks the build applies to the registry.

#[allow(dead_code)]
#[path = "../build/parse.rs"]
mod parse;

use parse::parse;

const GOOD: &str = "E0001 | error | syntax | a | active | - | - | - | -";

fn rejected(line: &str) -> String {
    parse(&format!("{GOOD}\n{line}\n")).unwrap_err()
}

#[test]
fn bad_lines_are_named() {
    assert_eq!(parse(GOOD).unwrap().len(), 1);
    for (line, reason) in [
        (
            "E0002 | error | syntax | a | active | -",
            "expected 9 fields",
        ),
        (GOOD, "duplicate code"),
        (
            "E0500 | error | syntax | a | active | - | - | - | -",
            "reserved blocks",
        ),
        (
            "E1001 | error | syntax | a | active | - | - | - | -",
            "area names",
        ),
        (
            "W0001 | error | syntax | a | active | - | - | - | -",
            "severity warning",
        ),
        (
            "W0001 | warning | syntax | a | gone | - | - | - | -",
            "unknown status",
        ),
        (
            "W0001 | warning | syntax | a | active | - | x-y | style | -",
            "group or level",
        ),
    ] {
        let message = rejected(line);
        assert!(message.starts_with("line 2: "), "{message}");
        assert!(message.contains(reason), "{message}");
    }
}
