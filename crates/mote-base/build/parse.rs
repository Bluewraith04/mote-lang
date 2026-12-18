//! Reader and checks of `docs/errors/REGISTRY.txt`.

use std::collections::BTreeSet;

/// Code ranges an error may be allocated in.
const ERROR_BLOCKS: [(u32, u32); 11] = [
    (1, 299),
    (1000, 1299),
    (2000, 2599),
    (3000, 3299),
    (4000, 4299),
    (5000, 5199),
    (6000, 6199),
    (7000, 7399),
    (8000, 8789),
    (9000, 9019),
    (9020, 9119),
];

const AREAS: [&str; 10] = [
    "syntax", "names", "types", "generics", "memory", "effects", "comptime", "targets", "tooling",
    "internal",
];

#[derive(Debug, PartialEq, Eq)]
pub struct Row<'a> {
    pub code: &'a str,
    pub severity: &'a str,
    pub area: &'a str,
    pub title: &'a str,
    pub status: &'a str,
    pub since: &'a str,
    /// Name, group and default level.
    pub lint: Option<[&'a str; 3]>,
}

fn parse_line(line: &str) -> Result<Row<'_>, String> {
    let fields: Vec<&str> = line.split(" | ").collect();
    let &[
        code,
        severity,
        area,
        title,
        status,
        since,
        name,
        group,
        level,
    ] = fields.as_slice()
    else {
        return Err(format!("expected 9 fields, found {}", fields.len()));
    };
    let digits = code.get(1..).unwrap_or("");
    if digits.len() != 4 || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("\"{code}\" is not a code"));
    }
    let number: u32 = digits
        .parse()
        .map_err(|_| format!("\"{code}\" is not a code"))?;
    let expected = match code.as_bytes()[0] {
        b'E' => "error",
        b'W' => "warning",
        _ => return Err(format!("\"{code}\" is not a code")),
    };
    if severity != expected {
        return Err(format!("{code} must have severity {expected}"));
    }
    if area != AREAS[(number / 1000) as usize] {
        return Err(format!(
            "{code} must have area {}",
            AREAS[(number / 1000) as usize]
        ));
    }
    let reserved = ERROR_BLOCKS
        .iter()
        .any(|&(lo, hi)| (lo..=hi).contains(&number));
    if expected == "error" && !reserved {
        return Err(format!("{code} is outside the reserved blocks"));
    }
    if title.is_empty() || since.is_empty() {
        return Err(format!("{code} has an empty field"));
    }
    if !["active", "deprecated", "retired"].contains(&status) {
        return Err(format!("{code} has unknown status \"{status}\""));
    }
    let lint = match [name, group, level] {
        ["-", "-", "-"] => None,
        lint => {
            let groups = ["style", "perf", "correctness", "suspicious", "pedantic"];
            let kebab = name.bytes().all(|b| b.is_ascii_lowercase() || b == b'-');
            if expected != "warning" || !kebab || name == "-" {
                return Err(format!("{code} has an invalid lint name"));
            }
            if !groups.contains(&group) || !["allow", "warn", "deny"].contains(&level) {
                return Err(format!("{code} has an invalid lint group or level"));
            }
            Some(lint)
        }
    };
    Ok(Row {
        code,
        severity,
        area,
        title,
        status,
        since,
        lint,
    })
}

/// Rows sorted by code; an error names the line.
pub fn parse(text: &str) -> Result<Vec<Row<'_>>, String> {
    let mut rows = Vec::new();
    let mut codes = BTreeSet::new();
    let mut lints = BTreeSet::new();
    for (number, line) in text.lines().enumerate() {
        let at = |message: String| format!("line {}: {message}", number + 1);
        let row = parse_line(line).map_err(at)?;
        if !codes.insert(row.code) {
            return Err(at(format!("duplicate code {}", row.code)));
        }
        if let Some([name, ..]) = row.lint
            && !lints.insert(name)
        {
            return Err(at(format!("duplicate lint name {name}")));
        }
        rows.push(row);
    }
    rows.sort_by_key(|row| row.code);
    Ok(rows)
}
