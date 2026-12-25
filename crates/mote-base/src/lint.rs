//! Lint levels and groups.

use crate::hash::FxHashMap;

use crate::registry::{Code, CodeInfo, REGISTRY};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    Allow,
    Warn,
    Deny,
    Forbid,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LintGroup {
    Style,
    Perf,
    Correctness,
    Suspicious,
    Pedantic,
}

impl LintGroup {
    fn name(self) -> &'static str {
        match self {
            LintGroup::Style => "style",
            LintGroup::Perf => "perf",
            LintGroup::Correctness => "correctness",
            LintGroup::Suspicious => "suspicious",
            LintGroup::Pedantic => "pedantic",
        }
    }
}

const GROUPS: [&str; 6] = [
    "all",
    "style",
    "perf",
    "correctness",
    "suspicious",
    "pedantic",
];

/// An unknown lint or group name, with the closest known names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnknownLint {
    pub name: String,
    pub close: Vec<&'static str>,
}

/// The codes a lint or group name stands for. `all` leaves out `pedantic`.
pub fn expand(name: &str) -> Result<Vec<Code>, UnknownLint> {
    let found: Vec<Code> = REGISTRY
        .iter()
        .filter(|info| {
            info.lint.is_some_and(|lint| {
                lint.name == name
                    || lint.group.name() == name
                    || (name == "all" && lint.group != LintGroup::Pedantic)
            })
        })
        .map(|info| info.code)
        .collect();
    if found.is_empty() && !GROUPS.contains(&name) {
        return Err(UnknownLint {
            name: name.to_string(),
            close: closest(name),
        });
    }
    Ok(found)
}

fn closest(name: &str) -> Vec<&'static str> {
    let lints = REGISTRY.iter().filter_map(|info| Some(info.lint?.name));
    let mut ranked: Vec<(usize, &str)> = lints
        .chain(GROUPS)
        .map(|known| (distance(name, known), known))
        .filter(|&(distance, _)| distance <= name.len().max(3) / 3)
        .collect();
    ranked.sort();
    ranked.into_iter().take(3).map(|(_, known)| known).collect()
}

/// Levenshtein distance.
fn distance(a: &str, b: &str) -> usize {
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.bytes().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, y) in b.bytes().enumerate() {
            let next = (diagonal + usize::from(x != y))
                .min(row[j] + 1)
                .min(row[j + 1] + 1);
            diagonal = std::mem::replace(&mut row[j + 1], next);
        }
    }
    row[b.len()]
}

/// Level settings: attributes over the manifest over the command line.
#[derive(Clone, Debug, Default)]
pub struct LintLevels {
    attributes: Vec<(Code, Level)>,
    manifest: FxHashMap<Code, Level>,
    command_line: FxHashMap<Code, Level>,
}

impl LintLevels {
    pub fn set_manifest(&mut self, name: &str, level: Level) -> Result<(), UnknownLint> {
        for code in expand(name)? {
            self.manifest.insert(code, level);
        }
        Ok(())
    }

    pub fn set_command_line(&mut self, name: &str, level: Level) -> Result<(), UnknownLint> {
        for code in expand(name)? {
            self.command_line.insert(code, level);
        }
        Ok(())
    }

    /// Enters an attribute's scope; pass the returned mark to `pop`.
    pub fn push(&mut self, name: &str, level: Level) -> Result<usize, UnknownLint> {
        let codes = expand(name)?;
        let mark = self.attributes.len();
        self.attributes
            .extend(codes.into_iter().map(|code| (code, level)));
        Ok(mark)
    }

    pub fn pop(&mut self, mark: usize) {
        self.attributes.truncate(mark);
    }

    /// Whether an inner attribute may still lower this lint.
    pub fn can_lower(&self, code: Code) -> bool {
        self.resolve(code) != Some(Level::Forbid)
    }

    /// The level in force, or `None` for a code that is not a lint.
    pub fn resolve(&self, code: Code) -> Option<Level> {
        let default = CodeInfo::lookup(code.as_str())?.lint?.level;
        let scoped = || self.attributes.iter().filter(|(known, _)| *known == code);
        if scoped().any(|&(_, level)| level == Level::Forbid) {
            return Some(Level::Forbid);
        }
        let outer = self.manifest.get(&code).or(self.command_line.get(&code));
        if outer == Some(&Level::Forbid) {
            return Some(Level::Forbid);
        }
        let inner = scoped().next_back().map(|(_, level)| level);
        Some(*inner.or(outer).unwrap_or(&default))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn innermost_setting_wins_except_over_forbid() {
        let mut levels = LintLevels::default();
        let code = Code::W1002;
        assert_eq!(levels.resolve(code), Some(Level::Warn));
        levels
            .set_command_line("unused-import", Level::Deny)
            .unwrap();
        levels.set_manifest("style", Level::Allow).unwrap();
        assert_eq!(levels.resolve(code), Some(Level::Allow));
        let mark = levels.push("unused-import", Level::Forbid).unwrap();
        levels.push("unused-import", Level::Allow).unwrap();
        assert!(!levels.can_lower(code));
        levels.pop(mark);
        assert_eq!(levels.resolve(code), Some(Level::Allow));
        assert_eq!(levels.resolve(Code::E0001), None);
    }

    #[test]
    fn groups_and_unknown_names() {
        assert!(expand("all").unwrap().contains(&Code::W1002));
        assert!(!expand("all").unwrap().contains(&Code::W1003));
        assert!(expand("pedantic").unwrap().contains(&Code::W1003));
        let error = expand("unused-imprt").unwrap_err();
        assert_eq!(error.close, ["unused-import"]);
    }
}
