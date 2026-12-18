//! The diagnostic codes, generated from `docs/errors/REGISTRY.txt`.

use crate::diag::Severity;
use crate::lint::{Level, LintGroup};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Active,
    Deprecated,
    Retired,
}

#[derive(Clone, Copy, Debug)]
pub struct LintInfo {
    pub name: &'static str,
    pub group: LintGroup,
    pub level: Level,
}

/// One registry line.
#[derive(Debug)]
pub struct CodeInfo {
    pub code: Code,
    /// The code as written, such as `E0001`.
    pub name: &'static str,
    pub severity: Severity,
    pub area: &'static str,
    pub title: &'static str,
    pub status: Status,
    pub since: &'static str,
    pub lint: Option<LintInfo>,
}

impl CodeInfo {
    /// Finds a code by its text or its lint name.
    pub fn lookup(name: &str) -> Option<&'static CodeInfo> {
        REGISTRY
            .iter()
            .find(|info| info.name == name || info.lint.is_some_and(|lint| lint.name == name))
    }
}

impl Code {
    pub fn info(self) -> &'static CodeInfo {
        &REGISTRY[self as usize]
    }

    pub fn as_str(self) -> &'static str {
        self.info().name
    }
}

include!(concat!(env!("OUT_DIR"), "/registry.rs"));

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_is_indexed_by_code() {
        for (index, info) in REGISTRY.iter().enumerate() {
            assert_eq!(info.code as usize, index);
            assert_eq!(format!("{:?}", info.code), info.name);
        }
        let by_lint = CodeInfo::lookup("unused-import").unwrap();
        assert_eq!(by_lint.name, "W1002");
        assert!(CodeInfo::lookup("nothing").is_none());
    }
}
