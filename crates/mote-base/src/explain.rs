//! Long-form text of a code, built into the binary.

use crate::registry::{Code, CodeInfo, EXPLAIN, REGISTRY, Status};

/// The text of `docs/errors/<code>.txt`, if the code has one.
pub fn explain(code: &str) -> Option<&'static str> {
    let code = CodeInfo::lookup(code)?.code;
    let index = EXPLAIN.binary_search_by_key(&code, |&(known, _)| known);
    Some(EXPLAIN[index.ok()?].1)
}

/// Active codes and titles, sorted by code.
pub fn explain_list() -> Vec<(Code, &'static str)> {
    REGISTRY
        .iter()
        .filter(|info| info.status == Status::Active)
        .map(|info| (info.code, info.title))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_text_opens_with_the_registry_title() {
        const SECTIONS: [&str; 7] = [
            "TITLE", "RULE", "WHY", "WRONG", "RIGHT", "FIXES", "SEE ALSO",
        ];
        for &(code, text) in EXPLAIN {
            let headers: Vec<&str> = text
                .lines()
                .filter(|line| SECTIONS.contains(line))
                .collect();
            assert_eq!(headers, SECTIONS, "{code:?}");
            assert_eq!(text.lines().nth(1).map(str::trim), Some(code.info().title));
            assert_eq!(explain(code.as_str()), Some(text));
        }
        assert!(explain_list().windows(2).all(|pair| pair[0].0 < pair[1].0));
    }
}
