//! Generates the typed tree wrappers from `grammar.ungram`.

use std::fmt::Write;
use std::{env, fs, path::PathBuf};

/// `FnItem` is the node kind `FN_ITEM`.
fn kind_of(name: &str) -> String {
    let mut kind = String::new();
    for (index, c) in name.char_indices() {
        if c.is_uppercase() && index > 0 {
            kind.push('_');
        }
        kind.push(c.to_ascii_uppercase());
    }
    kind
}

/// Joins the continuation lines of each rule.
fn rules(grammar: &str) -> Vec<String> {
    let mut rules: Vec<String> = Vec::new();
    for line in grammar
        .lines()
        .filter(|l| !l.trim_start().starts_with("//"))
    {
        match rules.last_mut() {
            Some(rule) if line.starts_with(' ') => rule.push_str(line),
            _ if line.trim().is_empty() => {}
            _ => rules.push(line.to_string()),
        }
    }
    rules
}

fn accessor(out: &mut String, field: &str) {
    let (label, ty) = field
        .split_once(':')
        .unwrap_or_else(|| panic!("bad field {field}"));
    if let Some(token) = ty.strip_prefix('\'') {
        let token = token.trim_end_matches('\'');
        writeln!(
            out,
            "    pub fn {label}(&self) -> Option<SyntaxToken> {{ token(&self.0, SyntaxKind::{token}) }}"
        )
    } else if let Some(ty) = ty.strip_suffix('*') {
        writeln!(
            out,
            "    pub fn {label}(&self) -> impl Iterator<Item = {ty}> + use<> {{ children(&self.0) }}"
        )
    } else if let Some((ty, token)) = ty.split_once('@') {
        writeln!(
            out,
            "    pub fn {label}(&self) -> Option<{ty}> {{ child_after(&self.0, SyntaxKind::{token}) }}"
        )
    } else {
        let (ty, index) = ty.split_once('#').unwrap_or((ty, "0"));
        writeln!(
            out,
            "    pub fn {label}(&self) -> Option<{ty}> {{ children(&self.0).nth({index}) }}"
        )
    }
    .expect("writing to a string");
}

fn node(out: &mut String, name: &str, traits: &[&str], body: &str) {
    let kind = kind_of(name);
    writeln!(
        out,
        "#[derive(Clone, Debug, PartialEq)]
pub struct {name}(SyntaxNode);
impl AstNode for {name} {{
    fn can_cast(kind: SyntaxKind) -> bool {{ kind == SyntaxKind::{kind} }}
    fn cast(node: SyntaxNode) -> Option<Self> {{ Self::can_cast(node.kind()).then(|| {name}(node)) }}
    fn syntax(&self) -> &SyntaxNode {{ &self.0 }}
}}"
    )
    .expect("writing to a string");
    for name_of_trait in traits {
        writeln!(out, "impl {name_of_trait} for {name} {{}}").expect("writing to a string");
    }
    writeln!(out, "impl {name} {{").expect("writing to a string");
    for field in body.split_whitespace() {
        accessor(out, field);
    }
    out.push_str("}\n");
}

fn choice(out: &mut String, name: &str, body: &str) {
    let variants: Vec<&str> = body.split('|').map(str::trim).collect();
    writeln!(
        out,
        "#[derive(Clone, Debug, PartialEq)]\npub enum {name} {{"
    )
    .expect("string");
    for v in &variants {
        writeln!(out, "    {v}({v}),").expect("string");
    }
    let kinds: Vec<String> = variants
        .iter()
        .map(|v| format!("SyntaxKind::{}", kind_of(v)))
        .collect();
    writeln!(
        out,
        "}}
impl AstNode for {name} {{
    fn can_cast(kind: SyntaxKind) -> bool {{ matches!(kind, {}) }}
    fn cast(node: SyntaxNode) -> Option<Self> {{
        Some(match node.kind() {{",
        kinds.join(" | ")
    )
    .expect("string");
    for (v, kind) in variants.iter().zip(&kinds) {
        writeln!(out, "            {kind} => {name}::{v}({v}::cast(node)?),").expect("string");
    }
    writeln!(
        out,
        "            _ => return None,
        }})
    }}
    fn syntax(&self) -> &SyntaxNode {{
        match self {{"
    )
    .expect("string");
    for v in &variants {
        writeln!(out, "            {name}::{v}(node) => node.syntax(),").expect("string");
    }
    out.push_str("        }\n    }\n}\n");
}

fn main() {
    println!("cargo::rerun-if-changed=grammar.ungram");
    let grammar = fs::read_to_string("grammar.ungram").expect("grammar.ungram");
    let mut out = String::new();
    for rule in rules(&grammar) {
        let (head, body) = rule
            .split_once('=')
            .unwrap_or_else(|| panic!("bad rule {rule}"));
        let head = head.trim();
        if body.contains('|') {
            choice(&mut out, head, body);
        } else {
            let (name, traits) = head.split_once('(').unwrap_or((head, ""));
            let traits: Vec<&str> = traits.trim_end_matches(')').split_whitespace().collect();
            node(&mut out, name, &traits, body);
        }
    }
    let path = PathBuf::from(env::var_os("OUT_DIR").expect("OUT_DIR")).join("ast.rs");
    fs::write(path, out).expect("writing ast.rs");
}
