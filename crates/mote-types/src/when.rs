//! `@when`: whether a part of the program exists in this build.

use mote_base::{Arch, Code, Diag, FileId, Os, Span, Target};
use mote_syntax::ast::{self, AstNode, HasBody};
use mote_syntax::{SyntaxKind, SyntaxNode, literals};

use crate::config::BuildConfig;
use crate::report::{attribute, error, first_token, node_span};

const KEYS: &str = "os, arch, abi, pointer_width, endian, cpu, target, feature, profile";

/// The name of an attribute.
pub(crate) fn attr_name(attr: &ast::Attr) -> String {
    attr.name()
        .and_then(|n| n.ident())
        .map(|t| t.text().to_string())
        .unwrap_or_default()
}

/// Whether `@derive` on an `extend` block asks for the rest of a trait.
fn takes_rest(node: &SyntaxNode, attr: &ast::Attr) -> bool {
    let block = ast::ExtendItem::cast(node.clone());
    block.is_none_or(|b| b.trait_type().is_some() && attr.args().next().is_none())
}

/// Whether a node is a function of a trait, with a body.
fn has_trait_body(node: &SyntaxNode) -> bool {
    let in_trait = std::iter::successors(node.parent(), SyntaxNode::parent)
        .any(|n| n.kind() == SyntaxKind::TRAIT_ITEM);
    let body = ast::FnItem::cast(node.clone()).and_then(|f| f.body());
    in_trait && body.is_some()
}

/// Whether a node takes the attribute `name`, which is not `@when`.
fn takes(node: SyntaxKind, name: &str) -> bool {
    use SyntaxKind::*;
    match name {
        // : any item, field or variant carries user data.
        "" => matches!(
            node,
            FN_ITEM
                | STRUCT_ITEM
                | CLASS_ITEM
                | ENUM_ITEM
                | TRAIT_ITEM
                | EXTEND_ITEM
                | CONST_ITEM
                | STATIC_ITEM
                | TYPE_ITEM
                | ASSOC_CONST
                | ASSOC_TYPE
                | FIELD
                | CLASS_FIELD
                | TUPLE_FIELD
                | VARIANT
        ),
        "derive" => matches!(node, STRUCT_ITEM | CLASS_ITEM | ENUM_ITEM | EXTEND_ITEM),
        "move_only" => matches!(node, STRUCT_ITEM | ENUM_ITEM),
        "borrow" => matches!(node, STRUCT_ITEM | ENUM_ITEM),
        "borrows_from" | "no_dyn" => node == FN_ITEM,
        "derivable" | "test" => node == FN_ITEM,
        "default" | "display" => node == VARIANT,
        _ => false,
    }
}

/// Whether every `@when` of a node holds, with what is wrong with its
/// attributes.
pub(crate) fn admit(config: BuildConfig, file: FileId, node: &SyntaxNode) -> (bool, Vec<Diag>) {
    let mut diags = Vec::new();
    let mut keep = true;
    for attr in node.children().filter_map(ast::Attr::cast) {
        if attr_name(&attr) == "when" {
            let mut eval = Eval {
                config,
                file,
                diags: &mut diags,
            };
            keep &= eval.all(&attr);
        } else if attr.name().is_none() && nests_lists(&attr) {
            diags.push(error(
                Code::E6083,
                node_span(file, attr.syntax()),
                "a list of `@(..)` cannot hold a list",
                "The values of `@(..)` are literals and lists of literals.",
                "write one level of list",
            ));
        } else if attr_name(&attr) == "move_only" && !takes(node.kind(), "move_only") {
            diags.push(error(
                Code::E2019,
                node_span(file, attr.syntax()),
                "`@move_only` is not allowed here",
                "A struct or an enum is declared `@move_only`.",
                "remove the attribute",
            ));
        } else if attr_name(&attr) == "borrow" && node.kind() == SyntaxKind::CLASS_ITEM {
            diags.push(error(
                Code::E2019,
                node_span(file, attr.syntax()),
                "`@borrow` is not allowed here",
                "A class refers to an object of the heap, so it is not a borrow type.",
                "remove the attribute",
            ));
        } else if attr_name(&attr) == "derive" && !takes_rest(node, &attr) {
            diags.push(error(
                Code::E2019,
                node_span(file, attr.syntax()),
                "`@derive` is not allowed here",
                "On an `extend` block of a trait, `@derive` takes no argument.",
                "write `@derive extend Type: Trait`",
            ));
        } else if attr_name(&attr) == "derivable" && !has_trait_body(node) {
            diags.push(error(
                Code::E2019,
                node_span(file, attr.syntax()),
                "`@derivable` is not allowed here",
                "A method of a trait that has a body is marked `@derivable`.",
                "remove the attribute",
            ));
        } else if attr.name().is_none() && !takes(node.kind(), "") {
            diags.push(error(
                Code::E2019,
                node_span(file, attr.syntax()),
                "`@(..)` is not allowed here",
                "An item, a field or a variant carries `@(..)`.",
                "remove the attribute",
            ));
        } else if !takes(node.kind(), &attr_name(&attr)) {
            diags.push(attribute(file, &attr));
        } else if attr_name(&attr) == "test" {
            // A test is part of a test build only.
            keep &= config.test;
            if attr.args().next().is_some() {
                diags.push(error(
                    Code::E8781,
                    node_span(file, attr.syntax()),
                    "this compiler takes no argument of `@test`",
                    "A test is declared `@test`.",
                    "remove the argument",
                ));
            }
        }
    }
    (keep, diags)
}

/// Whether an argument of an attribute is a list inside a list.
fn nests_lists(attr: &ast::Attr) -> bool {
    attr.args().any(|arg| {
        let tokens = arg.syntax().children_with_tokens();
        tokens.filter(|e| e.kind() == SyntaxKind::L_BRACKET).count() > 1
    })
}

/// Whether a node is declared `@test`.
pub(crate) fn is_test(node: &SyntaxNode) -> bool {
    node.kind() == SyntaxKind::FN_ITEM
        && node
            .children()
            .filter_map(ast::Attr::cast)
            .any(|attr| attr_name(&attr) == "test")
}

/// Whether a node exists in this build; its attributes are not reported.
pub(crate) fn exists(config: BuildConfig, file: FileId, node: &SyntaxNode) -> bool {
    let mut ignored = Vec::new();
    if !config.test && is_test(node) {
        return false;
    }
    node.children()
        .filter_map(ast::Attr::cast)
        .filter(|a| attr_name(a) == "when")
        .all(|attr| {
            Eval {
                config,
                file,
                diags: &mut ignored,
            }
            .all(&attr)
        })
}

struct Eval<'a> {
    config: BuildConfig,
    file: FileId,
    diags: &'a mut Vec<Diag>,
}

impl Eval<'_> {
    fn invalid(&mut self, span: Span, message: impl Into<String>) {
        self.diags.push(error(
            Code::E6080,
            span,
            message,
            "A condition is `key = value`, `@any(..)`, `@all(..)` or `@not(..)`.",
            format!("use one of the keys {KEYS}"),
        ));
    }

    /// The conditions written in the arguments of an attribute. A condition
    /// that cannot be read holds, so that one mistake is reported once.
    fn conditions(&mut self, attr: &ast::Attr) -> Vec<bool> {
        let mut found = Vec::new();
        for arg in attr.args() {
            let span = node_span(self.file, arg.syntax());
            if let Some(nested) = arg.attr() {
                found.push(mote_base::stack_guard(|| self.combine(&nested)));
                continue;
            }
            let (Some(key), Some(value)) = (arg.name(), arg.value()) else {
                self.invalid(span, "this is not a condition");
                found.push(true);
                continue;
            };
            let key = key
                .ident()
                .map(|t| t.text().to_string())
                .unwrap_or_default();
            found.push(self.test(&key, &value, span));
        }
        found
    }

    fn all(&mut self, attr: &ast::Attr) -> bool {
        let conditions = self.conditions(attr);
        conditions.into_iter().all(|c| c)
    }

    fn combine(&mut self, attr: &ast::Attr) -> bool {
        let name = attr_name(attr);
        match name.as_str() {
            "any" => self.conditions(attr).into_iter().any(|c| c),
            "all" => self.all(attr),
            "not" => {
                let conditions = self.conditions(attr);
                if let [only] = conditions[..] {
                    return !only;
                }
                let span = node_span(self.file, attr.syntax());
                self.invalid(span, "`@not` takes one condition");
                true
            }
            _ => {
                let span = node_span(self.file, attr.syntax());
                self.invalid(span, format!("`@{name}` does not combine conditions"));
                true
            }
        }
    }

    fn test(&mut self, key: &str, value: &ast::Literal, span: Span) -> bool {
        let Some(token) = first_token(value.syntax()) else {
            return true;
        };
        let text = match token.kind() {
            SyntaxKind::STRING => Some(literals::string_value(
                token.kind(),
                token.text(),
                &mut Vec::new(),
            )),
            _ => None,
        };
        let number = (token.kind() == SyntaxKind::INT)
            .then(|| literals::int_value(token.text()))
            .flatten();
        if key == "pointer_width" {
            let Some(width) = number else {
                self.invalid(span, "`pointer_width` is a number");
                return true;
            };
            return width == u128::from(self.config.target.spec().pointer_width);
        }
        let known = matches!(
            key,
            "os" | "arch" | "abi" | "endian" | "cpu" | "target" | "feature" | "profile"
        );
        if !known {
            self.invalid(span, format!("`{key}` is not a key of `@when`"));
            return true;
        }
        let Some(text) = text else {
            self.invalid(span, format!("`{key}` is a string"));
            return true;
        };
        let target = self.config.target;
        match key {
            "os" => text == os_name(target.spec().os),
            "arch" => text == arch_name(target.spec().arch),
            "abi" => text == abi_name(target),
            // Every supported target is little endian.
            "endian" => text == "little",
            "cpu" => text == cpu_name(target),
            "target" => text == target.spec().triple,
            "profile" => text == self.config.profile.name(),
            // No package declares a feature.
            _ => {
                self.diags.push(error(
                    Code::E6070,
                    span,
                    format!("`{text}` is not a feature of this package"),
                    "A feature is declared in the manifest of its package.",
                    "remove the condition",
                ));
                true
            }
        }
    }
}

pub fn os_name(os: Os) -> &'static str {
    match os {
        Os::Linux => "linux",
        Os::Windows => "windows",
        Os::Macos => "macos",
        Os::Browser => "browser",
        Os::Wasi => "wasi",
        Os::Freestanding => "freestanding",
    }
}

pub fn arch_name(arch: Arch) -> &'static str {
    match arch {
        Arch::X86_64 => "x86_64",
        Arch::Aarch64 => "aarch64",
        Arch::Riscv64 => "riscv64",
        Arch::Wasm32 => "wasm32",
    }
}

pub fn abi_name(target: Target) -> &'static str {
    match target.spec().abi {
        mote_base::Abi::Gnu => "gnu",
        mote_base::Abi::Musl => "musl",
        mote_base::Abi::Msvc => "msvc",
        mote_base::Abi::None => "none",
    }
}

/// The baseline CPU of a target.
pub fn cpu_name(target: Target) -> &'static str {
    match (target.spec().arch, target.spec().os) {
        (Arch::X86_64, _) => "x86-64-v2",
        (Arch::Aarch64, Os::Macos) => "apple-m1",
        (Arch::Aarch64, _) => "armv8-a",
        (Arch::Riscv64, _) => "rv64gc",
        (Arch::Wasm32, _) => "mvp+",
    }
}
