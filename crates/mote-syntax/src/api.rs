//! Parsing whole files and fragments.

use std::sync::Arc;

use mote_base::{
    CancelToken, Cancelled, Code, DiagSink, Diagnostic, ExpnId, FileId, Limits, Severity, Span,
};

use crate::builder::build;
use crate::green::{GreenNode, NodeCache};
use crate::kind::SyntaxKind::{self, *};
use crate::lexer::{LexOutput, RAW_IDENT, lex};
use crate::messages::diag;
use crate::parser::Parser;
use crate::red::SyntaxNode;

/// The tree of a text and what is wrong with it.
pub struct Parse {
    pub green: GreenNode,
    /// In text order.
    pub diags: Vec<Diagnostic>,
    pub text_len: u32,
    pub node_cache: Arc<NodeCache>,
}

impl Parse {
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::root(self.green.clone())
    }

    pub fn has_errors(&self) -> bool {
        self.diags.iter().any(|d| d.severity == Severity::Error)
    }
}

/// What a fragment of text holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FragmentKind {
    Items,
    Expr,
    Type,
    Pattern,
    Block,
    Stmts,
}

/// The text of a tree, byte for byte.
pub fn print(node: &GreenNode) -> String {
    node.text()
}

pub fn parse_file(
    text: &str,
    file: FileId,
    limits: &Limits,
    cancel: Option<&CancelToken>,
) -> Result<Parse, Cancelled> {
    let source = Source {
        text,
        file,
        expn: ExpnId::USER,
        limits,
    };
    source.parse(None, cancel, Arc::default())
}

/// Parses text produced by an expansion, whose spans carry `expn`.
pub fn parse_fragment(
    kind: FragmentKind,
    text: &str,
    file: FileId,
    expn: ExpnId,
    limits: &Limits,
) -> Parse {
    let source = Source {
        text,
        file,
        expn,
        limits,
    };
    let parsed = source.parse(Some(kind), None, Arc::default());
    parsed.expect("nothing cancels a fragment")
}

pub(crate) struct Source<'a> {
    pub(crate) text: &'a str,
    pub(crate) file: FileId,
    pub(crate) expn: ExpnId,
    pub(crate) limits: &'a Limits,
}

impl Source<'_> {
    fn span(&self, lo: u32, hi: u32) -> Span {
        Span::new(self.file, lo, hi).with_expn(self.expn)
    }

    pub(crate) fn parse(
        &self,
        kind: Option<FragmentKind>,
        cancel: Option<&CancelToken>,
        node_cache: Arc<NodeCache>,
    ) -> Result<Parse, Cancelled> {
        let lexed = lex(self.text);
        let mut parser = Parser::new(self.text, &lexed, self.file, self.expn, self.limits, cancel);
        parser.root(kind);
        let output = parser.finish();
        if output.cancelled {
            return Err(Cancelled);
        }
        let (green, orphans) = build(self.text, &lexed, output.events, &node_cache);
        let mut sink = DiagSink::new();
        let mut add = |error: mote_base::Diag| match error.code().info().severity {
            Severity::Error => {
                let _ = error.emit(&mut sink);
            }
            Severity::Warning => error.emit_warning(&mut sink),
        };
        self.lexical(&lexed, &mut add);
        output.errors.into_iter().for_each(&mut add);
        let mut end = None;
        for (lo, hi) in orphans {
            // One report for a run of comment lines.
            let joined =
                end.is_some_and(|e: u32| self.text[e as usize..lo as usize].trim().is_empty());
            if !joined {
                add(diag(Code::E0011, self.span(lo, hi), None));
            }
            end = Some(hi);
        }
        let mut diags = sink.into_diagnostics();
        diags.sort_by_key(|d| (d.primary.span.lo(), d.code.as_str()));
        Ok(Parse {
            green,
            diags,
            text_len: self.text.len() as u32,
            node_cache,
        })
    }

    /// Parses the braces of a `kind` node, or `None` if the text is not one.
    pub(crate) fn parse_braces(
        &self,
        kind: SyntaxKind,
        conformance: bool,
        node_cache: Arc<NodeCache>,
    ) -> Option<Parse> {
        let lexed = lex(self.text);
        if !lexed.errors.is_empty() {
            return None;
        }
        let mut parser = Parser::new(self.text, &lexed, self.file, self.expn, self.limits, None);
        let root = parser.start();
        parser.braces_of(kind, conformance);
        let whole = parser.eof();
        parser.done(root, SOURCE_FILE);
        let output = parser.finish();
        if !whole || !output.errors.is_empty() {
            return None;
        }
        let (green, orphans) = build(self.text, &lexed, output.events, &node_cache);
        orphans.is_empty().then(|| Parse {
            green,
            diags: Vec::new(),
            text_len: self.text.len() as u32,
            node_cache,
        })
    }

    /// The errors of the lexer and the checks on identifiers.
    fn lexical(&self, lexed: &LexOutput, add: &mut impl FnMut(mote_base::Diag)) {
        for error in &lexed.errors {
            let span = self.span(error.lo, error.hi);
            let mut built = diag(error.code, span, None);
            if error.code == Code::E0005 {
                let name = &self.text[error.lo as usize..error.hi as usize];
                built =
                    built.suggest_machine(span, "normalize the name", mote_base::text::nfc(name));
            }
            add(built);
        }
        let mut lo = 0;
        for ((&kind, &len), &flags) in lexed.kinds.iter().zip(&lexed.lens).zip(&lexed.flags) {
            let text = &self.text[lo as usize..(lo + len) as usize];
            if kind == IDENT && flags & RAW_IDENT == 0 && !text.is_ascii() && mixes_scripts(text) {
                add(diag(Code::W0020, self.span(lo, lo + len), None));
            }
            lo += len;
        }
    }
}

/// Whether letters of two look-alike alphabets meet in one name.
fn mixes_scripts(name: &str) -> bool {
    let script = |c: char| match u32::from(c) {
        0x41..=0x5A | 0x61..=0x7A | 0xC0..=0x24F | 0x1E00..=0x1EFF => Some(0),
        0x370..=0x3FF | 0x1F00..=0x1FFF => Some(1),
        0x400..=0x52F => Some(2),
        0x530..=0x58F => Some(3),
        0x13A0..=0x13FF => Some(4),
        _ => None,
    };
    let mut scripts = name.chars().filter_map(script);
    let first = scripts.next();
    scripts.any(|s| Some(s) != first)
}

impl Parser<'_> {
    /// Parses all of the text as `kind`, or as a file.
    fn root(&mut self, kind: Option<FragmentKind>) {
        let m = self.start();
        match kind {
            None => self.file(),
            Some(FragmentKind::Items) => self.items(),
            Some(FragmentKind::Expr) => {
                self.expr();
            }
            Some(FragmentKind::Type) => self.ty(),
            Some(FragmentKind::Pattern) => self.pattern(),
            Some(FragmentKind::Block) => self.block(),
            Some(FragmentKind::Stmts) => self.fragment_statements(),
        }
        if !self.eof() {
            let rest = self.start();
            self.expected(Code::E0100, "the end of the text");
            while !self.eof() {
                self.bump();
            }
            self.done(rest, ERROR);
        }
        self.done(m, SOURCE_FILE);
    }
}
