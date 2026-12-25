//! Builds the layout document of a tree: tokens, comma lists and the lists of
//! items, statements and members.

mod expr;
mod items;
mod members;

use std::collections::HashSet;

use mote_base::stack_guard;
use mote_syntax::SyntaxKind::{self, *};
use mote_syntax::{SyntaxElement, SyntaxNode, SyntaxToken};

use crate::doc::{DocId, Docs};
use crate::trivia::{Comment, Trivia};

pub use members::{list_of, semi_matters};

/// What the printer is told about a file besides its tree.
#[derive(Default)]
pub struct Settings {
    /// Spans of parse errors; the statements and items that hold one are
    /// copied as they are.
    pub errors: Vec<(u32, u32)>,
    pub fix_imports: bool,
}

/// What building the document found.
#[derive(Default)]
pub struct Notes {
    /// Spans of `// fmt: on` comments that close nothing.
    pub unbalanced: Vec<(u32, u32)>,
    /// Spans of the duplicate imports that are removed.
    pub duplicates: Vec<(u32, u32)>,
}

pub struct Builder<'a> {
    pub docs: Docs,
    text: &'a str,
    trivia: Trivia,
    settings: Settings,
    pub notes: Notes,
    /// The entry after those printed alone.
    following: Option<SyntaxElement>,
    /// Tokens whose leading comments are already written.
    led: HashSet<u32>,
}

/// One entry of a comma list.
struct Entry {
    doc: DocId,
    comma: Option<SyntaxToken>,
    /// An empty line stands above it.
    blank: bool,
}

#[derive(Clone, Copy, Default)]
struct ListStyle {
    /// A space inside the delimiters on one line.
    pad: bool,
    /// A single entry keeps its comma on one line.
    keep_one: bool,
    broken: bool,
    fill: bool,
    /// Empty lines between entries are kept.
    blanks: bool,
}

/// The parts of a node around a pair of delimiters.
struct Delimited {
    before: Vec<SyntaxElement>,
    open: SyntaxToken,
    inner: Vec<SyntaxElement>,
    close: Option<SyntaxToken>,
    after: Vec<SyntaxElement>,
}

/// The children of a node that are not trivia.
fn elements(node: &SyntaxNode) -> Vec<SyntaxElement> {
    node.children_with_tokens()
        .filter(|e| !e.kind().is_trivia() && e.kind() != MISSING)
        .collect()
}

fn delimited(elements: &[SyntaxElement], open: SyntaxKind, close: SyntaxKind) -> Option<Delimited> {
    let is = |e: &SyntaxElement, kind| matches!(e, SyntaxElement::Token(t) if t.kind() == kind);
    let from = elements.iter().position(|e| is(e, open))?;
    let to = elements
        .iter()
        .enumerate()
        .skip(from + 1)
        .rfind(|(_, e)| is(e, close))
        .map(|(at, _)| at);
    let end = to.unwrap_or(elements.len());
    Some(Delimited {
        before: elements[..from].to_vec(),
        open: elements[from].clone().into_token()?,
        inner: elements[from + 1..end].to_vec(),
        close: to.and_then(|at| elements[at].clone().into_token()),
        after: elements[(end + 1).min(elements.len())..].to_vec(),
    })
}

impl<'a> Builder<'a> {
    pub fn new(text: &'a str, root: &SyntaxNode, settings: Settings) -> Builder<'a> {
        Builder {
            docs: Docs::default(),
            text,
            trivia: Trivia::new(root, text),
            settings,
            notes: Notes::default(),
            led: HashSet::new(),
            following: None,
        }
    }

    fn info(&self, token: &SyntaxToken) -> usize {
        self.trivia.at(token.text_range().start)
    }

    /// The comments above a token, from the `skip`th, and the empty line
    /// between them and it. The first comment keeps its empty line if `first`.
    fn comments_before(&mut self, at: usize, skip: usize, first: bool) -> Vec<DocId> {
        let info = &self.trivia.tokens[at];
        let lead: Vec<Comment> = info.lead.iter().skip(skip).cloned().collect();
        let blank = info.blank_before;
        let mut parts = Vec::new();
        for (i, comment) in lead.iter().enumerate() {
            if comment.own_line {
                if comment.blank_before && (i > 0 || first) {
                    parts.push(self.docs.blank());
                }
                parts.push(self.docs.own_line(comment.text.clone(), comment.indent));
            } else {
                parts.push(self.docs.literal_or_text(comment));
                parts.push(self.docs.space());
            }
        }
        if blank && lead.last().is_some_and(|c| c.own_line) {
            parts.push(self.docs.blank());
        }
        parts
    }

    /// The comments that end the line of a token.
    fn comments_after(&mut self, at: usize) -> Vec<DocId> {
        let trail = self.trivia.tokens[at].trail.clone();
        let mut parts = Vec::new();
        for comment in &trail {
            if comment.line {
                parts.push(self.docs.trailing(comment.text.clone()));
            } else {
                parts.push(self.docs.space());
                parts.push(self.docs.literal_or_text(comment));
            }
        }
        parts
    }

    /// The text of a token without its comments.
    fn bare(&mut self, token: &SyntaxToken) -> DocId {
        let text = token.text();
        if !text.contains('\n') {
            return self.docs.text(text);
        }
        let indent = self.trivia.tokens[self.info(token)].indent;
        let shift = text.trim_start_matches('b').starts_with("\"\"\"");
        self.docs.literal(text.to_string(), indent, shift)
    }

    /// A token with `doc` standing for its text, between its comments.
    fn around(&mut self, token: &SyntaxToken, doc: DocId) -> DocId {
        let at = self.info(token);
        let mut parts = if self.led.contains(&token.text_range().start) {
            Vec::new()
        } else {
            self.comments_before(at, 0, true)
        };
        parts.push(doc);
        parts.extend(self.comments_after(at));
        self.docs.concat(parts)
    }

    fn token(&mut self, token: &SyntaxToken) -> DocId {
        let text = self.bare(token);
        self.around(token, text)
    }

    /// The comments of a token that is not written.
    fn dropped(&mut self, token: &SyntaxToken) -> DocId {
        let at = self.info(token);
        let lead = self.trivia.tokens[at].lead.clone();
        let mut parts = Vec::new();
        for comment in &lead {
            if comment.own_line {
                parts.push(self.docs.own_line(comment.text.clone(), comment.indent));
            } else {
                parts.push(self.docs.space());
                parts.push(self.docs.literal_or_text(comment));
                parts.push(self.docs.space());
            }
        }
        parts.extend(self.comments_after(at));
        self.docs.concat(parts)
    }

    /// A separator that stands for `token` in the source, or for none.
    fn separator(&mut self, text: &'static str, token: Option<&SyntaxToken>) -> DocId {
        let punct = self.docs.punct(text);
        match token {
            Some(token) => self.around(token, punct),
            None => punct,
        }
    }

    fn element(&mut self, element: &SyntaxElement) -> DocId {
        match element {
            SyntaxElement::Token(token) => self.token(token),
            SyntaxElement::Node(node) => self.node(node),
        }
    }

    /// The elements with nothing between them.
    fn glued(&mut self, elements: &[SyntaxElement]) -> DocId {
        let parts = elements.iter().map(|e| self.element(e)).collect();
        self.docs.concat(parts)
    }

    /// The elements with one space between them, except before a separator or
    /// a list that belongs to the name before it.
    fn spaced(&mut self, elements: &[SyntaxElement]) -> DocId {
        let mut parts = Vec::new();
        let mut at = 0;
        while at < elements.len() {
            let element = &elements[at];
            if at > 0 && !self.clings(element) {
                parts.push(self.docs.space());
            }
            match element {
                SyntaxElement::Token(token) if token.kind() == EQ && at + 1 < elements.len() => {
                    parts.push(self.after_operator(token, &elements[at + 1..]));
                    break;
                }
                _ => parts.push(self.element(element)),
            }
            at += 1;
        }
        self.docs.concat(parts)
    }

    fn clings(&self, element: &SyntaxElement) -> bool {
        match element {
            SyntaxElement::Token(token) => matches!(token.kind(), COLON | COMMA | SEMI),
            SyntaxElement::Node(node) => match node.kind() {
                GENERIC_PARAM_LIST | GENERIC_ARG_LIST | PARAM_LIST | ARG_LIST
                | TUPLE_FIELD_LIST => true,
                VARIANT_FIELDS => node.first_token().is_some_and(|t| t.kind() == L_PAREN),
                _ => false,
            },
        }
    }

    pub fn node(&mut self, node: &SyntaxNode) -> DocId {
        stack_guard(|| self.dispatch(node))
    }

    fn dispatch(&mut self, node: &SyntaxNode) -> DocId {
        let parts = elements(node);
        match node.kind() {
            SOURCE_FILE => self.file(node),
            ATTR | FILE_ATTR => self.attribute(&parts),
            NAME | NAME_REF | VISIBILITY | LITERAL | PATH_EXPR | PATH_SEGMENT | IMPORT_PATH
            | OPTION_TYPE | PATH_TYPE | PATH_PAT | INFER_TYPE | WILDCARD_PAT | LITERAL_PAT
            | RANGE_PAT | PREFIX_EXPR | REST_PAT => self.rest_or_glued(node, &parts),
            FN_ITEM | STRUCT_ITEM | CLASS_ITEM | ENUM_ITEM | TRAIT_ITEM | EXTEND_ITEM
            | CONST_ITEM | STATIC_ITEM | TYPE_ITEM | IMPORT_ITEM | INCLUDE_ITEM | ASSOC_TYPE
            | ASSOC_CONST | INCLUDE_MEMBER | FIELD | CLASS_FIELD => self.item(node, &parts),
            FIELD_LIST | CLASS_FIELD_LIST | TRAIT_MEMBER_LIST | EXTEND_MEMBER_LIST => {
                self.body(node, &parts)
            }
            VARIANT_LIST => self.variants(node, &parts),
            ATTR_ARG => self.attribute_argument(&parts),
            PARAM | SELF_PARAM | TUPLE_FIELD | VARIANT | FIELD_PAT | STRUCT_LIT_FIELD => {
                self.with_attributes(node, &parts)
            }
            PARAM_LIST | TUPLE_FIELD_LIST => {
                self.listed(&parts, L_PAREN, R_PAREN, ListStyle::default())
            }
            GENERIC_PARAM_LIST | GENERIC_ARG_LIST => {
                self.listed(&parts, LT, GT, ListStyle::default())
            }
            VARIANT_FIELDS => self.variant_fields(&parts),
            QUAL_PATH_TYPE => self.qualified(&parts),
            TUPLE_TYPE => {
                let style = ListStyle {
                    keep_one: true,
                    ..ListStyle::default()
                };
                self.listed(&parts, L_PAREN, R_PAREN, style)
            }
            TUPLE_PAT | TUPLE_STRUCT_PAT | INFERRED_VARIANT_PAT => self.pattern(node, &parts),
            SLICE_PAT => self.listed(&parts, L_BRACKET, R_BRACKET, ListStyle::default()),
            STRUCT_PAT => {
                let style = ListStyle {
                    pad: true,
                    ..ListStyle::default()
                };
                self.listed(&parts, L_BRACE, R_BRACE, style)
            }
            PAREN_TYPE | ARRAY_TYPE => self.bracketed_type(&parts),
            FN_TYPE => self.listed(&parts, L_PAREN, R_PAREN, ListStyle::default()),
            BOUND_LIST => self.bounds(&parts),
            BOUND | CONST_ARG => self.glued(&parts),
            WHERE_CLAUSE => self.where_clause(node),
            OR_PAT => self.or_pattern(&parts),
            IMPORT_TREE => self.import_tree(&parts),
            IMPORT_LIST => self.import_list(&parts),
            ERROR => self.verbatim(node),
            _ => self.expression(node, &parts),
        }
    }

    /// The source of a node, as it is.
    fn verbatim(&mut self, node: &SyntaxNode) -> DocId {
        let range = node.text_range();
        let start = self.trivia.tokens[self.trivia.at(range.start)].lo as usize;
        let text = self.text[start..range.end as usize].trim_end();
        let indent = crate::trivia::line_indent(self.text, start);
        self.docs.literal(text.to_string(), indent, true)
    }

    /// A list between the delimiters of `parts`, with what precedes it.
    fn listed(
        &mut self,
        parts: &[SyntaxElement],
        open: SyntaxKind,
        close: SyntaxKind,
        style: ListStyle,
    ) -> DocId {
        let Some(list) = delimited(parts, open, close) else {
            return self.spaced(parts);
        };
        let mut before = Vec::new();
        if !list.before.is_empty() {
            let dotted = list.before.first().is_some_and(|e| e.kind() == DOT);
            before.push(if dotted {
                self.glued(&list.before)
            } else {
                self.spaced(&list.before)
            });
            if style.pad || list.before.last().is_some_and(|e| e.kind() == EQ) {
                before.push(self.docs.space());
            }
        }
        let entries = self.entries(&list.inner);
        before.push(self.list(&list.open, entries, list.close.as_ref(), style));
        for element in &list.after {
            before.push(self.docs.space());
            before.push(self.element(element));
        }
        self.docs.concat(before)
    }

    /// The entries between two delimiters: each ends at a comma or after its
    /// node.
    fn entries(&mut self, inner: &[SyntaxElement]) -> Vec<Entry> {
        let mut entries = Vec::new();
        let mut current: Vec<SyntaxElement> = Vec::new();
        let mut at = 0;
        while at < inner.len() {
            let element = &inner[at];
            let comma = element
                .clone()
                .into_token()
                .filter(|t| matches!(t.kind(), COMMA | SEMI));
            let ends = comma.is_some() || matches!(element, SyntaxElement::Node(_));
            if comma.is_none() {
                current.push(element.clone());
            }
            at += 1;
            if !ends && at < inner.len() {
                continue;
            }
            let mut comma = comma;
            if comma.is_none()
                && let Some(SyntaxElement::Token(next)) = inner.get(at)
                && matches!(next.kind(), COMMA | SEMI)
            {
                comma = Some(next.clone());
                at += 1;
            }
            if current.is_empty() {
                continue;
            }
            let blank = current
                .first()
                .and_then(|e| self.trivia.tokens.get(self.trivia.at(e.text_range().start)))
                .is_some_and(crate::trivia::Info::blank_above);
            let doc = self.spaced(&current);
            current.clear();
            entries.push(Entry { doc, comma, blank });
        }
        entries
    }

    /// The closing delimiter and the comments above it, which belong inside.
    /// Delimiters with nothing between them; a comment after the first keeps
    /// them on two lines.
    fn empty_pair(&mut self, first: &SyntaxToken, open: DocId, close: DocId) -> DocId {
        if self.trivia.tokens[self.info(first)].trail.is_empty() {
            return self.docs.concat(vec![open, close]);
        }
        let line = self.docs.hard_line();
        self.docs.concat(vec![open, line, close])
    }

    fn closer(&mut self, close: Option<&SyntaxToken>) -> (Vec<DocId>, DocId) {
        let Some(close) = close else {
            return (Vec::new(), self.docs.nil());
        };
        let at = self.info(close);
        let inside = self.comments_before(at, 0, false);
        self.led.insert(close.text_range().start);
        (inside, self.token(close))
    }

    fn list(
        &mut self,
        open: &SyntaxToken,
        entries: Vec<Entry>,
        close: Option<&SyntaxToken>,
        style: ListStyle,
    ) -> DocId {
        let first = open.clone();
        let open = self.token(open);
        let (comments, close) = self.closer(close);
        if entries.is_empty() {
            if comments.is_empty() {
                return self.empty_pair(&first, open, close);
            }
            let line = self.docs.hard_line();
            let inside = self.docs.concat([vec![line], comments].concat());
            let inside = self.docs.indent(inside);
            let line = self.docs.hard_line();
            return self.docs.concat(vec![open, inside, line, close]);
        }
        let edge = |docs: &mut Docs| {
            if style.pad {
                docs.line()
            } else {
                docs.soft_line()
            }
        };
        let fill = style.fill && comments.is_empty();
        let count = entries.len();
        let mut body = vec![edge(&mut self.docs)];
        let mut filled = Vec::new();
        for (i, entry) in entries.into_iter().enumerate() {
            let mut item = Vec::new();
            if i > 0 && !fill {
                if style.blanks && entry.blank {
                    item.push(self.docs.blank());
                }
                item.push(self.docs.line());
            }
            item.push(entry.doc);
            let comma = entry.comma.as_ref();
            if i + 1 < count || style.keep_one && count == 1 {
                item.push(self.separator(",", comma));
            } else {
                let written = self.docs.punct(",");
                let nothing = self.docs.nil();
                let trailing = self.docs.if_break(written, nothing);
                item.push(match comma {
                    Some(comma) => self.around(comma, trailing),
                    None => trailing,
                });
            }
            if fill {
                filled.push(self.docs.concat(item));
            } else {
                body.extend(item);
            }
        }
        if fill {
            body.push(self.docs.fill(filled));
        }
        body.extend(comments);
        let body = self.docs.concat(body);
        let body = self.docs.indent(body);
        let end = edge(&mut self.docs);
        let whole = self.docs.concat(vec![open, body, end, close]);
        self.docs.group_broken(whole, style.broken)
    }
}

impl Docs {
    fn literal_or_text(&mut self, comment: &Comment) -> DocId {
        if comment.text.contains('\n') {
            self.literal(comment.text.clone(), comment.indent, true)
        } else {
            self.text(comment.text.clone())
        }
    }
}
