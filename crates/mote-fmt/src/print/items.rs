//! Files, items, attributes, types and patterns.

use mote_syntax::SyntaxKind::*;
use mote_syntax::{SyntaxElement, SyntaxNode};

use super::members::{After, Spacing, split, tree_key};
use super::{Builder, Entry, ListStyle, delimited, elements};
use crate::doc::DocId;

impl Builder<'_> {
    pub(super) fn file(&mut self, node: &SyntaxNode) -> DocId {
        let (leading, members) = split(&elements(node));
        let written = !members.is_empty();
        let mut parts = self.members(leading, members, Spacing::Items, After::Nothing);
        let end = self.trivia.tokens.len() - 1;
        parts.push(self.docs.hard_line());
        let blank = self.trivia.tokens[end].blank_above();
        if written && blank && !self.trivia.tokens[end].lead.is_empty() {
            parts.push(self.docs.blank());
        }
        parts.extend(self.comments_before(end, 0, false));
        self.docs.concat(parts)
    }

    /// The members between braces, each on lines of its own.
    pub(super) fn braces(
        &mut self,
        parts: &[SyntaxElement],
        spacing: Spacing,
        after: After,
    ) -> DocId {
        let Some(list) = delimited(parts, L_BRACE, R_BRACE) else {
            return self.spaced(parts);
        };
        let open = self.token(&list.open);
        let (leading, members) = split(&list.inner);
        let empty = members.is_empty()
            && leading.iter().all(|separator| {
                let info = &self.trivia.tokens[self.info(separator)];
                info.lead.is_empty() && info.trail.is_empty()
            });
        let mut body = self.members(leading, members, spacing, after);
        let (comments, close) = self.closer(list.close.as_ref());
        if empty && comments.is_empty() {
            return self.empty_pair(&list.open, open, close);
        }
        if !comments.is_empty() {
            body.push(self.docs.hard_line());
            if !empty && self.blank_before_close(list.close.as_ref()) {
                body.push(self.docs.blank());
            }
            body.extend(comments);
        }
        let body = self.docs.concat(body);
        let body = self.docs.indent(body);
        let line = self.docs.hard_line();
        self.docs.concat(vec![open, body, line, close])
    }

    fn blank_before_close(&self, close: Option<&mote_syntax::SyntaxToken>) -> bool {
        close.is_some_and(|c| self.trivia.tokens[self.info(c)].blank_above())
    }

    pub(super) fn body(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        let spacing = match node.kind() {
            TRAIT_MEMBER_LIST | EXTEND_MEMBER_LIST => Spacing::Items,
            _ => Spacing::Source,
        };
        self.braces(parts, spacing, After::Nothing)
    }

    /// The attributes that start a node, each followed by a line break if
    /// `lines`, else by a space. Returns what remains.
    pub(super) fn attributes<'p>(
        &mut self,
        parts: &'p [SyntaxElement],
        lines: bool,
        out: &mut Vec<DocId>,
    ) -> &'p [SyntaxElement] {
        let count = parts.iter().take_while(|e| e.kind() == ATTR).count();
        for element in &parts[..count] {
            out.push(self.element(element));
            out.push(if lines {
                self.docs.hard_line()
            } else {
                self.docs.space()
            });
        }
        &parts[count..]
    }

    pub(super) fn with_attributes(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        let mut out = Vec::new();
        let rest = self.attributes(parts, node.kind() == VARIANT, &mut out);
        out.push(self.spaced(rest));
        self.docs.concat(out)
    }

    pub(super) fn item(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        let mut out = Vec::new();
        let rest = self.attributes(parts, true, &mut out);
        if node.kind() == INCLUDE_ITEM {
            let brace = rest
                .iter()
                .position(|e| e.kind() == L_BRACE)
                .unwrap_or(rest.len());
            out.push(self.spaced(&rest[..brace]));
            if brace < rest.len() {
                out.push(self.docs.space());
                out.push(self.braces(&rest[brace..], Spacing::Items, After::Nothing));
            }
            return self.docs.concat(out);
        }
        let is_body = |k| {
            matches!(
                k,
                BLOCK
                    | FIELD_LIST
                    | CLASS_FIELD_LIST
                    | VARIANT_LIST
                    | TRAIT_MEMBER_LIST
                    | EXTEND_MEMBER_LIST
            )
        };
        let body = rest.iter().find(|e| is_body(e.kind()));
        let clause = rest.iter().position(|e| e.kind() == WHERE_CLAUSE);
        let head: Vec<SyntaxElement> = rest
            .iter()
            .filter(|e| !is_body(e.kind()) && !matches!(e.kind(), WHERE_CLAUSE | TUPLE_FIELD_LIST))
            .cloned()
            .collect();
        let mut signature = vec![self.spaced(&head)];
        let mut bounds = 0;
        if let Some(at) = clause
            && let SyntaxElement::Node(clause) = &rest[at]
        {
            bounds = clause.children().count();
            signature.push(self.node(clause));
            if body.is_some() {
                signature.push(self.docs.line());
            }
        }
        if let Some(fields) = rest.iter().find(|e| e.kind() == TUPLE_FIELD_LIST) {
            signature.push(self.element(fields));
        }
        let signature = self.docs.concat(signature);
        out.push(self.docs.group_broken(signature, bounds > 1));
        if let Some(body) = body {
            if clause.is_none() {
                out.push(self.docs.space());
            }
            out.push(self.element(body));
        }
        self.docs.concat(out)
    }

    /// `where` and its predicates, on their own lines if the group breaks.
    pub(super) fn where_clause(&mut self, node: &SyntaxNode) -> DocId {
        let parts = elements(node);
        let Some((keyword, predicates)) = parts.split_first() else {
            return self.docs.nil();
        };
        let line = self.docs.line();
        let keyword = self.element(keyword);
        let entries = self.entries(predicates);
        let count = entries.len();
        let mut body = Vec::new();
        for (i, Entry { doc, comma, .. }) in entries.into_iter().enumerate() {
            body.push(self.docs.line());
            body.push(doc);
            if i + 1 < count {
                body.push(self.separator(",", comma.as_ref()));
            } else {
                let written = self.docs.punct(",");
                let nothing = self.docs.nil();
                let trailing = self.docs.if_break(written, nothing);
                body.push(match comma {
                    Some(comma) => self.around(&comma, trailing),
                    None => trailing,
                });
            }
        }
        let body = self.docs.concat(body);
        let body = self.docs.indent(body);
        self.docs.concat(vec![line, keyword, body])
    }

    pub(super) fn variants(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        let marked = node.children().any(|v| {
            v.children().any(|c| c.kind() == ATTR)
                || v.first_token().is_some_and(|t| {
                    let info = &self.trivia.tokens[self.info(&t)];
                    info.lead.iter().any(|c| c.doc)
                })
        });
        let style = ListStyle {
            pad: true,
            broken: marked,
            blanks: true,
            ..ListStyle::default()
        };
        self.listed(parts, L_BRACE, R_BRACE, style)
    }

    pub(super) fn variant_fields(&mut self, parts: &[SyntaxElement]) -> DocId {
        if parts.first().is_some_and(|e| e.kind() == L_BRACE) {
            let style = ListStyle {
                pad: true,
                ..ListStyle::default()
            };
            self.listed(parts, L_BRACE, R_BRACE, style)
        } else {
            self.listed(parts, L_PAREN, R_PAREN, ListStyle::default())
        }
    }

    pub(super) fn pattern(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        if parts.iter().any(|e| e.kind() == L_BRACE) {
            let style = ListStyle {
                pad: true,
                ..ListStyle::default()
            };
            return self.listed(parts, L_BRACE, R_BRACE, style);
        }
        if !parts.iter().any(|e| e.kind() == L_PAREN) {
            return self.glued(parts);
        }
        let style = ListStyle {
            keep_one: node.kind() == TUPLE_PAT && parts.iter().any(|e| e.kind() == COMMA),
            ..ListStyle::default()
        };
        self.listed(parts, L_PAREN, R_PAREN, style)
    }

    /// Text with no space inside, but for the space after `var`.
    pub(super) fn rest_or_glued(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        if node.kind() != REST_PAT {
            return self.glued(parts);
        }
        let mut out = Vec::new();
        for element in parts {
            out.push(self.element(element));
            if element.kind() == KW_VAR {
                out.push(self.docs.space());
            }
        }
        self.docs.concat(out)
    }

    pub(super) fn qualified(&mut self, parts: &[SyntaxElement]) -> DocId {
        let mut out = Vec::new();
        for element in parts {
            if element.kind() == KW_AS {
                out.push(self.docs.space());
                out.push(self.element(element));
                out.push(self.docs.space());
            } else {
                out.push(self.element(element));
            }
        }
        self.docs.concat(out)
    }

    /// `(T)` or `[T; N]`.
    pub(super) fn bracketed_type(&mut self, parts: &[SyntaxElement]) -> DocId {
        let mut out = Vec::new();
        for element in parts {
            out.push(self.element(element));
            if element.kind() == SEMI {
                out.push(self.docs.space());
            }
        }
        self.docs.concat(out)
    }

    pub(super) fn bounds(&mut self, parts: &[SyntaxElement]) -> DocId {
        self.broken_after(parts, PLUS, true)
    }

    pub(super) fn or_pattern(&mut self, parts: &[SyntaxElement]) -> DocId {
        self.broken_after(parts, PIPE, false)
    }

    /// Entries joined by `operator`, which ends each line if they break.
    fn broken_after(
        &mut self,
        parts: &[SyntaxElement],
        operator: mote_syntax::SyntaxKind,
        indented: bool,
    ) -> DocId {
        let mut first = Vec::new();
        let mut rest = Vec::new();
        for element in parts {
            if element.kind() == operator {
                rest.push(self.docs.space());
                rest.push(self.element(element));
                rest.push(self.docs.line());
            } else if rest.is_empty() {
                first.push(self.element(element));
            } else {
                rest.push(self.element(element));
            }
        }
        let mut rest = self.docs.concat(rest);
        if indented {
            rest = self.docs.indent(rest);
        }
        first.push(rest);
        let whole = self.docs.concat(first);
        self.docs.group(whole)
    }

    pub(super) fn attribute(&mut self, parts: &[SyntaxElement]) -> DocId {
        let Some(list) = delimited(parts, L_PAREN, R_PAREN) else {
            return self.glued(parts);
        };
        let name = self.glued(&list.before);
        let entries = self.entries(&list.inner);
        let args = self.list(
            &list.open,
            entries,
            list.close.as_ref(),
            ListStyle::default(),
        );
        self.docs.concat(vec![name, args])
    }

    pub(super) fn attribute_argument(&mut self, parts: &[SyntaxElement]) -> DocId {
        if parts.iter().any(|e| e.kind() == L_BRACKET) {
            self.listed(parts, L_BRACKET, R_BRACKET, ListStyle::default())
        } else {
            self.spaced(parts)
        }
    }

    pub(super) fn import_tree(&mut self, parts: &[SyntaxElement]) -> DocId {
        let mut out = Vec::new();
        for element in parts {
            if element.kind() == KW_AS {
                out.push(self.docs.space());
                out.push(self.element(element));
                out.push(self.docs.space());
            } else {
                out.push(self.element(element));
            }
        }
        self.docs.concat(out)
    }

    /// The braces of an import, with its entries in order.
    pub(super) fn import_list(&mut self, parts: &[SyntaxElement]) -> DocId {
        let Some(list) = delimited(parts, L_BRACE, R_BRACE) else {
            return self.spaced(parts);
        };
        let keys: Vec<_> = list
            .inner
            .iter()
            .filter_map(|e| e.clone().into_node())
            .map(|tree| tree_key(&tree))
            .collect();
        let entries = self.entries(&list.inner);
        let mut keyed: Vec<_> = keys.into_iter().zip(entries).collect();
        keyed.sort_by(|a, b| a.0.cmp(&b.0));
        let entries = keyed.into_iter().map(|(_, entry)| entry).collect();
        let style = ListStyle {
            pad: true,
            ..ListStyle::default()
        };
        self.list(&list.open, entries, list.close.as_ref(), style)
    }
}
