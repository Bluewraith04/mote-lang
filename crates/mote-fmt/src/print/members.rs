//! Lists written one entry to a line: items, statements, members and match
//! arms, with their empty lines, verbatim regions and import order.

use std::ops::Range;

use mote_syntax::SyntaxKind::*;
use mote_syntax::{SyntaxElement, SyntaxNode, SyntaxToken};

use super::{Builder, elements};
use crate::doc::DocId;
use crate::trivia::tokens;

/// How empty lines separate the entries of a list.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Spacing {
    /// As the source has them, at most one.
    Source,
    /// One around every entry of several lines, else as the source has them.
    Items,
}

/// What follows the entries of a list.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum After {
    Nothing,
    /// The `;` that a block needs.
    Statement,
    /// The comma of a match arm.
    Arm,
}

pub(super) struct Member {
    element: SyntaxElement,
    /// The `;` and `,` that follow it.
    separators: Vec<SyntaxToken>,
    /// Whether an empty line stands above it, if the source does not say.
    blank: Option<bool>,
    /// Leading comments that are already written.
    skip: usize,
    /// Comments written above it that are not its own.
    above: Vec<DocId>,
}

/// The entries of a node that lists them one to a line.
pub struct List {
    /// The bytes between its delimiters.
    pub inside: Range<u32>,
    pub units: Vec<SyntaxElement>,
    members: Vec<Member>,
    spacing: Spacing,
    after: After,
}

/// The list `node` holds, if it holds one.
pub fn list_of(node: &SyntaxNode) -> Option<List> {
    let (spacing, after) = match node.kind() {
        SOURCE_FILE | TRAIT_MEMBER_LIST | EXTEND_MEMBER_LIST | INCLUDE_ITEM => {
            (Spacing::Items, After::Nothing)
        }
        FIELD_LIST | CLASS_FIELD_LIST => (Spacing::Source, After::Nothing),
        BLOCK => (Spacing::Source, After::Statement),
        MATCH_EXPR => (Spacing::Source, After::Arm),
        _ => return None,
    };
    let parts = elements(node);
    let (inside, inner) = if node.kind() == SOURCE_FILE {
        (node.text_range(), &parts[..])
    } else {
        let open = parts.iter().position(|e| e.kind() == L_BRACE)?;
        let close = parts.iter().rposition(|e| e.kind() == R_BRACE)?;
        let inside = parts[open].text_range().end..parts.get(close)?.text_range().start;
        (inside, parts.get(open + 1..close)?)
    };
    let (_, members) = split(inner);
    Some(List {
        inside,
        units: members.iter().map(|m| m.element.clone()).collect(),
        members,
        spacing,
        after,
    })
}

/// Whether a `;` after the last statement of a block changes its value.
pub fn semi_matters(statement: &SyntaxNode) -> bool {
    if statement.kind() != EXPR_STMT {
        return false;
    }
    statement
        .children()
        .filter(|c| c.kind() != ATTR)
        .last()
        .is_some_and(|e| {
            !matches!(
                e.kind(),
                RETURN_EXPR | BREAK_EXPR | CONTINUE_EXPR | ASSIGN_EXPR | WHILE_EXPR | FOR_EXPR
            )
        })
}

/// Whether a line that starts with `token` continues the line before it.
fn continues_line(token: &SyntaxToken, text: &str) -> bool {
    match token.kind() {
        PIPE2 | AMP2 | QUESTION2 | QUESTION_DOT | KW_ELSE | KW_WHERE | FAT_ARROW => true,
        DOT => !text[token.text_range().end as usize..]
            .trim_start()
            .starts_with(char::is_uppercase),
        _ => false,
    }
}

/// The entries of a braced list or a file, each with its separators.
pub(super) fn split(inner: &[SyntaxElement]) -> (Vec<SyntaxToken>, Vec<Member>) {
    let mut leading = Vec::new();
    let mut members: Vec<Member> = Vec::new();
    for element in inner {
        match element {
            SyntaxElement::Token(token) if matches!(token.kind(), SEMI | COMMA) => {
                match members.last_mut() {
                    Some(last) => last.separators.push(token.clone()),
                    None => leading.push(token.clone()),
                }
            }
            element => members.push(Member {
                element: element.clone(),
                separators: Vec::new(),
                blank: None,
                skip: 0,
                above: Vec::new(),
            }),
        }
    }
    (leading, members)
}

/// The path segments and the alias an import sorts by.
pub(super) fn tree_key(tree: &SyntaxNode) -> (Vec<String>, String) {
    let mut path = Vec::new();
    let mut alias = String::new();
    for child in elements(tree) {
        match child {
            SyntaxElement::Node(node) if node.kind() == IMPORT_PATH => {
                path.extend(
                    tokens(&node)
                        .iter()
                        .filter(|t| !t.kind().is_trivia() && t.kind() != DOT)
                        .map(|t| t.text().to_string()),
                );
            }
            SyntaxElement::Node(node) if node.kind() == NAME => alias = node.text().trim().into(),
            SyntaxElement::Token(token) if token.kind() == UNDERSCORE => alias = "_".into(),
            _ => {}
        }
    }
    (path, alias)
}

/// The group of an import and its key: std, dependencies, the package.
fn import_key(item: &SyntaxNode) -> (u8, Vec<String>, String) {
    let tree = item.children().find(|c| c.kind() == IMPORT_TREE);
    let (path, alias) = tree.map(|t| tree_key(&t)).unwrap_or_default();
    let group = match path.first().map(String::as_str) {
        Some("std") => 0,
        Some("pkg" | "super" | "self") => 2,
        _ => 1,
    };
    (group, path, alias)
}

impl Builder<'_> {
    fn first_info(&self, element: &SyntaxElement) -> usize {
        self.trivia.at(element.text_range().start)
    }

    fn blank_above(&self, member: &Member) -> bool {
        member
            .blank
            .unwrap_or_else(|| self.trivia.tokens[self.first_info(&member.element)].blank_above())
    }

    /// Whether the entry is copied as it is, and the regions that are off
    /// after it.
    fn verbatim_member(&mut self, member: &Member, off: &mut bool) -> bool {
        let range = member.element.text_range();
        let first = self.first_info(&member.element);
        let mut verbatim = false;
        let mut at = first;
        while at < self.trivia.tokens.len() && self.trivia.tokens[at].lo < range.end {
            for comment in self.trivia.tokens[at].lead.iter().filter(|c| c.own_line) {
                match comment.text.as_str() {
                    "// fmt: off" => {
                        *off = true;
                        verbatim = true;
                    }
                    "// fmt: on" if *off => *off = false,
                    "// fmt: on" => self.notes.unbalanced.push((comment.lo, comment.hi)),
                    _ => {}
                }
            }
            if at == first {
                verbatim = *off;
            }
            verbatim |= *off;
            at += 1;
        }
        let broken = self
            .settings
            .errors
            .iter()
            .any(|&(lo, hi)| lo <= range.end && hi >= range.start);
        let damaged = !self.settings.errors.is_empty()
            && match &member.element {
                SyntaxElement::Node(node) => node.descendants().any(|n| n.kind() == ERROR),
                SyntaxElement::Token(_) => true,
            };
        verbatim || broken || damaged
    }

    /// Copies the neighbours of a copied entry that share its line.
    fn join_lines(&self, members: &[Member], verbatim: &mut [bool]) {
        let joined = |at: usize| {
            let from = members[at].element.text_range().end as usize;
            let to = self.trivia.tokens[self.first_info(&members[at + 1].element)].lo as usize;
            from <= to && !self.text[from..to].contains('\n')
        };
        for at in 1..members.len() {
            verbatim[at] |= verbatim[at - 1] && joined(at - 1);
        }
        for at in (1..members.len()).rev() {
            verbatim[at - 1] |= verbatim[at] && joined(at - 1);
        }
    }

    /// The source from the first token of one entry to the end of another.
    fn copied(&mut self, first: &Member, last: &Member) -> DocId {
        let start = self.trivia.tokens[self.first_info(&first.element)].lo as usize;
        let mut end = last.element.text_range().end;
        if let Some(separator) = last.separators.last() {
            end = end.max(separator.text_range().end);
        }
        let after = self.trivia.at(end);
        if let Some(comment) = after
            .checked_sub(1)
            .and_then(|at| self.trivia.tokens[at].trail.last())
        {
            end = end.max(comment.hi);
        }
        let text = self.text[start..end as usize].trim_end().to_string();
        let indent = crate::trivia::line_indent(self.text, start);
        self.docs.literal(text, indent, true)
    }

    /// Sorts each run of imports and, if asked, removes repeated ones.
    fn order_imports(&mut self, members: Vec<Member>) -> Vec<Member> {
        let is_import = |m: &Member| m.element.kind() == IMPORT_ITEM;
        let mut out = Vec::new();
        let mut rest = members.into_iter().peekable();
        while let Some(member) = rest.next() {
            if !is_import(&member) {
                out.push(member);
                continue;
            }
            let mut run = vec![member];
            while let Some(next) = rest.next_if(|m| is_import(m)) {
                run.push(next);
            }
            let mut off = false;
            if run.iter().any(|m| self.verbatim_member(m, &mut off)) {
                out.extend(run);
                continue;
            }
            // A comment that an empty line parts from the first import stays
            // above the run.
            let first_blank = self.blank_above(&run[0]);
            let at = self.first_info(&run[0].element);
            let info = &self.trivia.tokens[at];
            let detached = if info.blank_before {
                info.lead.len()
            } else {
                info.lead.iter().rposition(|c| c.blank_before).unwrap_or(0)
            };
            // So does what documents the file.
            let inner = info.lead.iter().rposition(|c| c.text.starts_with("//!"));
            let detached = detached.max(inner.map_or(0, |at| at + 1));
            let comments: Vec<_> = info.lead[..detached].to_vec();
            let apart = info.blank_before || info.lead.len() > detached;
            let mut above = Vec::new();
            for comment in comments {
                if comment.blank_before && !above.is_empty() {
                    above.push(self.docs.blank());
                }
                above.push(self.docs.own_line(comment.text, comment.indent));
            }
            if !above.is_empty() && apart {
                above.push(self.docs.blank());
            }
            run[0].skip = detached;
            let start = out.len();
            let mut keyed: Vec<_> = run
                .into_iter()
                .map(|m| {
                    let node = m.element.clone().into_node().expect("an item");
                    (import_key(&node), m)
                })
                .collect();
            keyed.sort_by(|a, b| a.0.cmp(&b.0));
            let mut previous: Option<(u8, String)> = None;
            for (key, mut member) in keyed {
                let written = member
                    .element
                    .clone()
                    .into_node()
                    .map(|n| {
                        tokens(&n)
                            .iter()
                            .filter(|t| !t.kind().is_trivia() && t.kind() != SEMI)
                            .map(|t| t.text())
                            .collect::<Vec<_>>()
                            .join(" ")
                    })
                    .unwrap_or_default();
                if self.settings.fix_imports && previous.as_ref().is_some_and(|p| p.1 == written) {
                    let range = member.element.text_range();
                    let start = self.trivia.tokens[self.first_info(&member.element)].lo;
                    self.notes.duplicates.push((start, range.end));
                    if let Some(kept) = out.last_mut() {
                        self.keep_comments(&member, &mut kept.above);
                    }
                    continue;
                }
                member.blank = Some(match &previous {
                    Some((group, _)) => *group != key.0,
                    None => first_blank,
                });
                previous = Some((key.0, written));
                out.push(member);
            }
            if let Some(head) = out.get_mut(start) {
                above.append(&mut head.above);
                head.above = above;
            }
        }
        out
    }

    /// The comments of an entry that is removed.
    fn keep_comments(&mut self, member: &Member, parts: &mut Vec<DocId>) {
        let Some(node) = member.element.clone().into_node() else {
            return;
        };
        for token in tokens(&node).iter().filter(|t| !t.kind().is_trivia()) {
            let at = self.info(token);
            let info = &self.trivia.tokens[at];
            let comments: Vec<_> = info.lead.iter().chain(&info.trail).cloned().collect();
            for comment in comments {
                parts.push(self.docs.own_line(comment.text, comment.indent));
            }
        }
    }

    /// Some entries of the list of `node` alone, without the comments above
    /// the first, and where their source ends.
    pub fn units(&mut self, node: &SyntaxNode, range: Range<usize>) -> (DocId, u32) {
        let Some(mut list) = list_of(node) else {
            return (self.docs.nil(), 0);
        };
        self.following = list.units.get(range.end).cloned();
        let mut members: Vec<Member> = list.members.drain(range).collect();
        let mut end = 0;
        if let Some(last) = members.last() {
            end = last.element.text_range().end;
            if let Some(separator) = last.separators.last() {
                end = end.max(separator.text_range().end);
            }
            let after = self.trivia.at(end);
            if let Some(comment) = after
                .checked_sub(1)
                .and_then(|at| self.trivia.tokens[at].trail.last())
            {
                end = end.max(comment.hi);
            }
        }
        if let Some(first) = members.first_mut() {
            first.skip = self.trivia.tokens[self.first_info(&first.element)]
                .lead
                .len();
            first.blank = Some(false);
        }
        let parts = self.members(Vec::new(), members, list.spacing, list.after);
        (self.docs.concat(parts), end)
    }

    /// The entries of a list, each on lines of its own. A line break comes
    /// before the first.
    pub(super) fn members(
        &mut self,
        leading: Vec<SyntaxToken>,
        members: Vec<Member>,
        spacing: Spacing,
        after: After,
    ) -> Vec<DocId> {
        let mut parts = Vec::new();
        for separator in &leading {
            parts.push(self.dropped(separator));
        }
        let mut members = self.order_imports(members);
        let mut off = false;
        let mut verbatim: Vec<bool> = members
            .iter()
            .map(|m| self.verbatim_member(m, &mut off))
            .collect();
        if !self.settings.errors.is_empty() {
            self.join_lines(&members, &mut verbatim);
        }
        if spacing == Spacing::Items {
            parts.push(self.docs.items_start());
        }
        let mut at = 0;
        while at < members.len() {
            let mut end = at + 1;
            while verbatim[at] && end < members.len() && verbatim[end] {
                end += 1;
            }
            let blank = self.blank_above(&members[at]);
            let info = self.first_info(&members[at].element);
            let marked = self.marked(&members[at..end], info);
            parts.push(self.docs.hard_line());
            match spacing {
                Spacing::Items => parts.push(self.docs.anchor()),
                Spacing::Source if blank && at > 0 => parts.push(self.docs.blank()),
                Spacing::Source => {}
            }
            parts.append(&mut members[at].above);
            parts.extend(self.comments_before(info, members[at].skip, false));
            self.led.insert(self.trivia.tokens[info].lo);
            if spacing == Spacing::Items {
                parts.push(self.docs.item_start());
            }
            if verbatim[at] {
                parts.push(self.copied(&members[at], &members[end - 1]));
            } else {
                let element = members[at].element.clone();
                parts.push(self.element(&element));
                let next = members
                    .get(end)
                    .map(|m| m.element.clone())
                    .or_else(|| self.following.clone());
                let separators = std::mem::take(&mut members[at].separators);
                parts.extend(self.separators(&element, &separators, next.as_ref(), after));
            }
            if spacing == Spacing::Items {
                parts.push(self.docs.item_end(marked, blank));
            }
            at = end;
        }
        if spacing == Spacing::Items {
            parts.push(self.docs.items_end());
        }
        parts
    }

    /// Whether an entry has a doc comment or an attribute.
    fn marked(&self, members: &[Member], info: usize) -> bool {
        self.trivia.tokens[info]
            .lead
            .iter()
            .skip(members[0].skip)
            .any(|c| c.doc && !c.text.starts_with("//!"))
            || members.iter().any(|m| {
                matches!(&m.element, SyntaxElement::Node(n)
                    if n.children().any(|c| c.kind() == ATTR))
            })
    }

    fn separators(
        &mut self,
        element: &SyntaxElement,
        separators: &[SyntaxToken],
        next: Option<&SyntaxElement>,
        after: After,
    ) -> Vec<DocId> {
        let node = element.clone().into_node();
        let written = match (after, &node) {
            (After::Statement, Some(statement)) => {
                let semi = separators.iter().any(|s| s.kind() == SEMI);
                let needed = match next {
                    None => semi_matters(statement),
                    Some(SyntaxElement::Node(next)) => tokens(next)
                        .into_iter()
                        .find(|t| !t.kind().is_trivia())
                        .is_some_and(|t| continues_line(&t, self.text)),
                    Some(SyntaxElement::Token(next)) => continues_line(next, self.text),
                };
                (semi && needed).then_some(";")
            }
            // A lone `pub` or attribute joins the line after it.
            (After::Nothing, Some(entry)) if matches!(entry.kind(), VISIBILITY | ATTR) => Some(";"),
            (After::Arm, Some(arm)) => arm
                .children()
                .filter(|c| !matches!(c.kind(), ATTR | MATCH_GUARD))
                .nth(1)
                .is_some_and(|body| body.kind() != BLOCK)
                .then_some(","),
            _ => None,
        };
        let mut parts = Vec::new();
        let mut separators = separators.iter();
        if let Some(text) = written {
            parts.push(self.separator(text, separators.next()));
        }
        for separator in separators {
            parts.push(self.dropped(separator));
        }
        parts
    }
}
