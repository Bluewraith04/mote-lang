//! Statements and expressions.

use mote_syntax::SyntaxKind::{self, *};
use mote_syntax::{SyntaxElement, SyntaxNode, SyntaxToken};

use super::members::{After, Spacing};
use super::{Builder, ListStyle, delimited, elements};
use crate::doc::DocId;
use crate::trivia::{Comment, tokens};

/// Operators of one level break together.
fn level(kind: SyntaxKind) -> u8 {
    match kind {
        STAR | SLASH | PERCENT => 12,
        PLUS | MINUS => 11,
        SHL | SHR => 10,
        AMP => 9,
        CARET => 8,
        PIPE => 7,
        QUESTION2 => 6,
        AMP2 => 4,
        PIPE2 => 3,
        _ => 5,
    }
}

fn operator(node: &SyntaxNode) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(SyntaxElement::into_token)
        .find(|t| !t.kind().is_trivia())
}

fn is_postfix(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        CALL_EXPR | METHOD_CALL | FIELD_EXPR | OPT_CHAIN_EXPR | INDEX_EXPR | TRY_EXPR | UNWRAP_EXPR
    )
}

/// The postfix nodes over a root, innermost first.
fn chain_of(node: &SyntaxNode) -> (SyntaxNode, Vec<SyntaxNode>) {
    let mut links = Vec::new();
    let mut at = node.clone();
    while is_postfix(at.kind()) {
        let Some(inner) = elements(&at).first().and_then(|e| e.clone().into_node()) else {
            break;
        };
        links.push(at);
        at = inner;
    }
    links.reverse();
    (at, links)
}

/// Whether the value after `=` or `=>` stays on that line and breaks inside.
fn stays(element: &SyntaxElement) -> bool {
    let SyntaxElement::Node(node) = element else {
        return true;
    };
    match node.kind() {
        BLOCK | IF_EXPR | MATCH_EXPR | LOOP_EXPR | WHILE_EXPR | FOR_EXPR | WITH_EXPR
        | SCOPE_EXPR | UNSAFE_EXPR | SPAWN_EXPR | COMPTIME_EXPR | CLOSURE | STRUCT_LIT
        | ARRAY_EXPR | REPEAT_EXPR | MAP_EXPR | TUPLE_EXPR | PAREN_EXPR | BUILTIN_CALL => true,
        LITERAL | FSTRING_EXPR => node
            .green()
            .tokens()
            .any(|t| !t.kind().is_trivia() && t.text().contains('\n')),
        k if is_postfix(k) => chain_of(node)
            .1
            .iter()
            .any(|l| matches!(l.kind(), CALL_EXPR | METHOD_CALL)),
        _ => false,
    }
}

/// The argument a call is printed around, if it can be.
fn hugs(list: &SyntaxNode) -> bool {
    let Some(mut last) = list.children().last() else {
        return false;
    };
    if last.kind() == NAMED_ARG
        && let Some(value) = last.children().last()
    {
        last = value;
    }
    match last.kind() {
        SCOPE_EXPR | UNSAFE_EXPR | STRUCT_LIT | MAP_EXPR => true,
        CLOSURE => last.children().last().is_some_and(|b| b.kind() == BLOCK),
        _ => false,
    }
}

/// The elements of a block without the `;` before its first statement.
fn one_line_parts(node: &SyntaxNode) -> Vec<SyntaxElement> {
    let mut parts = elements(node);
    while parts.get(1).is_some_and(|e| e.kind() == SEMI) {
        parts.remove(1);
    }
    parts
}

/// Whether a comment stands anywhere inside the node.
fn holds_comment(node: &SyntaxNode) -> bool {
    node.green().tokens().any(|t| {
        matches!(
            t.kind(),
            LINE_COMMENT | BLOCK_COMMENT | DOC_COMMENT | INNER_DOC_COMMENT
        )
    })
}

/// Whether the entries of an array or a tuple fill their lines.
fn fills(parts: &[SyntaxElement]) -> bool {
    let entries: Vec<&SyntaxNode> = parts
        .iter()
        .filter_map(|e| match e {
            SyntaxElement::Node(node) => Some(node),
            SyntaxElement::Token(_) => None,
        })
        .collect();
    let literal = |node: &SyntaxNode| match node.kind() {
        LITERAL => node.first_token(),
        PREFIX_EXPR => node
            .children()
            .find(|c| c.kind() == LITERAL)
            .and_then(|c| c.first_token()),
        _ => None,
    };
    let found: Option<Vec<SyntaxToken>> = entries.iter().map(|n| literal(n)).collect();
    found.is_some_and(|tokens| {
        tokens.len() >= 10
            && (tokens.iter().all(|t| matches!(t.kind(), INT | FLOAT))
                || entries.iter().all(|n| n.text().trim().len() <= 8))
    })
}

impl Builder<'_> {
    pub(super) fn expression(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        match node.kind() {
            BLOCK => {
                let argument = node.parent().is_some_and(|p| p.kind() == CONST_ARG);
                self.block(node, argument)
            }
            LET_STMT | EXPR_STMT => {
                let mut out = Vec::new();
                let rest = self.attributes(parts, true, &mut out);
                out.push(self.spaced(rest));
                self.docs.concat(out)
            }
            MATCH_ARM => self.arm(parts),
            TUPLE_EXPR | ARRAY_EXPR => {
                let style = ListStyle {
                    keep_one: node.kind() == TUPLE_EXPR,
                    fill: fills(parts) && !holds_comment(node),
                    ..ListStyle::default()
                };
                let (open, close) = if node.kind() == TUPLE_EXPR {
                    (L_PAREN, R_PAREN)
                } else {
                    (L_BRACKET, R_BRACKET)
                };
                self.listed(parts, open, close, style)
            }
            REPEAT_EXPR => self.bracketed_type(parts),
            PAREN_EXPR | RANGE_EXPR | STRUCT_LIT_BASE | EMPTY_STMT => self.glued(parts),
            MAP_EXPR => {
                if parts.iter().any(|e| e.kind() == MAP_ENTRY) {
                    self.listed(parts, L_BRACE, R_BRACE, ListStyle::default())
                } else {
                    self.glued(parts)
                }
            }
            STRUCT_LIT => {
                let style = ListStyle {
                    pad: true,
                    ..ListStyle::default()
                };
                self.listed(parts, L_BRACE, R_BRACE, style)
            }
            ARG_LIST => self.arguments(node, parts),
            CLOSURE => self.closure(parts),
            IF_EXPR => self.if_expr(node),
            WHILE_EXPR => {
                let mut out = Vec::new();
                for element in parts {
                    match element {
                        SyntaxElement::Node(n) if n.kind() == LABEL => {
                            out.push(self.node(n));
                            out.push(self.docs.space());
                        }
                        SyntaxElement::Token(t) => {
                            out.push(self.token(t));
                            out.push(self.docs.space());
                        }
                        SyntaxElement::Node(n) if n.kind() == BLOCK => out.push(self.node(n)),
                        SyntaxElement::Node(n) => out.push(self.condition(n)),
                    }
                }
                self.docs.concat(out)
            }
            MATCH_EXPR => {
                let brace = parts
                    .iter()
                    .position(|e| e.kind() == L_BRACE)
                    .unwrap_or(parts.len());
                let head = self.spaced(&parts[..brace]);
                if brace == parts.len() {
                    return head;
                }
                let space = self.docs.space();
                let body = self.braces(&parts[brace..], Spacing::Source, After::Arm);
                self.docs.concat(vec![head, space, body])
            }
            BINARY_EXPR | COND_CHAIN => {
                let chain = self.chain(node);
                self.docs.group(chain)
            }
            ASSIGN_EXPR => self.assignment(parts),
            BUILTIN_CALL => self.glued(parts),
            FSTRING_EXPR => self.fstring(node, parts),
            k if is_postfix(k) => self.postfix(node),
            _ => self.spaced(parts),
        }
    }

    /// The value after an operator: beside it, or on a line of its own.
    pub(super) fn after_operator(&mut self, token: &SyntaxToken, rest: &[SyntaxElement]) -> DocId {
        let mut out = vec![self.token(token)];
        let Some((value, others)) = rest.split_first() else {
            return self.docs.concat(out);
        };
        let written = self.element(value);
        if stays(value) {
            out.push(self.docs.space());
            out.push(written);
        } else {
            let line = self.docs.line();
            let inner = self.docs.concat(vec![line, written]);
            let inner = self.docs.indent(inner);
            out.push(self.docs.group(inner));
        }
        if !others.is_empty() {
            out.push(self.docs.space());
            out.push(self.spaced(others));
        }
        self.docs.concat(out)
    }

    fn assignment(&mut self, parts: &[SyntaxElement]) -> DocId {
        let Some(at) = parts
            .iter()
            .position(|e| matches!(e, SyntaxElement::Token(t) if t.kind().is_assign()))
        else {
            return self.spaced(parts);
        };
        let SyntaxElement::Token(token) = &parts[at] else {
            return self.spaced(parts);
        };
        let target = self.spaced(&parts[..at]);
        let space = self.docs.space();
        let value = self.after_operator(token, &parts[at + 1..]);
        self.docs.concat(vec![target, space, value])
    }

    /// A block; `inline` lets one expression share a line with its braces.
    fn block(&mut self, node: &SyntaxNode, inline: bool) -> DocId {
        let mut parts = elements(node);
        if inline && self.fits_one_line(node) {
            parts = one_line_parts(node);
            let block = self.one_line(&parts);
            return self.docs.group(block);
        }
        self.braces(&parts, Spacing::Source, After::Statement)
    }

    /// Whether a block holds one expression and no comment.
    fn fits_one_line(&self, node: &SyntaxNode) -> bool {
        let parts = one_line_parts(node);
        let [
            _,
            SyntaxElement::Node(statement),
            SyntaxElement::Token(close),
        ] = parts.as_slice()
        else {
            return false;
        };
        let range = node.text_range();
        let from = self.trivia.at(range.start);
        let to = self.info(close);
        statement.kind() == EXPR_STMT
            && !statement.children().any(|c| c.kind() == ATTR)
            && (from..=to).all(|i| {
                let info = &self.trivia.tokens[i];
                (i == from || info.lead.is_empty()) && (i == to || info.trail.is_empty())
            })
    }

    /// `{ expr }`, which breaks when the group around it does.
    fn one_line(&mut self, parts: &[SyntaxElement]) -> DocId {
        let open = self.element(&parts[0]);
        let first = self.docs.line();
        let statement = self.element(&parts[1]);
        let inside = self.docs.concat(vec![first, statement]);
        let inside = self.docs.indent(inside);
        let last = self.docs.line();
        let close = self.element(&parts[2]);
        self.docs.concat(vec![open, inside, last, close])
    }

    /// A condition and what separates it from the brace after it.
    fn condition(&mut self, node: &SyntaxNode) -> DocId {
        if matches!(node.kind(), BINARY_EXPR | COND_CHAIN) {
            // The brace takes a line of its own only when the condition breaks.
            let chain = self.chain(node);
            let line = self.docs.line();
            let whole = self.docs.concat(vec![chain, line]);
            self.docs.group(whole)
        } else {
            let value = self.node(node);
            let space = self.docs.space();
            self.docs.concat(vec![value, space])
        }
    }

    /// Operands joined by operators of one level, each ending its line when
    /// they break.
    fn chain(&mut self, node: &SyntaxNode) -> DocId {
        let own = match node.kind() {
            BINARY_EXPR => operator(node).map_or(0, |t| level(t.kind())),
            _ => level(AMP2),
        };
        let mut flat = Vec::new();
        let mut stack: Vec<SyntaxElement> = elements(node);
        stack.reverse();
        while let Some(element) = stack.pop() {
            match &element {
                SyntaxElement::Node(n)
                    if n.kind() == BINARY_EXPR
                        && operator(n).is_some_and(|t| level(t.kind()) == own) =>
                {
                    stack.extend(elements(n).into_iter().rev());
                }
                _ => flat.push(element),
            }
        }
        let mut first = Vec::new();
        let mut rest = Vec::new();
        for element in &flat {
            match element {
                SyntaxElement::Token(token) => {
                    rest.push(self.docs.space());
                    rest.push(self.token(token));
                    rest.push(self.docs.line());
                }
                SyntaxElement::Node(n) if rest.is_empty() => first.push(self.node(n)),
                SyntaxElement::Node(n) => rest.push(self.node(n)),
            }
        }
        let rest = self.docs.concat(rest);
        first.push(self.docs.indent(rest));
        self.docs.concat(first)
    }

    fn arguments(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        let Some(list) = delimited(parts, L_PAREN, R_PAREN) else {
            return self.spaced(parts);
        };
        let hug = !holds_comment(node) && hugs(node);
        let entries = self.entries(&list.inner);
        let docs: Vec<DocId> = entries.iter().map(|e| e.doc).collect();
        let whole = self.list(
            &list.open,
            entries,
            list.close.as_ref(),
            ListStyle::default(),
        );
        let Some((last, earlier)) = docs.split_last() else {
            return whole;
        };
        if !hug || earlier.iter().any(|&d| self.docs.is_hard(d)) {
            return whole;
        }
        let open = self.token(&list.open);
        let mut hugged = vec![open];
        for &doc in earlier {
            hugged.push(self.docs.flat(doc));
            hugged.push(self.docs.punct(","));
            hugged.push(self.docs.space());
        }
        hugged.push(*last);
        let close = self.closer(list.close.as_ref()).1;
        hugged.push(close);
        let hugged = self.docs.concat(hugged);
        self.docs.choice(hugged, whole)
    }

    fn closure(&mut self, parts: &[SyntaxElement]) -> DocId {
        let mut out = Vec::new();
        let rest = if parts.first().is_some_and(|e| e.kind() == PIPE2) {
            out.push(self.element(&parts[0]));
            &parts[1..]
        } else {
            let close = parts.iter().skip(1).position(|e| e.kind() == PIPE);
            let Some(close) = close.map(|at| at + 1) else {
                return self.spaced(parts);
            };
            let (Some(open), Some(end)) = (
                parts[0].clone().into_token(),
                parts[close].clone().into_token(),
            ) else {
                return self.spaced(parts);
            };
            let entries = self.entries(&parts[1..close]);
            out.push(self.list(&open, entries, Some(&end), ListStyle::default()));
            &parts[close + 1..]
        };
        for element in rest {
            out.push(self.docs.space());
            out.push(match element {
                SyntaxElement::Node(n) if n.kind() == BLOCK => self.block(n, true),
                other => self.element(other),
            });
        }
        self.docs.concat(out)
    }

    fn arm(&mut self, parts: &[SyntaxElement]) -> DocId {
        let mut out = Vec::new();
        let rest = self.attributes(parts, true, &mut out);
        let Some(arrow) = rest.iter().position(|e| e.kind() == FAT_ARROW) else {
            out.push(self.spaced(rest));
            return self.docs.concat(out);
        };
        out.push(self.spaced(&rest[..arrow]));
        out.push(self.docs.space());
        match (&rest[arrow], rest.get(arrow + 1)) {
            (SyntaxElement::Token(token), Some(SyntaxElement::Node(body)))
                if body.kind() == BLOCK =>
            {
                out.push(self.token(token));
                out.push(self.docs.space());
                out.push(self.block(body, true));
            }
            (SyntaxElement::Token(token), _) => {
                out.push(self.after_operator(token, &rest[arrow + 1..]));
            }
            _ => {}
        }
        self.docs.concat(out)
    }

    fn if_expr(&mut self, node: &SyntaxNode) -> DocId {
        self.move_comments_into_else(node);
        let mut outer = node.parent();
        while outer.as_ref().is_some_and(|p| p.kind() == COMPTIME_EXPR) {
            outer = outer.and_then(|p| p.parent());
        }
        let statement = outer.is_some_and(|p| matches!(p.kind(), EXPR_STMT | BLOCK));
        let mut inline = !statement;
        let mut at = Some(node.clone());
        while let Some(next) = at {
            inline &= next
                .children()
                .filter(|c| c.kind() == BLOCK)
                .enumerate()
                // The first child may be the condition.
                .all(|(i, block)| i > 1 || self.fits_one_line(&block));
            at = next.children().skip(1).find(|c| c.kind() == IF_EXPR);
        }
        // A lone `if` with no `else` is never on one line with its body.
        inline &= node.children_with_tokens().any(|e| e.kind() == KW_ELSE);
        let mut out = Vec::new();
        let mut current = Some(node.clone());
        while let Some(next) = current.take() {
            let parts = elements(&next);
            let mut seen_block = false;
            for (i, element) in parts.iter().enumerate() {
                match element {
                    SyntaxElement::Token(token) => {
                        if token.kind() == KW_ELSE {
                            out.push(self.docs.space());
                        }
                        out.push(self.token(token));
                        out.push(self.docs.space());
                    }
                    SyntaxElement::Node(n) if i == 1 => out.push(self.condition(n)),
                    SyntaxElement::Node(n) if n.kind() == IF_EXPR && seen_block => {
                        self.move_comments_into_else(n);
                        current = Some(n.clone());
                    }
                    SyntaxElement::Node(n) if n.kind() == BLOCK => {
                        seen_block = true;
                        let parts = if inline {
                            one_line_parts(n)
                        } else {
                            elements(n)
                        };
                        out.push(if inline {
                            self.one_line(&parts)
                        } else {
                            self.braces(&parts, Spacing::Source, After::Statement)
                        });
                    }
                    SyntaxElement::Node(n) => out.push(self.node(n)),
                }
            }
        }
        let whole = self.docs.concat(out);
        if inline {
            self.docs.group(whole)
        } else {
            whole
        }
    }

    /// Comments between `}` and `else`, or after `else`, start the block that
    /// follows.
    fn move_comments_into_else(&mut self, node: &SyntaxNode) {
        let parts = elements(node);
        let Some(at) = parts.iter().position(|e| e.kind() == KW_ELSE) else {
            return;
        };
        let (Some(SyntaxElement::Token(word)), Some(SyntaxElement::Node(mut block))) =
            (parts.get(at).cloned(), parts.get(at + 1).cloned())
        else {
            return;
        };
        if block.kind() == IF_EXPR {
            let Some(inner) = elements(&block)
                .into_iter()
                .skip(2)
                .find_map(|e| e.into_node().filter(|n| n.kind() == BLOCK))
            else {
                return;
            };
            block = inner;
        }
        let Some(SyntaxElement::Token(open)) = elements(&block).first().cloned() else {
            return;
        };
        let word = self.info(&word);
        let open = self.info(&open);
        if word == 0 {
            return;
        }
        let mut moved: Vec<Comment> = Vec::new();
        moved.append(&mut self.trivia.tokens[word - 1].trail);
        moved.append(&mut self.trivia.tokens[word].lead);
        moved.append(&mut self.trivia.tokens[word].trail);
        if moved.is_empty() {
            return;
        }
        for comment in &mut moved {
            comment.own_line = true;
        }
        let target = open + 1;
        moved.append(&mut self.trivia.tokens[target].lead);
        self.trivia.tokens[target].lead = moved;
    }

    fn postfix(&mut self, node: &SyntaxNode) -> DocId {
        let (root, links) = chain_of(node);
        let written = root.green().tokens().filter(|t| !t.kind().is_trivia());
        // Five tokens are longer than four bytes.
        let short = written.take(5).map(|t| t.text().len()).sum::<usize>() <= 4;
        let is_call = |i: usize| {
            links[i].kind() == METHOD_CALL
                || links[i].kind() == OPT_CHAIN_EXPR
                    && links.get(i + 1).is_some_and(|l| l.kind() == CALL_EXPR)
        };
        let calls = (0..links.len()).filter(|&i| is_call(i)).count();
        // Whether a line may start with the dot of a link.
        let breakable = |link: &SyntaxNode| {
            matches!(link.kind(), METHOD_CALL | FIELD_EXPR | OPT_CHAIN_EXPR)
                && elements(link)
                    .get(2)
                    .and_then(|e| e.clone().into_node())
                    .and_then(|n| n.first_token())
                    .is_some_and(|t| !t.text().starts_with(char::is_uppercase))
        };
        let mut head = vec![self.node(&root)];
        let mut units: Vec<Vec<DocId>> = Vec::new();
        let mut previous = None;
        for link in &links {
            let parts = elements(link);
            let mut out = Vec::new();
            let marker = parts.get(1).map(SyntaxElement::kind);
            if previous == Some(TRY_EXPR) && matches!(marker, Some(QUESTION | DOT)) {
                out.push(self.docs.space());
            }
            previous = Some(link.kind());
            out.push(self.glued(&parts[1.min(parts.len())..]));
            if calls >= 2 && breakable(link) {
                units.push(out);
            } else if let Some(unit) = units.last_mut() {
                unit.extend(out);
            } else {
                head.extend(out);
            }
        }
        if short && !units.is_empty() {
            head.extend(units.remove(0));
        }
        if units.is_empty() {
            return self.docs.concat(head);
        }
        let mut whole = head.clone();
        let mut broken = head;
        let mut lines = Vec::new();
        for unit in &units {
            lines.push(self.docs.soft_line());
            let unit = self.docs.concat(unit.clone());
            lines.push(unit);
            whole.push(unit);
        }
        let lines = self.docs.concat(lines);
        broken.push(self.docs.indent(lines));
        let broken = self.docs.concat(broken);
        let group = self.docs.group(broken);
        let last_hugs = links
            .last()
            .is_some_and(|link| link.children().any(|c| c.kind() == ARG_LIST && hugs(&c)));
        if !last_hugs {
            return group;
        }
        // Everything up to the last arguments stays on one line.
        let count = whole.len();
        let mut hugged: Vec<DocId> = Vec::with_capacity(count);
        for (i, doc) in whole.into_iter().enumerate() {
            hugged.push(if i + 1 < count {
                self.docs.flat(doc)
            } else {
                doc
            });
        }
        if hugged[..count - 1].iter().any(|&d| self.docs.is_hard(d)) {
            return group;
        }
        let hugged = self.docs.concat(hugged);
        self.docs.choice(hugged, group)
    }

    /// An f-string never breaks; its holes are printed on one line.
    fn fstring(&mut self, node: &SyntaxNode, parts: &[SyntaxElement]) -> DocId {
        let mut text = String::new();
        for element in parts {
            match element {
                SyntaxElement::Token(token) => text.push_str(token.text()),
                SyntaxElement::Node(hole) => text.push_str(&self.hole(hole)),
            }
        }
        let range = node.text_range();
        let first = self.trivia.at(range.start);
        let last = self.trivia.at(range.end).saturating_sub(1);
        let mut out = Vec::new();
        if !self.led.contains(&self.trivia.tokens[first].lo) {
            out = self.comments_before(first, 0, true);
        }
        let indent = self.trivia.tokens[first].indent;
        out.push(if text.contains('\n') {
            let shift = text.starts_with("f\"\"\"");
            self.docs.literal(text, indent, shift)
        } else {
            self.docs.text(text)
        });
        out.extend(self.comments_after(last));
        self.docs.concat(out)
    }

    /// The text of `{ expr : spec }` inside an f-string.
    fn hole(&mut self, node: &SyntaxNode) -> String {
        let source = node.text();
        let commented = tokens(node)
            .iter()
            .any(|t| matches!(t.kind(), LINE_COMMENT | BLOCK_COMMENT | DOC_COMMENT));
        let parts = elements(node);
        let (Some(SyntaxElement::Node(value)), false) = (parts.get(1), commented) else {
            return source;
        };
        let value_doc = self.node(value);
        let Some(printed) = self.docs.print_flat(value_doc) else {
            return source;
        };
        let start = node.text_range().start;
        let spec = parts
            .iter()
            .find(|e| e.kind() == COLON)
            .map_or("}", |colon| {
                &source[(colon.text_range().start - start) as usize..]
            });
        // A brace against the hole's brace would read as an escaped brace.
        let pad = if printed.starts_with('{') { " " } else { "" };
        format!("{{{pad}{printed}{pad}{spec}")
    }
}
