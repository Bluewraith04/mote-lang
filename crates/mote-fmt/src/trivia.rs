//! The significant tokens of a tree, each with the comments around it.

use mote_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken};

#[derive(Clone, Debug)]
pub struct Comment {
    /// The comment as it is printed.
    pub text: String,
    /// A comment that runs to the end of its line.
    pub line: bool,
    pub doc: bool,
    /// An empty line stands above it.
    pub blank_before: bool,
    /// No token is before it on its line.
    pub own_line: bool,
    /// Columns that start the line it is written on.
    pub indent: usize,
    pub lo: u32,
    pub hi: u32,
}

#[derive(Clone, Debug)]
pub struct Info {
    pub lo: u32,
    /// The comments above the token or before it on its line.
    pub lead: Vec<Comment>,
    /// The comments that end the line of the token.
    pub trail: Vec<Comment>,
    /// An empty line stands between the token and what is above it.
    pub blank_before: bool,
    pub indent: usize,
}

impl Info {
    /// Whether an empty line stands above the token or its first comment.
    pub fn blank_above(&self) -> bool {
        self.lead
            .first()
            .map_or(self.blank_before, |c| c.blank_before)
    }
}

/// The tokens in text order; the last entry stands for the end of the file.
pub struct Trivia {
    pub tokens: Vec<Info>,
}

/// Every token of the tree, in text order.
pub fn tokens(root: &SyntaxNode) -> Vec<SyntaxToken> {
    let mut out = Vec::new();
    let mut stack = vec![SyntaxElement::Node(root.clone())];
    while let Some(element) = stack.pop() {
        match element {
            SyntaxElement::Token(token) => out.push(token),
            SyntaxElement::Node(node) => {
                let from = stack.len();
                stack.extend(node.children_with_tokens());
                stack[from..].reverse();
            }
        }
    }
    out
}

/// A comment as it is printed: one space after `//` and no space at the ends
/// of its lines.
pub fn normalize(kind: SyntaxKind, text: &str) -> String {
    if kind == SyntaxKind::BLOCK_COMMENT {
        let lines: Vec<&str> = text.split('\n').map(str::trim_end).collect();
        return lines.join("\n");
    }
    let text = text.trim_end();
    let after = text[2..].chars().next();
    if after.is_some_and(|c| !matches!(c, ' ' | '/' | '!' | '#')) {
        format!("// {}", &text[2..])
    } else {
        text.to_string()
    }
}

/// Columns that start the line holding `at`.
pub fn line_indent(text: &str, at: usize) -> usize {
    let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
    text[start..].len() - text[start..].trim_start_matches(' ').len()
}

impl Trivia {
    pub fn new(root: &SyntaxNode, text: &str) -> Trivia {
        let mut out: Vec<Info> = Vec::new();
        let mut pending: Vec<Comment> = Vec::new();
        // Line breaks since the last token or comment, and since the last token.
        let (mut breaks, mut since_token) = (0usize, 0usize);
        let mut end = 0;
        for token in root.green().tokens() {
            let kind = token.kind();
            if matches!(kind, SyntaxKind::MISSING) {
                continue;
            }
            let lo = end;
            end += token.text().len() as u32;
            if kind == SyntaxKind::NEWLINE {
                breaks += 1;
                since_token += 1;
                continue;
            }
            if matches!(
                kind,
                SyntaxKind::LINE_COMMENT
                    | SyntaxKind::BLOCK_COMMENT
                    | SyntaxKind::DOC_COMMENT
                    | SyntaxKind::INNER_DOC_COMMENT
            ) {
                let line = kind != SyntaxKind::BLOCK_COMMENT;
                let comment = Comment {
                    text: normalize(kind, token.text()),
                    line,
                    doc: matches!(
                        kind,
                        SyntaxKind::DOC_COMMENT | SyntaxKind::INNER_DOC_COMMENT
                    ),
                    blank_before: breaks >= 2,
                    own_line: (since_token > 0 || out.is_empty())
                        && (line
                            || ends_line(text, end as usize)
                            || text[end as usize..]
                                .trim_start_matches([' ', '\t'])
                                .starts_with(['}', ')', ']', '.', ',', ';', '?'])),
                    indent: line_indent(text, lo as usize),
                    lo,
                    hi: end,
                };
                breaks = 0;
                // A comment after a token on its line ends that token, but for a
                // block comment that opens a bracket.
                let ends_line = line || ends_line(text, comment.hi as usize);
                let follows = since_token == 0;
                match out.last_mut() {
                    Some(last)
                        if follows
                            && (ends_line
                                || !text[last.lo as usize..].starts_with(['{', '(', '['])) =>
                    {
                        // One that ends its line stays the end of its line.
                        let line = line || ends_line && !comment.text.contains('\n');
                        last.trail.push(Comment { line, ..comment })
                    }
                    _ => pending.push(comment),
                }
                continue;
            }
            if kind.is_trivia() {
                continue;
            }
            out.push(Info {
                lo,
                // Comments above a separator belong to what follows it.
                lead: if matches!(kind, SyntaxKind::SEMI | SyntaxKind::COMMA)
                    && pending.iter().any(|c| c.own_line)
                {
                    Vec::new()
                } else {
                    std::mem::take(&mut pending)
                },
                trail: Vec::new(),
                blank_before: breaks >= 2,
                indent: line_indent(text, lo as usize),
            });
            (breaks, since_token) = (0, 0);
        }
        out.push(Info {
            lo: text.len() as u32,
            lead: pending,
            trail: Vec::new(),
            blank_before: breaks >= 2,
            indent: 0,
        });
        Trivia { tokens: out }
    }

    /// The place of the token that starts at `lo`, or of the next one.
    pub fn at(&self, lo: u32) -> usize {
        self.tokens
            .partition_point(|t| t.lo < lo)
            .min(self.tokens.len() - 1)
    }
}

/// Whether only space and comments follow `at` on its line.
fn ends_line(text: &str, at: usize) -> bool {
    let rest = text[at..].trim_start_matches([' ', '\t', '\r']);
    rest.is_empty() || rest.starts_with('\n') || rest.starts_with("//")
}
