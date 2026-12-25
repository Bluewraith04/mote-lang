//! The layout document and the printer that fits it into the width.
//!
//! Nodes live in one arena, so neither building nor dropping a deep document
//! uses the stack in proportion to its depth.

use mote_base::text::display_width;

/// The column limit.
pub const WIDTH: usize = mote_base::text::LINE_WIDTH;
/// Columns of one level of indentation.
pub const INDENT: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DocId(u32);

#[derive(Debug)]
enum Node {
    /// Text of a token, without a line break.
    Text(String),
    /// A separator, written ahead of a waiting trailing comment.
    Punct(&'static str),
    /// A space, written only if text follows on the line.
    Space,
    Concat(Vec<DocId>),
    Indent(DocId),
    /// A space when flat, else a line break.
    Line,
    /// Nothing when flat, else a line break.
    SoftLine,
    HardLine,
    /// A line break that leaves one empty line.
    Blank,
    Group {
        doc: DocId,
        broken: bool,
    },
    /// Printed on one line whatever the enclosing group does.
    Flat(DocId),
    IfBreak {
        broken: DocId,
        flat: DocId,
    },
    /// A comment that ends the line it is written on.
    Trailing(String),
    /// A comment on a line of its own.
    OwnLine {
        text: String,
        indent: usize,
    },
    /// Text holding line breaks; its later lines move with the first when
    /// `shift` is set.
    Literal {
        text: String,
        indent: usize,
        shift: bool,
    },
    /// As many items on each line as fit.
    Fill(Vec<DocId>),
    /// `list` on one line, else `hugged`, else `list` broken.
    Choice {
        hugged: DocId,
        list: DocId,
    },
    ItemsStart,
    ItemsEnd,
    /// Where the empty line above the item that follows goes.
    Anchor,
    ItemStart,
    ItemEnd {
        /// The item has a doc comment or an attribute.
        marked: bool,
        blank: bool,
    },
}

/// What a node writes before anything else.
#[derive(Clone, Copy, PartialEq, Eq)]
enum First {
    Nothing,
    Text,
    /// A line break that every layout keeps.
    Break,
}

/// The arena of a document.
#[derive(Default)]
pub struct Docs {
    nodes: Vec<Node>,
    /// Whether a node holds a line break that no layout can remove.
    hard: Vec<bool>,
    /// What each node writes first and whether a comment ends it.
    edges: Vec<(First, bool)>,
}

impl Docs {
    fn push(&mut self, node: Node, hard: bool) -> DocId {
        let id = DocId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.hard.push(hard);
        let edges = self.edges_of(id);
        self.edges.push(edges);
        id
    }

    pub fn is_hard(&self, id: DocId) -> bool {
        self.hard[id.0 as usize]
    }

    fn node(&self, id: DocId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    pub fn nil(&mut self) -> DocId {
        self.push(Node::Concat(Vec::new()), false)
    }

    /// Text that may hold line breaks, which are then kept as they are.
    pub fn text(&mut self, text: impl Into<String>) -> DocId {
        let text = text.into();
        if text.contains('\n') {
            return self.literal(text, 0, false);
        }
        self.push(Node::Text(text), false)
    }

    pub fn punct(&mut self, text: &'static str) -> DocId {
        self.push(Node::Punct(text), false)
    }

    pub fn space(&mut self) -> DocId {
        self.push(Node::Space, false)
    }

    /// The edges of parts in order, and whether text follows a comment.
    fn sequence(&self, parts: &[DocId]) -> ((First, bool), bool) {
        let (mut first, mut open, mut swallows) = (First::Nothing, false, false);
        for part in parts {
            let (starts, ends) = self.edges[part.0 as usize];
            swallows |= open && starts == First::Text;
            open = ends || open && starts == First::Nothing;
            if first == First::Nothing {
                first = starts;
            }
        }
        ((first, open), swallows)
    }

    fn edges_of(&self, id: DocId) -> (First, bool) {
        match self.node(id) {
            Node::Text(_) | Node::Literal { .. } => (First::Text, false),
            Node::HardLine | Node::Blank => (First::Break, false),
            Node::OwnLine { .. } => (First::Break, false),
            Node::Trailing(_) => (First::Nothing, true),
            Node::Concat(parts) | Node::Fill(parts) => self.sequence(parts).0,
            Node::Indent(doc) | Node::Flat(doc) | Node::Group { doc, .. } => {
                self.edges[doc.0 as usize]
            }
            Node::IfBreak { flat, .. } => self.edges[flat.0 as usize],
            Node::Choice { list, .. } => self.edges[list.0 as usize],
            _ => (First::Nothing, false),
        }
    }

    pub fn concat(&mut self, parts: Vec<DocId>) -> DocId {
        let swallows = self.sequence(&parts).1;
        let hard = swallows || parts.iter().any(|&p| self.is_hard(p));
        self.push(Node::Concat(parts), hard)
    }

    pub fn indent(&mut self, doc: DocId) -> DocId {
        let hard = self.is_hard(doc);
        self.push(Node::Indent(doc), hard)
    }

    pub fn line(&mut self) -> DocId {
        self.push(Node::Line, false)
    }

    pub fn soft_line(&mut self) -> DocId {
        self.push(Node::SoftLine, false)
    }

    pub fn hard_line(&mut self) -> DocId {
        self.push(Node::HardLine, true)
    }

    pub fn blank(&mut self) -> DocId {
        self.push(Node::Blank, true)
    }

    pub fn group(&mut self, doc: DocId) -> DocId {
        self.group_broken(doc, false)
    }

    /// A group that is broken if `broken` or if it holds a hard break.
    pub fn group_broken(&mut self, doc: DocId, broken: bool) -> DocId {
        let hard = self.is_hard(doc) || broken;
        self.push(Node::Group { doc, broken: hard }, hard)
    }

    pub fn flat(&mut self, doc: DocId) -> DocId {
        let hard = self.is_hard(doc);
        self.push(Node::Flat(doc), hard)
    }

    pub fn if_break(&mut self, broken: DocId, flat: DocId) -> DocId {
        let hard = self.is_hard(flat);
        self.push(Node::IfBreak { broken, flat }, hard)
    }

    pub fn trailing(&mut self, text: String) -> DocId {
        self.push(Node::Trailing(text), false)
    }

    pub fn own_line(&mut self, text: String, indent: usize) -> DocId {
        self.push(Node::OwnLine { text, indent }, true)
    }

    pub fn literal(&mut self, text: String, indent: usize, shift: bool) -> DocId {
        self.push(
            Node::Literal {
                text,
                indent,
                shift,
            },
            true,
        )
    }

    pub fn fill(&mut self, items: Vec<DocId>) -> DocId {
        let swallows = self.sequence(&items).1;
        let hard = swallows || items.iter().any(|&p| self.is_hard(p));
        self.push(Node::Fill(items), hard)
    }

    pub fn choice(&mut self, hugged: DocId, list: DocId) -> DocId {
        let hard = self.is_hard(list);
        self.push(Node::Choice { hugged, list }, hard)
    }

    pub fn items_start(&mut self) -> DocId {
        self.push(Node::ItemsStart, false)
    }

    pub fn items_end(&mut self) -> DocId {
        self.push(Node::ItemsEnd, false)
    }

    pub fn anchor(&mut self) -> DocId {
        self.push(Node::Anchor, false)
    }

    pub fn item_start(&mut self) -> DocId {
        self.push(Node::ItemStart, false)
    }

    pub fn item_end(&mut self, marked: bool, blank: bool) -> DocId {
        self.push(Node::ItemEnd { marked, blank }, false)
    }

    /// The document printed from column `indent`.
    pub fn print(&self, root: DocId, indent: usize) -> String {
        let mut printer = Printer::new(self);
        printer.run(root, indent, Mode::Break);
        printer.finish()
    }

    /// The document on one line, or `None` if it holds a hard break.
    pub fn print_flat(&self, root: DocId) -> Option<String> {
        if self.is_hard(root) {
            return None;
        }
        let mut printer = Printer::new(self);
        printer.run(root, 0, Mode::Flat);
        Some(printer.finish())
    }
}

/// Moves every line after the first by `delta` columns, or none of them if one
/// has too few spaces to lose.
pub fn shift_lines(text: &str, delta: isize) -> String {
    let spaces = |line: &str| line.len() - line.trim_start_matches(' ').len();
    let short = |line: &str| !line.trim().is_empty() && (spaces(line) as isize) < -delta;
    if delta == 0 || text.split('\n').skip(1).any(short) {
        return text.to_string();
    }
    let mut lines = text.split('\n');
    let mut out = lines.next().unwrap_or("").to_string();
    for line in lines {
        out.push('\n');
        if line.trim().is_empty() {
            out.push_str(line);
        } else if delta > 0 {
            out.push_str(&" ".repeat(delta as usize));
            out.push_str(line);
        } else {
            out.push_str(&line[(-delta) as usize..]);
        }
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Flat,
    Break,
}

#[derive(Clone, Copy)]
enum Cmd {
    Doc(usize, Mode, DocId),
    /// The separator before an item of a fill that is broken.
    FillGap(DocId),
    Space,
}

/// The empty lines between the items of one list.
#[derive(Default)]
struct Items {
    started: bool,
    previous_tall: bool,
    anchor: usize,
    start: usize,
}

struct Printer<'a> {
    docs: &'a Docs,
    out: String,
    /// Columns written on the current line.
    column: usize,
    /// Spaces that start the current line.
    line_indent: usize,
    /// Whether the current line holds text.
    used: bool,
    space: bool,
    /// The trailing comment of the current line, held until the line ends.
    comment: Option<String>,
    /// A comment took the current line, so text starts another.
    closed: bool,
    items: Vec<Items>,
}

impl<'a> Printer<'a> {
    fn new(docs: &'a Docs) -> Printer<'a> {
        Printer {
            docs,
            out: String::new(),
            column: 0,
            line_indent: 0,
            used: false,
            space: false,
            comment: None,
            closed: false,
            items: Vec::new(),
        }
    }

    fn finish(mut self) -> String {
        self.flush_comment();
        self.out
    }

    fn flush_comment(&mut self) {
        if let Some(comment) = self.comment.take() {
            if self.used {
                self.out.push(' ');
            }
            self.out.push_str(&comment);
            self.used = true;
        }
    }

    /// Ends the current line, if it holds anything.
    fn newline(&mut self) {
        self.flush_comment();
        if self.used {
            self.out.push('\n');
        }
        self.used = false;
        self.space = false;
        self.closed = false;
        self.column = 0;
    }

    fn write(&mut self, indent: usize, text: &str) {
        if !self.used {
            self.out.extend(std::iter::repeat_n(' ', indent));
            self.column = indent;
            self.line_indent = indent;
            self.used = true;
        } else if self.space {
            self.out.push(' ');
            self.column += 1;
        }
        self.space = false;
        self.out.push_str(text);
        self.column += display_width(text);
    }

    fn text(&mut self, indent: usize, text: &str) {
        if self.closed || self.comment.is_some() {
            self.newline();
        }
        self.write(indent, text);
    }

    fn literal(&mut self, indent: usize, text: &str, old: usize, shift: bool) {
        let first = text.split('\n').next().unwrap_or("");
        self.text(indent, first);
        let delta = if shift {
            self.line_indent as isize - old as isize
        } else {
            0
        };
        let moved = shift_lines(text, delta);
        let rest = &moved[first.len()..];
        self.out.push_str(rest);
        if let Some(last) = rest.rsplit('\n').next()
            && rest.contains('\n')
        {
            self.column = display_width(last);
            self.line_indent = last.len() - last.trim_start_matches(' ').len();
        }
    }

    fn current_column(&self, indent: usize) -> usize {
        match (self.used, self.space) {
            (false, _) => indent,
            (true, false) => self.column,
            (true, true) => self.column + 1,
        }
    }

    /// Whether `doc` in `mode`, and what follows it up to the next line break,
    /// stays within the width.
    fn fits(&self, indent: usize, mode: Mode, doc: DocId, rest: &[Cmd]) -> bool {
        let Some(mut room) = WIDTH.checked_sub(self.current_column(indent)) else {
            return false;
        };
        let mut stack = vec![(mode, doc)];
        let mut later = rest.iter().rev();
        let take = |room: &mut usize, width: usize| match room.checked_sub(width) {
            Some(left) => {
                *room = left;
                true
            }
            None => false,
        };
        loop {
            let Some((mode, id)) = stack.pop() else {
                match later.next() {
                    Some(&Cmd::Doc(_, mode, id)) => stack.push((mode, id)),
                    Some(&Cmd::Space) => {
                        if !take(&mut room, 1) {
                            return false;
                        }
                    }
                    Some(&Cmd::FillGap(_)) | None => return true,
                }
                continue;
            };
            let width = match self.docs.node(id) {
                Node::Text(text) => display_width(text),
                Node::Punct(text) => text.len(),
                Node::Space => 1,
                Node::Line if mode == Mode::Flat => 1,
                Node::SoftLine if mode == Mode::Flat => 0,
                Node::Line | Node::SoftLine | Node::HardLine | Node::Blank => return true,
                Node::OwnLine { .. } => return true,
                Node::Literal { text, .. } => {
                    return take(
                        &mut room,
                        display_width(text.split('\n').next().unwrap_or("")),
                    );
                }
                Node::Concat(parts) => {
                    stack.extend(parts.iter().rev().map(|&p| (mode, p)));
                    0
                }
                Node::Fill(items) => {
                    stack.extend(items.iter().rev().map(|&p| (mode, p)));
                    items.len().saturating_sub(1)
                }
                Node::Indent(doc) => {
                    stack.push((mode, *doc));
                    0
                }
                Node::Group { doc, broken } => {
                    stack.push((if *broken { Mode::Break } else { mode }, *doc));
                    0
                }
                Node::Flat(doc) => {
                    stack.push((Mode::Flat, *doc));
                    0
                }
                Node::IfBreak { broken, flat } => {
                    stack.push((mode, if mode == Mode::Break { *broken } else { *flat }));
                    0
                }
                Node::Choice { list, .. } => {
                    stack.push((mode, *list));
                    0
                }
                Node::Trailing(_)
                | Node::ItemsStart
                | Node::ItemsEnd
                | Node::Anchor
                | Node::ItemStart
                | Node::ItemEnd { .. } => 0,
            };
            if !take(&mut room, width) {
                return false;
            }
        }
    }

    fn run(&mut self, root: DocId, indent: usize, mode: Mode) {
        let docs = self.docs;
        let mut stack = vec![Cmd::Doc(indent, mode, root)];
        while let Some(cmd) = stack.pop() {
            let (indent, mode, id) = match cmd {
                Cmd::Doc(indent, mode, id) => (indent, mode, id),
                Cmd::Space => {
                    self.space = true;
                    continue;
                }
                Cmd::FillGap(next) => {
                    // The space, the item and the comma after it.
                    let width = docs.print_flat(next).map(|t| display_width(&t));
                    match width {
                        Some(width) if self.column + width < WIDTH => self.space = true,
                        _ => self.newline(),
                    }
                    continue;
                }
            };
            match docs.node(id) {
                Node::Text(text) => self.text(indent, text),
                Node::Punct(text) => {
                    if self.closed {
                        self.newline();
                    }
                    self.space = false;
                    self.write(indent, text);
                }
                Node::Space => self.space = true,
                Node::Concat(parts) => {
                    stack.extend(parts.iter().rev().map(|&p| Cmd::Doc(indent, mode, p)));
                }
                Node::Indent(doc) => stack.push(Cmd::Doc(indent + INDENT, mode, *doc)),
                Node::Line if mode == Mode::Flat => self.space = true,
                Node::SoftLine if mode == Mode::Flat => {}
                Node::Line | Node::SoftLine | Node::HardLine => self.newline(),
                Node::Blank => {
                    self.newline();
                    if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                        self.out.push('\n');
                    }
                }
                Node::Group { doc, broken } => {
                    let next = if *broken {
                        Mode::Break
                    } else if mode == Mode::Flat || self.fits(indent, Mode::Flat, *doc, &stack) {
                        Mode::Flat
                    } else {
                        Mode::Break
                    };
                    stack.push(Cmd::Doc(indent, next, *doc));
                }
                Node::Flat(doc) => stack.push(Cmd::Doc(indent, Mode::Flat, *doc)),
                Node::IfBreak { broken, flat } => {
                    let chosen = if mode == Mode::Break { *broken } else { *flat };
                    stack.push(Cmd::Doc(indent, mode, chosen));
                }
                Node::Trailing(text) => {
                    if self.comment.is_some() || self.closed {
                        self.newline();
                    }
                    if self.used {
                        self.comment = Some(text.clone());
                    } else {
                        self.write(indent, text);
                        self.closed = true;
                    }
                }
                Node::OwnLine { text, indent: old } => {
                    self.newline();
                    if text.contains('\n') {
                        self.literal(indent, text, *old, true);
                    } else {
                        self.text(indent, text);
                    }
                    self.closed = true;
                }
                Node::Literal {
                    text,
                    indent: old,
                    shift,
                } => self.literal(indent, text, *old, *shift),
                Node::Fill(items) => {
                    for (at, &item) in items.iter().enumerate().rev() {
                        stack.push(Cmd::Doc(indent, mode, item));
                        if at > 0 {
                            stack.push(match mode {
                                Mode::Break => Cmd::FillGap(item),
                                Mode::Flat => Cmd::Space,
                            });
                        }
                    }
                }
                Node::Choice { hugged, list } => {
                    let Node::Group { doc, broken } = *docs.node(*list) else {
                        stack.push(Cmd::Doc(indent, mode, *list));
                        continue;
                    };
                    let flat =
                        mode == Mode::Flat || !broken && self.fits(indent, Mode::Flat, doc, &stack);
                    let chosen = if flat {
                        Cmd::Doc(indent, Mode::Flat, doc)
                    } else if self.fits(indent, Mode::Break, *hugged, &stack) {
                        Cmd::Doc(indent, Mode::Break, *hugged)
                    } else {
                        Cmd::Doc(indent, Mode::Break, doc)
                    };
                    stack.push(chosen);
                }
                Node::ItemsStart => self.items.push(Items::default()),
                Node::ItemsEnd => {
                    self.items.pop();
                }
                Node::Anchor => {
                    self.newline();
                    let at = self.out.len();
                    if let Some(items) = self.items.last_mut() {
                        items.anchor = at;
                    }
                }
                Node::ItemStart => {
                    let at = self.out.len();
                    if let Some(items) = self.items.last_mut() {
                        items.start = at;
                    }
                }
                Node::ItemEnd { marked, blank } => {
                    if let Some(items) = self.items.last_mut() {
                        let tall = *marked || self.out[items.start..].trim().contains('\n');
                        let wanted = items.started && (tall || items.previous_tall || *blank);
                        if wanted && !self.out[..items.anchor].ends_with("\n\n") {
                            self.out.insert(items.anchor, '\n');
                        }
                        items.started = true;
                        items.previous_tall = tall;
                    }
                }
            }
        }
    }
}
