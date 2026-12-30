//! Cursors over a green tree that know their parent and offset.

use std::fmt;
use std::fmt::Write;
use std::ops::Range;
use std::rc::Rc;

use crate::green::{Green, GreenNode, GreenToken};
use crate::kind::SyntaxKind;

struct Data {
    green: GreenNode,
    parent: Option<SyntaxNode>,
    offset: u32,
    index: usize,
}

// The parent chain can be longer than the stack.
impl Drop for Data {
    fn drop(&mut self) {
        let mut parent = self.parent.take();
        while let Some(SyntaxNode(node)) = parent {
            parent = Rc::into_inner(node).and_then(|mut data| data.parent.take());
        }
    }
}

#[derive(Clone)]
pub struct SyntaxNode(Rc<Data>);

#[derive(Clone)]
pub struct SyntaxToken {
    green: GreenToken,
    parent: SyntaxNode,
    offset: u32,
    index: usize,
}

#[derive(Clone, Debug)]
pub enum SyntaxElement {
    Node(SyntaxNode),
    Token(SyntaxToken),
}

/// Entering or leaving a node in a walk.
#[derive(Clone, Debug)]
pub enum WalkEvent {
    Enter(SyntaxNode),
    Leave(SyntaxNode),
}

impl SyntaxElement {
    pub fn kind(&self) -> SyntaxKind {
        match self {
            SyntaxElement::Node(node) => node.kind(),
            SyntaxElement::Token(token) => token.kind(),
        }
    }

    pub fn text_range(&self) -> Range<u32> {
        match self {
            SyntaxElement::Node(node) => node.text_range(),
            SyntaxElement::Token(token) => token.text_range(),
        }
    }

    pub fn into_node(self) -> Option<SyntaxNode> {
        match self {
            SyntaxElement::Node(node) => Some(node),
            SyntaxElement::Token(_) => None,
        }
    }

    pub fn into_token(self) -> Option<SyntaxToken> {
        match self {
            SyntaxElement::Token(token) => Some(token),
            SyntaxElement::Node(_) => None,
        }
    }
}

impl SyntaxNode {
    pub fn root(green: GreenNode) -> SyntaxNode {
        SyntaxNode(Rc::new(Data {
            green,
            parent: None,
            offset: 0,
            index: 0,
        }))
    }

    pub fn green(&self) -> &GreenNode {
        &self.0.green
    }

    pub fn kind(&self) -> SyntaxKind {
        self.0.green.kind()
    }

    pub fn text_range(&self) -> Range<u32> {
        self.0.offset..self.0.offset + self.0.green.len()
    }

    pub fn text(&self) -> String {
        self.0.green.text()
    }

    pub fn parent(&self) -> Option<SyntaxNode> {
        self.0.parent.clone()
    }

    /// This node, its parent, and so on to the root.
    pub fn ancestors(&self) -> impl Iterator<Item = SyntaxNode> {
        std::iter::successors(Some(self.clone()), SyntaxNode::parent)
    }

    fn element(&self, index: usize, offset: u32) -> Option<SyntaxElement> {
        Some(match self.0.green.children().get(index)? {
            Green::Node(green) => SyntaxElement::Node(SyntaxNode(Rc::new(Data {
                green: green.clone(),
                parent: Some(self.clone()),
                offset,
                index,
            }))),
            Green::Token(green) => SyntaxElement::Token(SyntaxToken {
                green: green.clone(),
                parent: self.clone(),
                offset,
                index,
            }),
        })
    }

    /// The child node at `index`, which starts `offset` bytes into this one.
    pub fn child_node_at(&self, index: usize, offset: u32) -> Option<SyntaxNode> {
        self.element(index, self.0.offset + offset)?.into_node()
    }

    pub fn children_with_tokens(&self) -> impl Iterator<Item = SyntaxElement> + use<> {
        let node = self.clone();
        let mut offset = self.0.offset;
        (0..self.0.green.children().len()).filter_map(move |index| {
            let element = node.element(index, offset)?;
            offset += node.0.green.children()[index].len();
            Some(element)
        })
    }

    pub fn children(&self) -> impl Iterator<Item = SyntaxNode> + use<> {
        self.children_with_tokens()
            .filter_map(SyntaxElement::into_node)
    }

    /// Every node and token below this one, in text order.
    fn walk(&self) -> impl Iterator<Item = SyntaxElement> {
        let mut stack = vec![SyntaxElement::Node(self.clone())];
        std::iter::from_fn(move || {
            let next = stack.pop()?;
            if let SyntaxElement::Node(node) = &next {
                let from = stack.len();
                stack.extend(node.children_with_tokens());
                stack[from..].reverse();
            }
            Some(next)
        })
    }

    /// This node and every node below it.
    pub fn descendants(&self) -> impl Iterator<Item = SyntaxNode> {
        self.walk().filter_map(SyntaxElement::into_node)
    }

    pub fn preorder(&self) -> impl Iterator<Item = WalkEvent> {
        let mut stack = vec![WalkEvent::Enter(self.clone())];
        std::iter::from_fn(move || {
            let next = stack.pop()?;
            if let WalkEvent::Enter(node) = &next {
                stack.push(WalkEvent::Leave(node.clone()));
                let from = stack.len();
                stack.extend(node.children().map(WalkEvent::Enter));
                stack[from..].reverse();
            }
            Some(next)
        })
    }

    pub fn first_token(&self) -> Option<SyntaxToken> {
        self.walk().find_map(SyntaxElement::into_token)
    }

    pub fn last_token(&self) -> Option<SyntaxToken> {
        self.walk().filter_map(SyntaxElement::into_token).last()
    }

    fn sibling(&self, step: isize) -> Option<SyntaxNode> {
        let parent = self.parent()?;
        let siblings: Vec<SyntaxNode> = parent.children().collect();
        let at = siblings.iter().position(|n| n.0.index == self.0.index)?;
        siblings.get(at.checked_add_signed(step)?).cloned()
    }

    pub fn next_sibling(&self) -> Option<SyntaxNode> {
        self.sibling(1)
    }

    pub fn prev_sibling(&self) -> Option<SyntaxNode> {
        self.sibling(-1)
    }

    /// The smallest node or token whose range holds `range`.
    pub fn covering_element(&self, range: Range<u32>) -> SyntaxElement {
        let mut node = self.clone();
        loop {
            let mut offset = node.0.offset;
            // Only the child that is entered gets a cursor.
            let inner = node.0.green.children().iter().position(|child| {
                let start = offset;
                offset += child.len();
                start <= range.start && range.end <= offset && start < offset
            });
            let Some(index) = inner else {
                return SyntaxElement::Node(node);
            };
            let before = &node.0.green.children()[..index];
            let start = node.0.offset + before.iter().map(Green::len).sum::<u32>();
            match node.element(index, start) {
                Some(SyntaxElement::Node(next)) => node = next,
                Some(token) => return token,
                None => return SyntaxElement::Node(node),
            }
        }
    }

    /// Place among the children of the parent.
    pub(crate) fn index(&self) -> usize {
        self.0.index
    }

    /// The tokens touching `offset`: two at a boundary.
    pub fn token_at_offset(&self, offset: u32) -> (Option<SyntaxToken>, Option<SyntaxToken>) {
        let at = |probe: u32| {
            let covering = self.covering_element(probe..probe + 1);
            covering.into_token()
        };
        let right = at(offset);
        let left = offset
            .checked_sub(1)
            .and_then(at)
            .filter(|left| right.as_ref().is_none_or(|r| r.offset != left.offset));
        match (left, right) {
            (None, right) => (right, None),
            pair => pair,
        }
    }

    /// An indented listing of kinds, ranges and token texts.
    pub fn dump(&self) -> String {
        let mut out = String::new();
        let mut stack = vec![(SyntaxElement::Node(self.clone()), 0)];
        while let Some((element, depth)) = stack.pop() {
            let range = element.text_range();
            let pad = "  ".repeat(depth);
            write!(
                out,
                "{pad}{:?}@{}..{}",
                element.kind(),
                range.start,
                range.end
            )
            .unwrap();
            match element {
                SyntaxElement::Token(token) => writeln!(out, " {:?}", token.text()).unwrap(),
                SyntaxElement::Node(node) => {
                    out.push('\n');
                    let from = stack.len();
                    stack.extend(node.children_with_tokens().map(|c| (c, depth + 1)));
                    stack[from..].reverse();
                }
            }
        }
        out
    }
}

impl PartialEq for SyntaxNode {
    fn eq(&self, other: &Self) -> bool {
        self.0.offset == other.0.offset && self.0.green.ptr_eq(&other.0.green)
    }
}

impl fmt::Debug for SyntaxNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}@{:?}", self.kind(), self.text_range())
    }
}

impl SyntaxToken {
    /// The shared token under this cursor.
    pub fn green(&self) -> &GreenToken {
        &self.green
    }

    pub fn kind(&self) -> SyntaxKind {
        self.green.kind()
    }

    pub fn text(&self) -> &str {
        self.green.text()
    }

    pub fn parent(&self) -> SyntaxNode {
        self.parent.clone()
    }

    pub fn text_range(&self) -> Range<u32> {
        self.offset..self.offset + self.text().len() as u32
    }

    pub(crate) fn index(&self) -> usize {
        self.index
    }

    /// The next node or token under the same parent.
    pub fn next_sibling(&self) -> Option<SyntaxElement> {
        let end = self.text_range().end;
        self.parent.element(self.index + 1, end)
    }
}

impl fmt::Debug for SyntaxToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} {:?}", self.kind(), self.text())
    }
}
