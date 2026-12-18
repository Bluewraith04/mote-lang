//! Immutable, shared tree data without offsets or parents.

use std::collections::HashMap;
use std::fmt;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{Arc, Mutex, MutexGuard};

use mote_base::{StableHash, StableHasher};

use crate::kind::SyntaxKind;

/// Hashes kinds, shapes and token texts; no recursion.
impl StableHash for GreenNode {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        let mut pending = vec![Green::Node(self.clone())];
        while let Some(element) = pending.pop() {
            hasher.write_u32(element.kind() as u32);
            match element {
                Green::Token(token) => hasher.write_bytes(token.text().as_bytes()),
                Green::Node(node) => {
                    hasher.write_u64(node.children().len() as u64);
                    pending.extend(node.children().iter().rev().cloned());
                }
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq, Hash)]
struct TokenData {
    kind: SyntaxKind,
    text: Box<str>,
}

#[derive(Clone, Debug)]
pub struct GreenToken(Arc<TokenData>);

impl GreenToken {
    pub fn kind(&self) -> SyntaxKind {
        self.0.kind
    }

    pub fn text(&self) -> &str {
        &self.0.text
    }
}

impl PartialEq for GreenToken {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.0 == other.0
    }
}

impl Eq for GreenToken {}

struct NodeData {
    kind: SyntaxKind,
    len: u32,
    children: Vec<Green>,
}

// Trees can be deeper than the stack, so children are released from a list.
impl Drop for NodeData {
    fn drop(&mut self) {
        let mut pending = std::mem::take(&mut self.children);
        while let Some(child) = pending.pop() {
            if let Green::Node(GreenNode(node)) = child
                && let Some(mut data) = Arc::into_inner(node)
            {
                pending.append(&mut data.children);
            }
        }
    }
}

#[derive(Clone)]
pub struct GreenNode(Arc<NodeData>);

/// A child of a node.
#[derive(Clone, Debug, PartialEq)]
pub enum Green {
    Node(GreenNode),
    Token(GreenToken),
}

impl Green {
    pub fn kind(&self) -> SyntaxKind {
        match self {
            Green::Node(node) => node.kind(),
            Green::Token(token) => token.kind(),
        }
    }

    pub fn len(&self) -> u32 {
        match self {
            Green::Node(node) => node.len(),
            Green::Token(token) => token.text().len() as u32,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn address(&self) -> usize {
        match self {
            Green::Node(node) => Arc::as_ptr(&node.0) as usize,
            Green::Token(token) => Arc::as_ptr(&token.0) as usize,
        }
    }
}

impl GreenNode {
    pub fn new(kind: SyntaxKind, children: Vec<Green>) -> GreenNode {
        let len = children.iter().map(Green::len).sum();
        GreenNode(Arc::new(NodeData {
            kind,
            len,
            children,
        }))
    }

    pub fn kind(&self) -> SyntaxKind {
        self.0.kind
    }

    /// Length of the text in bytes.
    pub fn len(&self) -> u32 {
        self.0.len
    }

    pub fn is_empty(&self) -> bool {
        self.0.len == 0
    }

    pub fn children(&self) -> &[Green] {
        &self.0.children
    }

    pub fn ptr_eq(&self, other: &GreenNode) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// The leaf texts in order.
    pub fn tokens(&self) -> impl Iterator<Item = &GreenToken> {
        let mut stack = vec![self.children().iter()];
        std::iter::from_fn(move || {
            loop {
                match stack.last_mut()?.next() {
                    Some(Green::Token(token)) => return Some(token),
                    Some(Green::Node(node)) => stack.push(node.children().iter()),
                    None => {
                        stack.pop();
                    }
                }
            }
        })
    }

    pub fn text(&self) -> String {
        let mut text = String::with_capacity(self.len() as usize);
        text.extend(self.tokens().map(GreenToken::text));
        text
    }
}

impl PartialEq for GreenNode {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((a, b)) = pending.pop() {
            if a.ptr_eq(b) {
                continue;
            }
            if a.kind() != b.kind()
                || a.len() != b.len()
                || a.children().len() != b.children().len()
            {
                return false;
            }
            for pair in a.children().iter().zip(b.children()) {
                match pair {
                    (Green::Node(a), Green::Node(b)) => pending.push((a, b)),
                    (Green::Token(a), Green::Token(b)) if a == b => {}
                    _ => return false,
                }
            }
        }
        true
    }
}

impl fmt::Debug for GreenNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}@{}", self.kind(), self.len())
    }
}

#[derive(Default)]
pub(crate) struct Tables {
    tokens: Map<Box<str>, Vec<GreenToken>>,
    nodes: Map<(SyntaxKind, [usize; SHARED_CHILDREN]), GreenNode>,
    /// The last token of each kind, which punctuation and spaces repeat.
    last: Vec<Option<GreenToken>>,
}

type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// A fast hash for short keys that no one chooses to collide.
#[derive(Default)]
struct Mix(u64);

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            let mixed = self.0.rotate_left(5) ^ u64::from_le_bytes(word);
            self.0 = mixed.wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }

    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

/// Shares equal tokens and small nodes.
#[derive(Default)]
pub struct NodeCache(Mutex<Tables>);

/// Most children of a node that is shared.
const SHARED_CHILDREN: usize = 3;

impl NodeCache {
    pub fn token(&self, kind: SyntaxKind, text: &str) -> GreenToken {
        self.lock().token(kind, text)
    }

    pub fn node(&self, kind: SyntaxKind, mut children: Vec<Green>) -> GreenNode {
        self.lock().node(kind, &mut children, 0)
    }

    /// Holds the cache for many insertions.
    pub(crate) fn lock(&self) -> MutexGuard<'_, Tables> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

impl Tables {
    pub(crate) fn token(&mut self, kind: SyntaxKind, text: &str) -> GreenToken {
        if self.last.is_empty() {
            self.last.resize(SyntaxKind::ALL.len(), None);
        }
        let last = &mut self.last[kind as usize];
        if let Some(found) = last.as_ref().filter(|t| t.text() == text) {
            return found.clone();
        }
        let same = self.tokens.get(text);
        let found = same.and_then(|same| same.iter().find(|t| t.kind() == kind));
        let token = match found {
            Some(found) => found.clone(),
            None => {
                let token = GreenToken(Arc::new(TokenData {
                    kind,
                    text: text.into(),
                }));
                let same = self.tokens.entry(text.into()).or_default();
                same.push(token.clone());
                token
            }
        };
        *last = Some(token.clone());
        token
    }

    /// Makes a node of `children[from..]`, which are removed.
    pub(crate) fn node(
        &mut self,
        kind: SyntaxKind,
        children: &mut Vec<Green>,
        from: usize,
    ) -> GreenNode {
        if children.len() - from > SHARED_CHILDREN {
            return GreenNode::new(kind, children.split_off(from));
        }
        let mut key = (kind, [0; SHARED_CHILDREN]);
        for (slot, child) in key.1.iter_mut().zip(&children[from..]) {
            *slot = child.address();
        }
        // The cached node keeps its children alive, so addresses stay unique.
        if let Some(found) = self.nodes.get(&key) {
            children.truncate(from);
            return found.clone();
        }
        let node = GreenNode::new(kind, children.split_off(from));
        self.nodes.insert(key, node.clone());
        node
    }
}
