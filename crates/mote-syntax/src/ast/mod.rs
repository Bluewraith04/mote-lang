//! Typed wrappers over syntax nodes. Accessors return `None` on broken code.

use crate::kind::SyntaxKind;
use crate::red::{SyntaxElement, SyntaxNode, SyntaxToken};

pub trait AstNode: Sized {
    fn can_cast(kind: SyntaxKind) -> bool;
    fn cast(node: SyntaxNode) -> Option<Self>;
    fn syntax(&self) -> &SyntaxNode;
}

fn children<N: AstNode>(node: &SyntaxNode) -> impl Iterator<Item = N> + use<N> {
    node.children().filter_map(N::cast)
}

fn token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    node.children_with_tokens()
        .filter_map(SyntaxElement::into_token)
        .find(|t| t.kind() == kind)
}

fn child_after<N: AstNode>(node: &SyntaxNode, kind: SyntaxKind) -> Option<N> {
    node.children_with_tokens()
        .skip_while(|e| e.kind() != kind)
        .filter_map(SyntaxElement::into_node)
        .find_map(N::cast)
}

pub trait HasName: AstNode {
    fn name(&self) -> Option<Name> {
        children(self.syntax()).next()
    }

    /// The name, or `<missing>`.
    fn name_or_missing(&self) -> String {
        self.name()
            .and_then(|n| n.ident())
            .map_or_else(|| "<missing>".to_string(), |t| t.text().to_string())
    }
}

pub trait HasVisibility: AstNode {
    fn visibility(&self) -> Option<Visibility> {
        children(self.syntax()).next()
    }
}

pub trait HasAttrs: AstNode {
    fn attrs(&self) -> impl Iterator<Item = Attr> + use<Self> {
        children(self.syntax())
    }
}

pub trait HasDocComments: AstNode {
    fn doc_comments(&self) -> impl Iterator<Item = SyntaxToken> + use<Self> {
        self.syntax()
            .children_with_tokens()
            .filter_map(SyntaxElement::into_token)
            .filter(|t| t.kind() == SyntaxKind::DOC_COMMENT)
    }
}

pub trait HasGenericParams: AstNode {
    fn generic_params(&self) -> Option<GenericParamList> {
        children(self.syntax()).next()
    }
}

pub trait HasWhere: AstNode {
    fn where_clause(&self) -> Option<WhereClause> {
        children(self.syntax()).next()
    }
}

pub trait HasBody: AstNode {
    fn body(&self) -> Option<Block> {
        children(self.syntax()).next()
    }
}

pub trait HasBounds: AstNode {
    fn bounds(&self) -> Option<BoundList> {
        children(self.syntax()).next()
    }
}

pub trait HasLoopBody: AstNode {
    fn label(&self) -> Option<Label> {
        children(self.syntax()).next()
    }

    /// The last block, after any condition.
    fn loop_body(&self) -> Option<Block> {
        children(self.syntax()).last()
    }
}

include!(concat!(env!("OUT_DIR"), "/ast.rs"));

impl SourceFile {
    /// The root of a parsed tree.
    ///
    /// # Panics
    /// If `node` is not a root.
    pub fn cast_root(node: &SyntaxNode) -> SourceFile {
        SourceFile::cast(node.clone()).expect("a root node")
    }
}

impl IfExpr {
    /// The block run when the condition holds.
    pub fn then_branch(&self) -> Option<Block> {
        self.syntax()
            .children_with_tokens()
            .take_while(|e| e.kind() != SyntaxKind::KW_ELSE)
            .filter_map(SyntaxElement::into_node)
            .filter_map(Block::cast)
            .last()
    }
}

/// The nodes before and after the `..` of a range.
fn bounds_of(node: &SyntaxNode) -> (Option<SyntaxNode>, Option<SyntaxNode>) {
    let (mut start, mut end, mut past) = (None, None, false);
    for element in node.children_with_tokens() {
        match element {
            SyntaxElement::Token(t) => {
                past |= matches!(t.kind(), SyntaxKind::DOT2 | SyntaxKind::DOT2_EQ);
            }
            SyntaxElement::Node(n) if past => end = Some(n),
            SyntaxElement::Node(n) => start = Some(n),
        }
    }
    (start, end)
}

impl RangeExpr {
    pub fn start(&self) -> Option<Expr> {
        bounds_of(&self.0).0.and_then(Expr::cast)
    }

    pub fn end(&self) -> Option<Expr> {
        bounds_of(&self.0).1.and_then(Expr::cast)
    }
}

impl RangePat {
    /// A literal or path pattern, or a literal.
    pub fn start(&self) -> Option<SyntaxNode> {
        bounds_of(&self.0).0
    }

    pub fn end(&self) -> Option<SyntaxNode> {
        bounds_of(&self.0).1
    }
}
