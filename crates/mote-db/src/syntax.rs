//! Source files as inputs and the queries over their syntax.

use std::sync::Arc;

use mote_base::FxHashMap;
use mote_base::{
    FileId, Id, LineIndex, NormPath, SourceProvider, StableHash, StableHasher, Symbol, intern,
};
use mote_syntax::{Green, GreenNode, GreenToken, Parse, SyntaxElement, SyntaxKind, SyntaxNode};

use crate::cx::Cx;
use crate::db::Writer;
use crate::query::Durability;
use crate::{input, query};

input! {
    /// The text of a source file.
    pub struct FileText as fn file_text(FileId) -> Arc<str>
}

/// Writes the text of a file that is not an input.
pub type Generator = fn(&Cx<'_>, FileId) -> Option<Arc<str>>;

#[derive(Clone, Copy)]
pub struct GeneratorValue(Generator);

impl PartialEq for GeneratorValue {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for GeneratorValue {}

impl StableHash for GeneratorValue {
    fn stable_hash(&self, _: &mut StableHasher) {}
}

input! {
    pub struct GeneratorInput as fn generator_input(()) -> GeneratorValue
}

/// Gives the database the writer of its generated files.
pub fn set_generator(writer: &mut Writer<'_>, generator: Generator) {
    writer.set::<GeneratorInput>((), GeneratorValue(generator), Durability::High);
}

/// The text of a file, from its input or else generated.
fn text_of(cx: &Cx<'_>, file: FileId) -> Option<Arc<str>> {
    file_text(cx, file).or_else(|| {
        let GeneratorValue(generate) = generator_input(cx, ())?;
        generate(cx, file)
    })
}

/// The lines of one text; equal for equal texts.
#[derive(Clone, Debug)]
pub struct Lines {
    text: Arc<str>,
    index: Arc<LineIndex>,
}

impl Lines {
    pub fn index(&self) -> &Arc<LineIndex> {
        &self.index
    }
}

impl PartialEq for Lines {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl Eq for Lines {}

impl StableHash for Lines {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.text.stable_hash(hasher);
    }
}

/// The tree of a file; equal for equal trees.
#[derive(Clone)]
pub struct Parsed(Arc<Parse>);

impl Parsed {
    pub fn green(&self) -> &GreenNode {
        &self.0.green
    }

    pub fn syntax(&self) -> SyntaxNode {
        self.0.syntax()
    }

    pub fn has_errors(&self) -> bool {
        self.0.has_errors()
    }
}

impl PartialEq for Parsed {
    fn eq(&self, other: &Self) -> bool {
        self.0.green == other.0.green
    }
}

impl Eq for Parsed {}

impl StableHash for Parsed {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.0.green.stable_hash(hasher);
    }
}

/// Where an item sits: its kind and its place among the siblings of that kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AstKey {
    pub file: FileId,
    pub parent: Option<AstId>,
    pub kind: SyntaxKind,
    pub index: u32,
}

/// An item that keeps its id when the bodies of its file are edited.
pub type AstId = Id<AstKey>;

/// One piece of an item without its trivia.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    Open(SyntaxKind),
    Token(GreenToken),
    Close,
    /// A function body or an initializer, whatever it holds.
    Body,
    /// The place of a member, which is listed on its own.
    Member,
}

/// An item as its users see it: everything but trivia and bodies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub id: AstId,
    pub kind: SyntaxKind,
    pub name: Option<Symbol>,
    /// Holds the doc comments and attributes.
    pub shape: Vec<Part>,
    pub members: Vec<Item>,
}

/// The items of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemTree {
    /// What the file holds outside its items.
    pub shape: Vec<Part>,
    pub items: Vec<Item>,
}

impl StableHash for Part {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        match self {
            Part::Open(kind) => {
                hasher.write_u8(0);
                hasher.write_u32(*kind as u32);
            }
            Part::Token(token) => {
                hasher.write_u8(1);
                hasher.write_u32(token.kind() as u32);
                token.text().stable_hash(hasher);
            }
            Part::Close => hasher.write_u8(2),
            Part::Body => hasher.write_u8(3),
            Part::Member => hasher.write_u8(4),
        }
    }
}

impl StableHash for Item {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u32(self.kind as u32);
        self.name.stable_hash(hasher);
        self.shape.stable_hash(hasher);
        self.members.stable_hash(hasher);
    }
}

impl StableHash for ItemTree {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.shape.stable_hash(hasher);
        self.items.stable_hash(hasher);
    }
}

query! {
    /// The line starts of a file.
    pub struct LineIndexQuery as fn line_index(cx, file: FileId) -> Option<Lines> {
        text_of(cx, file).map(|text| Lines {
            index: Arc::new(LineIndex::new(text.clone())),
            text,
        })
    }
}

query! {
    /// The tree of a file, with its lexical and grammar diagnostics.
    pub struct ParseFile as fn parse_file(cx, file: FileId) -> Option<Parsed>,
    capacity = lru_files
    {
        let text = text_of(cx, file)?;
        let token = cx.cancel_token();
        let Ok(parse) = mote_syntax::parse_file(&text, file, cx.limits(), Some(token)) else {
            cx.cancel();
        };
        cx.diags(|sink| parse.diags.iter().for_each(|diag| sink.replay(diag)));
        Some(Parsed(Arc::new(parse)))
    }
}

query! {
    /// The items of a file without their bodies.
    pub struct ItemTreeQuery as fn item_tree(cx, file: FileId) -> Option<Arc<ItemTree>> {
        let root = parse_file(cx, file)?.syntax();
        let mut shape = Vec::new();
        let items = read_node(cx, file, None, &root, &mut shape);
        Some(Arc::new(ItemTree { shape, items }))
    }
}

/// The node of an item in the current tree of its file.
pub fn ast_node(cx: &Cx<'_>, id: AstId) -> Option<SyntaxNode> {
    let key = cx.lookup(id);
    let parent = match key.parent {
        Some(parent) => ast_node(cx, parent)?,
        None => parse_file(cx, key.file)?.syntax(),
    };
    if key.parent.is_some() && !has_members(parent.kind()) {
        let mut same = items_in_bodies(&parent)
            .into_iter()
            .filter(|node| node.kind() == key.kind);
        return same.nth(key.index as usize);
    }
    let places = item_places(cx, (key.file, key.parent));
    let steps = places.steps(key.kind, key.index)?;
    steps.iter().try_fold(parent, |node, step| {
        node.child_node_at(step.child as usize, step.offset)
    })
}

/// One step down a tree: a child and where it starts in its parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Step {
    child: u32,
    offset: u32,
}

/// Where the items directly in a file, trait or `extend` block are, by kind
/// and in order.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct ItemPlaces(Vec<(SyntaxKind, Vec<Vec<Step>>)>);

impl ItemPlaces {
    fn add(&mut self, kind: SyntaxKind, steps: Vec<Step>) {
        match self.0.iter_mut().find(|(of, _)| *of == kind) {
            Some((_, found)) => found.push(steps),
            None => self.0.push((kind, vec![steps])),
        }
    }

    fn steps(&self, kind: SyntaxKind, index: u32) -> Option<&[Step]> {
        let (_, found) = self.0.iter().find(|(of, _)| *of == kind)?;
        found.get(index as usize).map(Vec::as_slice)
    }
}

impl StableHash for ItemPlaces {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.0.len() as u64);
        for (kind, found) in &self.0 {
            hasher.write_u32(*kind as u32);
            hasher.write_u64(found.len() as u64);
            for steps in found {
                hasher.write_u64(steps.len() as u64);
                for step in steps {
                    hasher.write_u32(step.child);
                    hasher.write_u32(step.offset);
                }
            }
        }
    }
}

/// The child nodes of `node`, each with the step that reaches it.
fn child_steps(node: &SyntaxNode) -> impl Iterator<Item = (Step, SyntaxNode)> {
    let start = node.text_range().start;
    let elements = node.children_with_tokens().enumerate();
    elements.filter_map(move |(child, element)| {
        let offset = element.text_range().start - start;
        let child = child as u32;
        Some((Step { child, offset }, element.into_node()?))
    })
}

query! {
    /// The places of the items in a file, or in one of its items.
    pub struct ItemPlacesQuery as fn item_places(cx, key: (FileId, Option<AstId>)) -> Arc<ItemPlaces> {
        let (file, parent) = key;
        let node = match parent {
            Some(parent) => ast_node(cx, parent),
            None => parse_file(cx, file).map(|parsed| parsed.syntax()),
        };
        let mut places = ItemPlaces::default();
        let Some(node) = node else {
            return Arc::new(places);
        };
        let mut lists = Vec::new();
        for (step, child) in child_steps(&node) {
            places.add(child.kind(), vec![step]);
            if is_member_list(child.kind()) {
                lists.push((step, child));
            }
        }
        for (list, node) in lists {
            for (step, child) in child_steps(&node) {
                places.add(child.kind(), vec![list, step]);
            }
        }
        Arc::new(places)
    }
}

/// The items written in the bodies of `item`, in source order, without those
/// inside them.
fn items_in_bodies(item: &SyntaxNode) -> Vec<SyntaxNode> {
    fn walk(node: &SyntaxNode, found: &mut Vec<SyntaxNode>) {
        for child in node.children() {
            if is_item(child.kind()) {
                found.push(child);
            } else {
                mote_base::stack_guard(|| walk(&child, found));
            }
        }
    }
    let mut found = Vec::new();
    walk(item, &mut found);
    found
}

/// The items written in the bodies of the item `id`, whose node is `node`,
/// each with its entry.
pub fn body_items(cx: &Cx<'_>, id: AstId, node: &SyntaxNode) -> Vec<(SyntaxNode, Item)> {
    let key = cx.lookup(id);
    let file = key.file;
    if has_members(node.kind()) || node.kind() != key.kind {
        return Vec::new();
    }
    let mut counts = FxHashMap::default();
    let entry = |child: SyntaxNode| {
        let count: &mut u32 = counts.entry(child.kind()).or_default();
        let inner = cx.intern(AstKey {
            file,
            parent: Some(id),
            kind: child.kind(),
            index: *count,
        });
        *count += 1;
        let item = read_item(cx, file, inner, &child);
        (child, item)
    };
    items_in_bodies(node).into_iter().map(entry).collect()
}

fn has_members(kind: SyntaxKind) -> bool {
    matches!(kind, SyntaxKind::TRAIT_ITEM | SyntaxKind::EXTEND_ITEM)
}

fn is_item(kind: SyntaxKind) -> bool {
    use SyntaxKind::*;
    matches!(
        kind,
        FN_ITEM
            | STRUCT_ITEM
            | CLASS_ITEM
            | ENUM_ITEM
            | TRAIT_ITEM
            | EXTEND_ITEM
            | CONST_ITEM
            | STATIC_ITEM
            | TYPE_ITEM
            | IMPORT_ITEM
            | INCLUDE_ITEM
            | ASSOC_TYPE
            | ASSOC_CONST
    )
}

fn is_member_list(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::TRAIT_MEMBER_LIST | SyntaxKind::EXTEND_MEMBER_LIST
    )
}

fn is_trivia(kind: SyntaxKind) -> bool {
    use SyntaxKind::*;
    matches!(
        kind,
        WHITESPACE
            | NEWLINE
            | LINE_COMMENT
            | BLOCK_COMMENT
            | BOM
            | SHEBANG
            | BACKSLASH_CONT
            | STRAY_CR
    )
}

/// Adds the pieces of `node` to `shape` and gives the items directly in it.
fn read_node(
    cx: &Cx<'_>,
    file: FileId,
    parent: Option<AstId>,
    node: &SyntaxNode,
    shape: &mut Vec<Part>,
) -> Vec<Item> {
    let mut items = Vec::new();
    let mut counts = FxHashMap::default();
    let mut after_eq = false;
    for child in node.children_with_tokens() {
        let child = match child {
            SyntaxElement::Token(token) => {
                if !is_trivia(token.kind()) {
                    after_eq |= token.kind() == SyntaxKind::EQ;
                    shape.push(Part::Token(green_token(node, token.text_range().start)));
                }
                continue;
            }
            SyntaxElement::Node(child) => child,
        };
        if is_body(node.kind(), child.kind(), after_eq) {
            shape.push(Part::Body);
        } else if is_member_list(child.kind()) {
            shape.push(Part::Open(child.kind()));
            items.extend(read_node(cx, file, parent, &child, shape));
            shape.push(Part::Close);
        } else if is_item(child.kind()) {
            let count: &mut u32 = counts.entry(child.kind()).or_default();
            let id = cx.intern(AstKey {
                file,
                parent,
                kind: child.kind(),
                index: *count,
            });
            *count += 1;
            shape.push(Part::Member);
            items.push(read_item(cx, file, id, &child));
        } else {
            shape.push(Part::Open(child.kind()));
            // Items do not nest inside other nodes outside of bodies.
            mote_base::stack_guard(|| read_node(cx, file, parent, &child, shape));
            shape.push(Part::Close);
        }
    }
    items
}

fn read_item(cx: &Cx<'_>, file: FileId, id: AstId, node: &SyntaxNode) -> Item {
    let mut shape = Vec::new();
    let members = read_node(cx, file, Some(id), node, &mut shape);
    let name = node
        .children()
        .find(|n| n.kind() == SyntaxKind::NAME)
        .and_then(|n| {
            let mut tokens = n
                .children_with_tokens()
                .filter_map(SyntaxElement::into_token);
            tokens.find(|t| !is_trivia(t.kind()))
        })
        .map(|t| intern(t.text()));
    Item {
        id,
        kind: node.kind(),
        name,
        shape,
        members,
    }
}

fn is_body(parent: SyntaxKind, child: SyntaxKind, after_eq: bool) -> bool {
    use SyntaxKind::*;
    match parent {
        FN_ITEM => child == BLOCK,
        CONST_ITEM | STATIC_ITEM | ASSOC_CONST => after_eq,
        _ => false,
    }
}

/// The shared token of `node` that starts at `offset`.
fn green_token(node: &SyntaxNode, offset: u32) -> GreenToken {
    let mut at = node.text_range().start;
    for child in node.green().children() {
        if at == offset
            && let Green::Token(token) = child
        {
            return token.clone();
        }
        at += child.len();
    }
    mote_base::ice!("no token at offset {offset}")
}

/// The files of one revision, for rendering diagnostics.
#[derive(Default)]
pub struct Sources {
    files: FxHashMap<FileId, (NormPath, Lines)>,
}

impl Sources {
    fn file(&self, file: FileId) -> &(NormPath, Lines) {
        match self.files.get(&file) {
            Some(found) => found,
            None => mote_base::ice!("{file:?} has no text"),
        }
    }
}

impl SourceProvider for Sources {
    fn path(&self, file: FileId) -> &NormPath {
        &self.file(file).0
    }

    fn text(&self, file: FileId) -> Arc<str> {
        self.file(file).1.text.clone()
    }

    fn line_index(&self, file: FileId) -> Arc<LineIndex> {
        self.file(file).1.index.clone()
    }

    fn display_name(&self, file: FileId) -> String {
        self.path(file).as_str().to_string()
    }

    fn contains(&self, file: FileId) -> bool {
        self.files.contains_key(&file)
    }
}

fn file_of(path: Id<NormPath>) -> FileId {
    FileId::from_u32(path.index())
}

impl Writer<'_> {
    /// The id of the file at `path`, the same for the life of the database.
    pub fn file_id(&mut self, path: NormPath) -> FileId {
        file_of(self.intern(path))
    }

    pub fn set_file_text(&mut self, file: FileId, text: Arc<str>, durability: Durability) {
        self.set::<FileText>(file, text, durability);
    }
}

impl Cx<'_> {
    pub fn file_id(&self, path: NormPath) -> FileId {
        file_of(self.intern(path))
    }

    pub fn file_path(&self, file: FileId) -> NormPath {
        self.lookup(Id::<NormPath>::from_u32(file.index()))
    }

    /// The files that have a text. A query body does not call this.
    pub fn sources(&self) -> Sources {
        let files = self
            .input_keys::<FileText>()
            .into_iter()
            .filter_map(|file| {
                let lines = line_index(self, file)?;
                Some((file, (self.file_path(file), lines)))
            });
        Sources {
            files: files.collect(),
        }
    }
}
