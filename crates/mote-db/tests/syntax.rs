//! What an edit of a source file makes run again.

use mote_base::{Code, FileId, LintLevels};
use mote_db::syntax::{AstId, Item, ast_node, item_tree, line_index, parse_file};
use mote_db::testing::TestDb;
use mote_db::{Cx, Root, query};
use mote_syntax::SyntaxKind;

const SOURCE: &str = "\
/// The area of a circle.
pub fn area(r: Float) -> Float { 3.14 * r * r }

const LIMIT: Int = 10

extend Circle {
    fn grow(self, by: Int) { self.r += by }
}

fn main() { println(area(2.0)) }
";

fn flatten<'a>(items: &'a [Item], out: &mut Vec<&'a Item>) {
    for item in items {
        out.push(item);
        flatten(&item.members, out);
    }
}

fn ids(cx: &Cx<'_>, file: FileId) -> Vec<(String, AstId)> {
    let tree = item_tree(cx, file).unwrap();
    let mut items = Vec::new();
    flatten(&tree.items, &mut items);
    let name = |i: &Item| i.name.map_or_else(String::new, |n| n.to_string());
    items.iter().map(|i| (name(i), i.id)).collect()
}

query! {
    /// The names of the items of a file, standing for what reads signatures.
    pub struct Names as fn names(cx, file: FileId) -> Vec<String> {
        ids(cx, file).into_iter().map(|(name, _)| name).collect()
    }
}

query! {
    pub struct Signature as fn signature(cx, item: AstId) -> Option<String> {
        let file = cx.lookup(item).file;
        let tree = item_tree(cx, file)?;
        let mut items = Vec::new();
        flatten(&tree.items, &mut items);
        let found = items.into_iter().find(|i| i.id == item)?;
        Some(format!("{:?}", found.shape))
    }
}

struct Project {
    db: TestDb,
    file: FileId,
}

impl Project {
    fn new() -> Project {
        let mut db = TestDb::new();
        let file = db.set_file("a.mt", SOURCE);
        let project = Project { db, file };
        project.read();
        project
    }

    fn read(&self) -> Vec<Option<String>> {
        self.db.run(|cx| {
            names(cx, self.file);
            let ids = ids(cx, self.file).into_iter();
            ids.map(|(_, id)| signature(cx, id)).collect()
        })
    }

    /// Replaces `from` once, reads again and gives the signatures that changed.
    fn edit(&mut self, from: &str, to: &str) -> Vec<usize> {
        let before = self.read();
        let text = SOURCE.replacen(from, to, 1);
        assert_ne!(text, SOURCE, "{from}");
        self.db.set_file("a.mt", &text);
        let after = self.read();
        let pairs = before.iter().zip(&after).enumerate();
        pairs.filter(|(_, (a, b))| a != b).map(|(i, _)| i).collect()
    }
}

#[test]
fn trivia_edits_stop_at_the_item_tree() {
    for (from, to) in [
        ("const LIMIT", "// note\nconst LIMIT"),
        ("const LIMIT", "\n\nconst   LIMIT"),
        ("(r: Float)", "(r: /* radius */ Float)"),
    ] {
        let mut project = Project::new();
        assert_eq!(project.edit(from, to), [], "{to}");
        project.db.assert_ran(&["parse_file", "item_tree"]);
        project.db.assert_not_ran(&["names", "signature"]);
    }
}

#[test]
fn body_edits_stop_at_the_item_tree() {
    for (from, to) in [
        ("3.14 *", "3.14159 *"),
        ("self.r += by", "self.r += by + 1"),
        ("= 10", "= 10 * 2"),
        ("println(area(2.0))", "let a = 1; println(a)"),
    ] {
        let mut project = Project::new();
        assert_eq!(project.edit(from, to), [], "{to}");
        project.db.assert_ran(&["item_tree"]);
        project.db.assert_not_ran(&["names", "signature"]);
    }
}

#[test]
fn signature_and_doc_edits_change_one_item() {
    for (from, to, item) in [
        ("The area", "The whole area", 0),
        ("(r: Float)", "(r: Float, k: Float)", 0),
        ("LIMIT: Int", "LIMIT: Int64", 1),
        ("by: Int", "by: Int32", 3),
    ] {
        let mut project = Project::new();
        assert_eq!(project.edit(from, to), [item], "{to}");
        // The names are computed again and are equal.
        project.db.assert_ran(&["item_tree", "names"]);
    }
}

#[test]
fn ids_survive_body_edits_and_find_their_nodes() {
    let mut project = Project::new();
    let read = |project: &Project| {
        project.db.run(|cx| {
            let ids = ids(cx, project.file);
            let found = ids.iter().map(|(name, id)| {
                let node = ast_node(cx, *id).expect("an item of the tree");
                (name.clone(), *id, node.kind(), node.text().contains(name))
            });
            found.collect::<Vec<_>>()
        })
    };
    let before = read(&project);
    let kinds: Vec<_> = before.iter().map(|f| (f.0.as_str(), f.2, f.3)).collect();
    assert_eq!(
        kinds,
        [
            ("area", SyntaxKind::FN_ITEM, true),
            ("LIMIT", SyntaxKind::CONST_ITEM, true),
            ("", SyntaxKind::EXTEND_ITEM, true),
            ("grow", SyntaxKind::FN_ITEM, true),
            ("main", SyntaxKind::FN_ITEM, true),
        ]
    );
    project.edit("3.14 *", "{ 3.14 } *");
    assert_eq!(read(&project), before);
}

#[test]
fn every_item_of_a_large_file_has_its_node() {
    let source = include_str!("../../mote-syntax/tests/corpus/valid/tour.mt");
    let mut db = TestDb::new();
    let file = db.set_file("tour.mt", source);
    db.run(|cx| {
        let ids = ids(cx, file);
        assert!(ids.len() > 10);
        for (name, id) in ids {
            let node = ast_node(cx, id).expect("an item of the tree");
            assert!(node.text().contains(&name), "{name}");
        }
    });
}

#[test]
fn syntax_errors_are_the_diagnostics_of_parsing() {
    let mut db = TestDb::new();
    let file = db.set_file("bad.mt", "fn main( {}\n");
    let codes = |db: &TestDb| {
        db.run(|cx| {
            let roots = [Root::new::<mote_db::syntax::ItemTreeQuery>(file)];
            let report = cx.all_diagnostics(&roots, LintLevels::default(), false);
            report
                .diagnostics
                .iter()
                .map(|d| d.code)
                .collect::<Vec<Code>>()
        })
    };
    assert!(!codes(&db).is_empty());
    db.set_file("bad.mt", "fn main() {}\n");
    assert_eq!(codes(&db), []);
}

#[test]
fn a_file_without_text_has_no_tree() {
    let db = TestDb::new();
    db.run(|cx| {
        let file = cx.file_id(mote_base::NormPath::new("gone.mt"));
        assert!(parse_file(cx, file).is_none());
        assert!(line_index(cx, file).is_none());
        assert!(item_tree(cx, file).is_none());
    });
}
