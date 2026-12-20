//! The files of the package and the module tree they form.

use std::collections::BTreeMap;
use std::sync::Arc;

use mote_base::{Code, FileId, Span, StableHash, StableHasher, Symbol, intern};
use mote_db::{Cx, Durability, Writer, input, query};

use crate::report::error;
use crate::ty::{DefId, DefKey, DefKind};

/// The files the driver found for the package being checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageSources {
    /// The file of the root module.
    pub root: FileId,
    /// Every source file under the root's folder, in any order.
    pub files: Vec<FileId>,
    /// Whether modules see the names of `std.prelude`.
    pub prelude: bool,
}

impl StableHash for PackageSources {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u32(self.root.index());
        hasher.write_u64(self.files.len() as u64);
        self.files.iter().for_each(|f| hasher.write_u32(f.index()));
        self.prelude.stable_hash(hasher);
    }
}

input! {
    /// The sources of the package.
    pub struct Package as fn package(()) -> Arc<PackageSources>
}

/// Sets the package that is checked.
pub fn set_package(writer: &mut Writer<'_>, sources: PackageSources) {
    writer.set::<Package>((), Arc::new(sources), Durability::Low);
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub def: DefId,
    pub parent: Option<usize>,
    pub name: Symbol,
    pub file: FileId,
}

/// The modules in path order; the root is first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleTree {
    pub modules: Vec<Module>,
}

impl StableHash for ModuleTree {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.modules.len() as u64);
        for module in &self.modules {
            hasher.write_u32(module.def.index());
            hasher.write_u32(module.file.index());
        }
    }
}

const EXTENSION: &str = ".mote";
/// Folders beside the root file that hold separate programs.
const RESERVED: [&str; 4] = ["tests", "examples", "benches", "scripts"];

fn is_snake_case(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_lowercase())
        && name
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

fn snake_case(name: &str) -> String {
    let mut out = String::new();
    for (index, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() {
            if index > 0 && !out.ends_with('_') {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(if c.is_ascii_alphanumeric() { c } else { '_' });
        }
    }
    out
}

fn start_of(file: FileId) -> Span {
    Span::new(file, 0, 0)
}

query! {
    /// The module tree, from the paths of the package's files.
    pub struct ModuleTreeQuery as fn module_tree(cx, key: ()) -> Arc<ModuleTree> {
        let () = key;
        let Some(sources) = package(cx, ()) else {
            return Arc::default();
        };
        Arc::new(build(cx, &sources))
    }
}

fn build(cx: &Cx<'_>, sources: &PackageSources) -> ModuleTree {
    let root_path = cx.file_path(sources.root);
    let folder = root_path
        .as_str()
        .rfind('/')
        .map_or("", |at| &root_path.as_str()[..=at]);

    let mut files: Vec<(Vec<String>, FileId)> = Vec::new();
    for &file in &sources.files {
        if file == sources.root {
            continue;
        }
        let path = cx.file_path(file);
        let Some(relative) = path.as_str().strip_prefix(folder) else {
            continue;
        };
        let Some(stem) = relative.strip_suffix(EXTENSION) else {
            continue;
        };
        let parts: Vec<String> = stem.split('/').map(str::to_string).collect();
        if parts.len() > 1 && RESERVED.contains(&parts[0].as_str()) {
            continue;
        }
        files.push((parts, file));
    }
    files.sort();

    // Module path to file. A folder's module is its `mod` file.
    let mut found: BTreeMap<Vec<String>, FileId> = BTreeMap::new();
    let mut folded: BTreeMap<String, String> = BTreeMap::new();
    for (parts, file) in &files {
        let mut module = parts.clone();
        if module.len() > 1 && module.last().is_some_and(|p| p == "mod") {
            module.pop();
        }
        let dotted = module.join(".");
        if let Some(bad) = module.iter().find(|p| !is_snake_case(p)) {
            let diag = error(
                Code::E1011,
                start_of(*file),
                format!("module name `{bad}` is not lower snake_case"),
                "A module file or folder name is lower snake_case.",
                format!("rename it to `{}`", snake_case(bad)),
            );
            cx.diags(|sink| {
                diag.emit(sink);
            });
        }
        let lower = dotted.to_lowercase();
        if let Some(other) = folded.get(&lower)
            && *other != dotted
        {
            let diag = error(
                Code::E1012,
                start_of(*file),
                format!("modules `{other}` and `{dotted}` differ only in case"),
                "Module names differ by more than case.",
                "rename one of the files",
            );
            cx.diags(|sink| {
                diag.emit(sink);
            });
        }
        folded.insert(lower, dotted.clone());
        if found.insert(module, *file).is_some() {
            let diag = error(
                Code::E1013,
                start_of(*file),
                format!("module `{dotted}` has two files"),
                "A module is `a.mote` or `a/mod.mote`, not both.",
                "keep one of the two files",
            );
            cx.diags(|sink| {
                diag.emit(sink);
            });
        }
    }

    let root = cx.intern(DefKey {
        parent: None,
        kind: DefKind::Module,
        name: intern("pkg"),
        disambiguator: 0,
    });
    let mut tree = ModuleTree {
        modules: vec![Module {
            def: root,
            parent: None,
            name: intern("pkg"),
            file: sources.root,
        }],
    };
    let mut index: BTreeMap<Vec<String>, usize> = BTreeMap::from([(Vec::new(), 0)]);
    // A parent path sorts before its children.
    for (path, file) in &found {
        let parent_path = &path[..path.len() - 1];
        let Some(&parent) = index.get(parent_path) else {
            // Report each folder once, at its first module.
            let first = found
                .iter()
                .find(|(p, _)| p.starts_with(parent_path))
                .map(|(p, _)| p);
            if first == Some(path) {
                let folder = parent_path.join("/");
                let diag = error(
                    Code::E1010,
                    start_of(*file),
                    format!("folder `{folder}` has source files but no `mod.mote`"),
                    "A folder is a module only when it has a `mod.mote`.",
                    format!("add `{folder}/mod.mote`"),
                );
                cx.diags(|sink| {
                    diag.emit(sink);
                });
            }
            continue;
        };
        let name = intern(&path[path.len() - 1]);
        let def = cx.intern(DefKey {
            parent: Some(tree.modules[parent].def),
            kind: DefKind::Module,
            name,
            disambiguator: 0,
        });
        index.insert(path.clone(), tree.modules.len());
        tree.modules.push(Module {
            def,
            parent: Some(parent),
            name,
            file: *file,
        });
    }
    tree
}
