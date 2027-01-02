//! Builds the [`DefMap`]: declarations, imports, then `extend` blocks.

use mote_base::FxHashMap;
use mote_base::{Code, FileId, Span, Symbol, intern};
use mote_db::Cx;
use mote_db::syntax::{AstId, Item, ast_node, body_items, item_tree, parse_file};
use mote_syntax::ast::Item as AstItem;
use mote_syntax::ast::*;
use mote_syntax::{SyntaxKind, SyntaxNode};

use crate::config::build_config;
use crate::defs::{
    Binding, DefData, DefMap, Entity, ImportData, ModuleData, PathError, Vis, in_prelude,
};
use crate::derive::{self, Derived};
use crate::lang::Lang;
use crate::modules::{module_tree, package};
use crate::report::{error, node_span, unsupported, warning};
use crate::ty::{DefId, DefKey, DefKind};
use crate::when;

/// One name of an import line before it is resolved.
struct RawImport {
    data: ImportData,
    /// Each segment with its span.
    path: Vec<(Symbol, Span)>,
    name_span: Span,
    /// Whether the name is the one the module's namespace holds.
    bound: bool,
    /// Written `as _`, which binds no name.
    anonymous: bool,
}

#[derive(Clone, Copy)]
enum State {
    NotStarted,
    InProgress,
    Done(Entity),
}

struct Extend {
    ast: AstId,
    module: usize,
    file: FileId,
    item: ExtendItem,
    members: Vec<Item>,
}

struct Collector<'a, 'db> {
    cx: &'a Cx<'db>,
    map: DefMap,
    imports: Vec<RawImport>,
    states: Vec<State>,
    /// The imports being resolved, outermost first.
    stack: Vec<usize>,
    extends: Vec<Extend>,
    /// Where each name of each module was declared.
    spans: FxHashMap<(usize, Symbol), Span>,
    disambiguators: FxHashMap<(DefId, DefKind, Symbol), u32>,
    /// The structs and enums with `@derive`, with their modules.
    derivable: Vec<(usize, AstId, DefId)>,
}

pub fn visibility(node: &impl HasVisibility) -> Vis {
    match node.visibility() {
        None => Vis::Private,
        Some(vis) if vis.pkg().is_some() => Vis::Package,
        Some(_) => Vis::Public,
    }
}

/// The name of a declaration and its span.
pub fn name_of(file: FileId, node: &impl HasName) -> Option<(Symbol, Span)> {
    let name = node.name()?;
    let token = name.ident()?;
    Some((intern(token.text()), node_span(file, name.syntax())))
}

/// The name an import writes after `as`, which may be `_`.
pub fn alias_of(file: FileId, tree: &ImportTree) -> Option<(Symbol, Span)> {
    match tree.underscore_token() {
        Some(token) => Some((intern("_"), crate::report::token_span(file, &token))),
        None => name_of(file, tree),
    }
}

pub fn name_ref(file: FileId, name: &NameRef) -> Option<(Symbol, Span)> {
    Some((intern(name.ident()?.text()), node_span(file, name.syntax())))
}

pub fn collect(cx: &Cx<'_>) -> DefMap {
    let tree = module_tree(cx, ());
    let mut map = DefMap {
        prelude: package(cx, ()).is_some_and(|p| p.prelude),
        std_root: tree.std_root,
        std_internals: build_config(cx).std_internals,
        generated_from: tree.modules.len(),
        ..DefMap::default()
    };
    for (at, module) in tree.modules.iter().enumerate() {
        map.module_index.insert(module.def, at);
        map.modules.push(ModuleData {
            def: module.def,
            parent: module.parent,
            file: module.file,
            children: Vec::new(),
            names: FxHashMap::default(),
            of: None,
        });
        if let Some(parent) = module.parent {
            map.modules[parent].children.push((module.name, at));
        }
    }
    let mut collector = Collector {
        cx,
        map,
        imports: Vec::new(),
        states: Vec::new(),
        stack: Vec::new(),
        extends: Vec::new(),
        spans: FxHashMap::default(),
        disambiguators: FxHashMap::default(),
        derivable: Vec::new(),
    };
    for module in 0..collector.map.modules.len() {
        collector.declare_module(module);
    }
    let walked = collector.declare_blocks(0);
    collector.imported(0);
    collector.std_names();
    collector.extends();
    // The methods of `extend` blocks are declared by now, and may hold items.
    let imports = collector.imports.len();
    collector.declare_blocks(walked);
    collector.imported(imports);
    collector.extends();
    collector.derives();
    collector.map
}

impl Collector<'_, '_> {
    fn emit(&self, diag: mote_base::Diag) {
        self.cx.diags(|sink| {
            diag.emit(sink);
        });
    }

    fn warn(&self, diag: mote_base::Diag) {
        self.cx.diags(|sink| diag.emit_warning(sink));
    }

    fn define(&mut self, data: DefData) {
        self.map.index.insert(data.def, self.map.defs.len() as u32);
        self.map.defs.push(data);
    }

    fn def_id(&mut self, parent: DefId, kind: DefKind, name: Symbol) -> DefId {
        let count = self.disambiguators.entry((parent, kind, name)).or_default();
        let disambiguator = *count;
        *count += 1;
        self.cx.intern(DefKey {
            parent: Some(parent),
            kind,
            name,
            disambiguator,
        })
    }

    /// Adds a declared name to a module's namespace.
    fn declare(&mut self, module: usize, name: Symbol, span: Span, entity: Entity, vis: Vis) {
        let data = &self.map.modules[module];
        let child = data.children.iter().any(|(n, _)| *n == name);
        if child || data.names.contains_key(&name) {
            let mut diag = error(
                Code::E1003,
                span,
                format!("`{name}` is declared twice in one scope"),
                "A scope has one namespace.",
                "rename one of the two",
            );
            match self.spans.get(&(module, name)) {
                Some(&first) => diag = diag.secondary(first, "first declared here"),
                None => diag = diag.note(format!("`{name}` is also a module")),
            }
            self.emit(diag);
            return;
        }
        self.shadowed_prelude(module, name, span);
        self.spans.insert((module, name), span);
        let binding = Binding {
            entity,
            vis,
            import: None,
        };
        self.map.modules[module].names.insert(name, binding);
    }

    fn shadowed_prelude(&self, module: usize, name: Symbol, span: Span) {
        if self.map.prelude && !self.map.is_std(module) && in_prelude(name.as_str()) {
            self.warn(warning(
                Code::W1003,
                span,
                format!("`{name}` shadows a name of the prelude"),
                "The names of the prelude are visible in every module.",
                "choose another name",
            ));
        }
    }

    /// Whether `@when` keeps a node, reporting what is wrong with its attributes.
    fn admits(&self, file: FileId, node: &SyntaxNode) -> bool {
        let (keep, diags) = when::admit(build_config(self.cx), file, node);
        diags.into_iter().for_each(|d| self.emit(d));
        keep
    }

    fn file_attributes(&self, file: FileId, source: &SourceFile) {
        for attr in source.file_attrs() {
            let span = node_span(file, attr.syntax());
            let name = attr
                .name()
                .and_then(|n| n.ident())
                .map(|t| t.text().to_string())
                .unwrap_or_default();
            self.emit(match name.as_str() {
                "when" | "deprecated" | "doc_hidden" | "allow" | "warn" | "deny" => {
                    unsupported(span, &format!("the file attribute `@@{name}`"))
                }
                "no_prelude" => error(
                    Code::E1090,
                    span,
                    "`@@no_prelude` is used outside `std`",
                    "Some attributes belong to `std`.",
                    "remove the attribute",
                ),
                _ => error(
                    Code::E1016,
                    span,
                    format!("unknown file attribute `@@{name}`"),
                    "File attributes come from a closed list.",
                    "remove the attribute",
                ),
            });
        }
    }

    fn declare_module(&mut self, module: usize) {
        let file = self.map.modules[module].file;
        let (Some(tree), Some(parse)) = (item_tree(self.cx, file), parse_file(self.cx, file))
        else {
            return;
        };
        let root = parse.syntax();
        let source = SourceFile::cast_root(&root);
        self.file_attributes(file, &source);

        // The tree lists the same items in the same order as the source.
        let mut listed = tree.items.iter();
        for node in root.children() {
            let Some(item) = AstItem::cast(node) else {
                continue;
            };
            let Some(entry) = listed.find(|i| i.kind == item.syntax().kind()) else {
                continue;
            };
            if self.admits(file, item.syntax()) {
                self.declare_item(module, file, item, entry);
            }
        }
    }

    /// Declares the items written in the bodies of the definitions from `from`
    /// on, those they declare included. Returns how many have been read.
    fn declare_blocks(&mut self, from: usize) -> usize {
        let mut at = from;
        while at < self.map.defs.len() {
            self.declare_blocks_of(at);
            at += 1;
        }
        at
    }

    /// Declares the items of each block of a definition, imports included, in
    /// a namespace of the block. A block with imports only declares none.
    fn declare_blocks_of(&mut self, at: usize) {
        let data = &self.map.defs[at];
        let (def, ast, outer) = (data.def, data.ast, data.module);
        let Some(root) = ast_node(self.cx, ast) else {
            return;
        };
        let items = body_items(self.cx, ast, &root);
        let block_of = |node: &SyntaxNode| node.parent().filter(|p| p.kind() == SyntaxKind::BLOCK);
        let mut blocks: Vec<SyntaxNode> = items
            .iter()
            .filter(|(node, _)| node.kind() != SyntaxKind::IMPORT_ITEM)
            .filter_map(|(node, _)| block_of(node))
            .collect();
        // A block comes before the blocks inside it.
        blocks.sort_by_key(|b| b.text_range().start);
        blocks.dedup();
        if blocks.is_empty() {
            return;
        }
        let file = self.cx.lookup(ast).file;
        let mut modules: Vec<usize> = Vec::new();
        for block in &blocks {
            let around = block
                .ancestors()
                .skip(1)
                .find_map(|a| blocks.iter().position(|b| *b == a));
            let parent = around.map_or(outer, |at| modules[at]);
            let name = intern("block");
            let module_def = self.def_id(def, DefKind::Module, name);
            let module = self.map.modules.len();
            self.map.module_index.insert(module_def, module);
            self.map.modules.push(ModuleData {
                def: module_def,
                parent: Some(parent),
                file,
                children: Vec::new(),
                names: FxHashMap::default(),
                of: Some(def),
            });
            modules.push(module);
        }
        let mut place = 0;
        for (node, entry) in &items {
            let Some(block) = block_of(node) else {
                continue;
            };
            let Some(nth) = blocks.iter().position(|b| *b == block) else {
                continue;
            };
            let module = modules[nth];
            if node.kind() != SyntaxKind::IMPORT_ITEM {
                self.map.blocks.entry(entry.id).or_insert(module);
            }
            let Some(item) = AstItem::cast(node.clone()) else {
                continue;
            };
            // `@when` on anything around the item removes it too.
            let around = block.ancestors();
            let kept = around
                .into_iter()
                .all(|a| when::exists(build_config(self.cx), file, &a));
            if !kept || !self.admits(file, node) {
                continue;
            }
            let declared = self.map.defs.len();
            self.declare_item(module, file, item, entry);
            if node.kind() != SyntaxKind::IMPORT_ITEM {
                for data in &mut self.map.defs[declared..] {
                    if data.owner.is_none() {
                        data.local = Some((def, place));
                    }
                }
                place += 1;
            }
        }
    }

    /// Binds and resolves the imports from `from` on.
    fn imported(&mut self, from: usize) {
        self.bind_imports(from);
        for at in from..self.imports.len() {
            self.resolve_import(at);
        }
        self.check_duplicates(from);
        self.unnamed_traits(from);
    }

    fn declare_item(&mut self, module: usize, file: FileId, item: AstItem, entry: &Item) {
        let not_supported = |this: &mut Self, node: &dyn Fn() -> Option<(Symbol, Span)>, what| {
            let span = node_span(file, item.syntax());
            let named = node();
            this.emit(unsupported(named.map_or(span, |(_, s)| s), what));
            if let Some((name, span)) = named {
                this.declare(module, name, span, Entity::Unsupported, Vis::Public);
            }
        };
        match &item {
            AstItem::FnItem(f) => {
                self.function_qualifiers(file, f);
                self.declare_def(module, file, f, DefKind::Function, entry, &[]);
            }
            AstItem::StructItem(s) => {
                self.declare_def(module, file, s, DefKind::Struct, entry, &[]);
                self.derivable_item(module, s, entry);
            }
            AstItem::EnumItem(e) => {
                let variants: Vec<Symbol> = e
                    .variants()
                    .into_iter()
                    .flat_map(|list| list.variants())
                    .filter(|v| when::exists(build_config(self.cx), file, v.syntax()))
                    .filter_map(|v| Some(name_of(file, &v)?.0))
                    .collect();
                self.declare_def(module, file, e, DefKind::Enum, entry, &variants);
                self.derivable_item(module, e, entry);
            }
            AstItem::TypeItem(t) => {
                self.declare_def(module, file, t, DefKind::Alias, entry, &[]);
            }
            AstItem::TraitItem(t) => self.declare_trait(module, file, t, entry),
            AstItem::ImportItem(i) => {
                if let Some(tree) = i.tree() {
                    let mut leaf = 0;
                    let base = ImportData {
                        module,
                        name: intern(""),
                        vis: visibility(i),
                        ast: entry.id,
                        leaf: 0,
                    };
                    self.import_tree(file, base, &tree, &mut Vec::new(), &mut leaf);
                }
            }
            AstItem::ExtendItem(e) => self.extends.push(Extend {
                module,
                file,
                item: e.clone(),
                members: entry.members.clone(),
                ast: entry.id,
            }),
            AstItem::ClassItem(c) => {
                self.declare_def(module, file, c, DefKind::Class, entry, &[]);
                self.derivable_item(module, c, entry);
            }
            AstItem::ConstItem(c) => {
                self.declare_def(module, file, c, DefKind::Const, entry, &[]);
            }
            AstItem::StaticItem(s) => {
                self.declare_def(module, file, s, DefKind::Const, entry, &[]);
            }
            AstItem::IncludeItem(i) => {
                not_supported(self, &|| name_of(file, i), "foreign libraries");
            }
        }
    }

    /// Records a struct or enum that has `@derive`, if it was declared.
    fn derivable_item(&mut self, module: usize, node: &(impl HasName + HasAttrs), entry: &Item) {
        if !node.attrs().any(|a| when::attr_name(&a) == "derive") {
            return;
        }
        let file = self.map.modules[module].file;
        let binding =
            name_of(file, node).and_then(|(name, _)| self.map.modules[module].names.get(&name));
        if let Some(&Binding {
            entity: Entity::Def(def),
            ..
        }) = binding
            && self.spans_def(def, entry.id)
        {
            self.derivable.push((module, entry.id, def));
        }
    }

    fn function_qualifiers(&mut self, file: FileId, f: &FnItem) {
        if f.abi().is_some() {
            let span = name_of(file, f).map_or_else(|| node_span(file, f.syntax()), |(_, s)| s);
            self.emit(unsupported(span, "`extern` functions"));
        }
    }

    fn declare_def<N: HasName + HasVisibility + HasAttrs>(
        &mut self,
        module: usize,
        file: FileId,
        node: &N,
        kind: DefKind,
        entry: &Item,
        variants: &[Symbol],
    ) {
        let Some((name, span)) = name_of(file, node) else {
            return;
        };
        let def = self.def_id(self.map.modules[module].def, kind, name);
        let vis = visibility(node);
        self.define(DefData {
            def,
            kind,
            name,
            module,
            vis,
            ast: entry.id,
            owner: None,
            methods: Vec::new(),
            assoc: Vec::new(),
            variants: variants.to_vec(),
            local: None,
        });
        self.declare(module, name, span, Entity::Def(def), vis);
    }

    fn declare_trait(&mut self, module: usize, file: FileId, t: &TraitItem, entry: &Item) {
        self.declare_def(module, file, t, DefKind::Trait, entry, &[]);
        let Some((name, _)) = name_of(file, t) else {
            return;
        };
        // A second declaration of the name has no members.
        let Some(def) = self.map.modules[module]
            .names
            .get(&name)
            .and_then(|b| match b.entity {
                Entity::Def(def) if self.spans_def(def, entry.id) => Some(def),
                _ => None,
            })
        else {
            return;
        };
        let vis = visibility(t);
        if let Some(list) = t.members() {
            self.members(module, file, def, vis, list.members(), &entry.members);
        }
    }

    fn spans_def(&self, def: DefId, ast: AstId) -> bool {
        self.map
            .index
            .get(&def)
            .is_some_and(|&at| self.map.defs[at as usize].ast == ast)
    }

    /// Declares the members of a trait or a conformance.
    fn members(
        &mut self,
        module: usize,
        file: FileId,
        owner: DefId,
        vis: Vis,
        members: impl Iterator<Item = Member>,
        entries: &[Item],
    ) {
        let conformance = self
            .map
            .index
            .get(&owner)
            .is_some_and(|&at| self.map.defs[at as usize].kind == DefKind::Extend);
        let mut listed = entries.iter();
        for member in members {
            let Some(entry) = listed.find(|i| i.kind == member.syntax().kind()) else {
                continue;
            };
            if !self.admits(file, member.syntax()) {
                continue;
            }
            let (kind, found, public) = match &member {
                Member::FnItem(f) => {
                    self.function_qualifiers(file, f);
                    (DefKind::Function, name_of(file, f), f.visibility())
                }
                Member::AssocConst(c) => (DefKind::Const, name_of(file, c), c.visibility()),
                Member::AssocType(t) => (DefKind::AssocType, name_of(file, t), t.visibility()),
            };
            let Some((name, span)) = found else {
                continue;
            };
            if conformance && let Some(public) = public {
                self.emit(error(
                    Code::E3045,
                    node_span(file, public.syntax()),
                    "a member of a conformance takes no visibility",
                    "Members of a conformance are as visible as the trait.",
                    "remove `pub`",
                ));
            }
            self.member(module, owner, kind, (name, span), vis, entry.id);
        }
    }

    /// Adds one member to its owner, whose members have different names.
    fn member(
        &mut self,
        module: usize,
        owner: DefId,
        kind: DefKind,
        (name, span): (Symbol, Span),
        vis: Vis,
        ast: AstId,
    ) {
        let def = self.def_id(owner, kind, name);
        let at = self.map.index[&owner] as usize;
        let data = &self.map.defs[at];
        let taken = data.variants.contains(&name)
            || data.assoc.iter().any(|(n, _)| *n == name)
            || data.methods.iter().any(|(n, _)| *n == name)
                // Inherent blocks may share a function name.
                && (kind != DefKind::Function || matches!(data.kind, DefKind::Trait | DefKind::Extend));
        if taken {
            let what = match data.kind {
                DefKind::Trait => "trait",
                DefKind::Extend => "conformance",
                _ => "type",
            };
            self.emit(error(
                Code::E1003,
                span,
                format!("`{name}` is declared twice in one {what}"),
                "The members and variants of a type share a namespace.",
                "rename one of the two",
            ));
        } else if kind == DefKind::Function {
            self.map.defs[at].methods.push((name, def));
        } else {
            self.map.defs[at].assoc.push((name, def));
        }
        self.define(DefData {
            def,
            kind,
            name,
            module,
            vis,
            ast,
            owner: Some(owner),
            methods: Vec::new(),
            assoc: Vec::new(),
            variants: Vec::new(),
            local: None,
        });
    }

    /// Records what `std.prelude` gives and the traits of `std` the compiler
    /// knows.
    fn std_names(&mut self) {
        let map = &mut self.map;
        let in_std = |map: &DefMap, module: &str| {
            let root = map.modules.get(map.std_root)?;
            let module = intern(module);
            let found = root.children.iter().find(|(name, _)| *name == module);
            found.map(|&(_, at)| at)
        };
        let Some(prelude) = in_std(map, "prelude") else {
            return;
        };
        #[allow(clippy::disallowed_methods)] // Goes into another map.
        for (&name, binding) in &map.modules[prelude].names {
            map.prelude_names.insert(name, binding.entity);
        }
        for (variants, of) in [(["Some", "None"], "Option"), (["Ok", "Err"], "Result")] {
            if let Some(&Entity::Def(def)) = map.prelude_names.get(&intern(of)) {
                for name in variants {
                    let name = intern(name);
                    let declared = map.def(def).map_or(&[][..], |d| &d.variants);
                    if let Some(at) = declared.iter().position(|&v| v == name) {
                        map.prelude_names
                            .insert(name, Entity::Variant(def, at as u32));
                    }
                }
            }
        }
        for (lang, module, name) in Lang::all() {
            let binding = in_std(map, module)
                .and_then(|at| map.modules[at].names.get(&intern(&name)).copied());
            if let Some(Binding {
                entity: Entity::Def(def),
                ..
            }) = binding
            {
                map.lang.insert(lang, def);
            }
        }
    }

    /// The traits imported as `_`.
    fn unnamed_traits(&mut self, from: usize) {
        for at in from..self.imports.len() {
            let data = self.imports[at].data;
            if !self.imports[at].anonymous {
                continue;
            }
            let State::Done(entity) = self.states[at] else {
                continue;
            };
            match entity {
                Entity::Def(def) if self.map.def(def).is_some_and(|d| d.kind == DefKind::Trait) => {
                    self.map.unnamed.push((data.module, def, at as u32));
                }
                Entity::Error | Entity::Unsupported => {}
                _ => self.emit(error(
                    Code::E1002,
                    self.imports[at].name_span,
                    "name is not a trait, expected a trait",
                    "`as _` brings the methods of a trait into scope.",
                    "give the import a name",
                )),
            }
        }
    }

    fn import_tree(
        &mut self,
        file: FileId,
        base: ImportData,
        tree: &ImportTree,
        prefix: &mut Vec<(Symbol, Span)>,
        leaf: &mut u32,
    ) {
        let start = prefix.len();
        if let Some(path) = tree.path() {
            prefix.extend(path.segments().filter_map(|s| name_ref(file, &s)));
        }
        match tree.list() {
            Some(list) => {
                for inner in list.trees() {
                    mote_base::stack_guard(|| self.import_tree(file, base, &inner, prefix, leaf));
                }
            }
            None => {
                let alias = alias_of(file, tree);
                if let Some(&(last, last_span)) = prefix.last() {
                    let (name, name_span) = alias.unwrap_or((last, last_span));
                    self.imports.push(RawImport {
                        data: ImportData {
                            name,
                            leaf: *leaf,
                            ..base
                        },
                        path: prefix.clone(),
                        name_span,
                        bound: false,
                        anonymous: name.as_str() == "_",
                    });
                    *leaf += 1;
                }
            }
        }
        prefix.truncate(start);
    }

    /// Gives every import its name, so that paths can go through it.
    fn bind_imports(&mut self, from: usize) {
        for at in from..self.imports.len() {
            let ImportData {
                module, name, vis, ..
            } = self.imports[at].data;
            let taken = self.map.modules[module].names.get(&name).copied();
            let index = self.map.imports.len() as u32;
            self.map.imports.push(self.imports[at].data);
            if self.imports[at].anonymous {
                continue;
            }
            match taken {
                None => {
                    self.imports[at].bound = true;
                    self.shadowed_prelude(module, name, self.imports[at].name_span);
                    self.spans
                        .insert((module, name), self.imports[at].name_span);
                    let binding = Binding {
                        entity: Entity::Error,
                        vis,
                        import: Some(index),
                    };
                    self.map.modules[module].names.insert(name, binding);
                }
                Some(Binding { import: None, .. }) => {
                    let mut diag = error(
                        Code::E1004,
                        self.imports[at].name_span,
                        format!("the import `{name}` conflicts with a declaration"),
                        "An import never shadows a declaration.",
                        "import it under another name with `as`",
                    );
                    if let Some(&first) = self.spans.get(&(module, name)) {
                        diag = diag.secondary(first, "declared here");
                    }
                    self.emit(diag);
                }
                Some(_) => {}
            }
        }
        self.states.resize(self.imports.len(), State::NotStarted);
    }

    fn check_duplicates(&mut self, from: usize) {
        for at in from..self.imports.len() {
            let data = self.imports[at].data;
            let Some(first) = self.map.modules[data.module]
                .names
                .get(&data.name)
                .and_then(|b| b.import)
            else {
                continue;
            };
            let first = first as usize;
            if first == at {
                continue;
            }
            let (State::Done(mine), State::Done(theirs)) = (self.states[at], self.states[first])
            else {
                continue;
            };
            let span = self.imports[at].name_span;
            if mine == theirs {
                self.warn(
                    warning(
                        Code::W1001,
                        span,
                        format!("`{}` is imported twice", data.name),
                        "One import binds a name.",
                        "remove one of the imports",
                    )
                    .secondary(self.imports[first].name_span, "first imported here"),
                );
            } else if mine != Entity::Error && theirs != Entity::Error {
                self.emit(
                    error(
                        Code::E1004,
                        span,
                        format!("two imports bind `{}`", data.name),
                        "A scope has one namespace.",
                        "import one of them under another name with `as`",
                    )
                    .secondary(self.imports[first].name_span, "first imported here"),
                );
            }
        }
    }

    /// The entity an import names, following other imports.
    fn resolve_import(&mut self, at: usize) -> Entity {
        match self.states[at] {
            State::Done(entity) => return entity,
            State::InProgress => {
                self.cycle(at);
                return Entity::Error;
            }
            State::NotStarted => {}
        }
        self.states[at] = State::InProgress;
        self.stack.push(at);
        let (entity, level) = self.follow(at);
        self.stack.pop();
        // A cycle may have settled this import already.
        if let State::Done(entity) = self.states[at] {
            return entity;
        }
        self.states[at] = State::Done(entity);

        let data = self.imports[at].data;
        let mut vis = data.vis;
        if vis > level {
            self.emit(error(
                Code::E1031,
                self.imports[at].name_span,
                format!(
                    "`{}` is {} and cannot be re-exported as {}",
                    data.name,
                    level.describe(),
                    vis.describe()
                ),
                "A re-export is no more visible than its target.",
                "raise the visibility of the target or lower it here",
            ));
            vis = level;
        }
        if self.imports[at].bound
            && let Some(binding) = self.map.modules[data.module].names.get_mut(&data.name)
        {
            binding.entity = entity;
            binding.vis = vis;
        }
        entity
    }

    fn cycle(&mut self, at: usize) {
        let start = self.stack.iter().position(|&i| i == at).unwrap_or(0);
        let members: Vec<usize> = self.stack[start..].to_vec();
        let span = self.imports[at].path.last().map(|&(_, s)| s);
        let Some(span) = span else {
            return;
        };
        for &member in &members {
            self.states[member] = State::Done(Entity::Error);
        }
        if members.len() == 1 {
            // An import that only reaches itself names nothing.
            let name = self.imports[at].data.name;
            self.emit(error(
                Code::E1001,
                span,
                format!("cannot find `{name}`"),
                "An import names something declared or re-exported.",
                "check the spelling of the path",
            ));
            return;
        }
        let mut diag = error(
            Code::E1022,
            span,
            "these imports go round in a circle",
            "An import path ends at a declaration.",
            "import the declaring module's item directly",
        );
        for &member in &members[1..] {
            if let Some(&(_, span)) = self.imports[member].path.last() {
                diag = diag.secondary(span, "through this import");
            }
        }
        self.emit(diag);
    }

    /// Walks the path of an import and gives its target and the most
    /// visible level it may be re-exported at.
    fn follow(&mut self, at: usize) -> (Entity, Vis) {
        const FAILED: (Entity, Vis) = (Entity::Error, Vis::Public);
        let path = self.imports[at].path.clone();
        let module = self.imports[at].data.module;
        let Some(&(first, first_span)) = path.first() else {
            return FAILED;
        };
        let root = if self.map.is_std(module) {
            self.map.std_root
        } else {
            0
        };
        let mut entity = match first.as_str() {
            "pkg" => Entity::Module(self.map.modules[root].def),
            "self" => Entity::Module(self.map.modules[module].def),
            "std" => Entity::Module(self.map.modules[self.map.std_root].def),
            "super" => match self.map.modules[module].parent {
                Some(parent) => Entity::Module(self.map.modules[parent].def),
                None => {
                    self.emit(error(
                        Code::E1014,
                        first_span,
                        "the root module has no `super`",
                        "`super` names the parent module.",
                        "write `pkg` or `self`",
                    ));
                    return FAILED;
                }
            },
            _ => {
                self.emit(
                    error(
                        Code::E1020,
                        first_span,
                        format!("an import cannot start with `{first}`"),
                        "An import path starts with `pkg`, `super`, `self` or a package name.",
                        "write `self.` or `pkg.` in front",
                    )
                    .suggest_maybe(
                        first_span,
                        "start from this module",
                        format!("self.{first}"),
                    ),
                );
                return FAILED;
            }
        };
        let mut level = Vis::Public;
        for &(name, span) in &path[1..] {
            let binding = match self.map.member(entity, name, module) {
                Ok(binding) => binding,
                Err(error) => {
                    self.path_error(entity, name, span, error);
                    return FAILED;
                }
            };
            entity = binding.entity;
            level = binding.vis;
            if let Some(next) = binding.import {
                self.map.used.push(next);
                entity = self.resolve_import(next as usize);
                let target = self.imports[next as usize].data;
                level = self.map.modules[target.module]
                    .names
                    .get(&target.name)
                    .map_or(Vis::Public, |b| b.vis);
            }
            if matches!(entity, Entity::Error | Entity::Unsupported) {
                return (entity, Vis::Public);
            }
        }
        let span = path.last().map_or(first_span, |&(_, s)| s);
        match entity {
            Entity::Variant(..) => {
                self.emit(error(
                    Code::E1021,
                    span,
                    "an import cannot name a variant",
                    "Variants are reached through their enum.",
                    "import the enum and write `Enum.Variant`",
                ));
                return FAILED;
            }
            Entity::Def(def) if self.map.def(def).is_some_and(|d| d.owner.is_some()) => {
                self.emit(error(
                    Code::E1002,
                    span,
                    "name is a method, expected an importable name",
                    "Functions of a type are reached through the type.",
                    "import the type and write `Type.function`",
                ));
                return FAILED;
            }
            _ => {}
        }
        (entity, level)
    }

    fn path_error(&mut self, entity: Entity, name: Symbol, span: Span, problem: PathError) {
        let diag = match problem {
            PathError::NotFound => {
                let mut diag = error(
                    Code::E1001,
                    span,
                    format!("cannot find `{name}`"),
                    "An import names something declared or re-exported.",
                    "check the spelling of the path",
                );
                if let Entity::Module(def) = entity
                    && let Some(close) =
                        self.map.similar(self.map.module_index[&def], name.as_str())
                {
                    diag = diag.suggest_maybe(span, "a similar name exists", close);
                }
                diag
            }
            PathError::Private(owner) => error(
                Code::E1030,
                span,
                format!("`{name}` is private"),
                "A private name is visible in its module and below, a `pub(pkg)` one in its package.",
                "make it visible to this module, or use what is `pub`",
            )
            .note(format!(
                "it is declared in `{}`",
                self.map.module_path(owner)
            )),
            PathError::NoMembers => error(
                Code::E1001,
                span,
                format!("cannot find `{name}`"),
                "Only modules and types have members.",
                "shorten the path",
            ),
            PathError::Ambiguous => error(
                Code::E3060,
                span,
                format!("`{name}` is declared by more than one `extend` block"),
                "A name stands for one thing.",
                "name it through the type and its arguments",
            ),
            PathError::Unsupported => unsupported(span, "this part of `std`"),
            PathError::Silent => return,
        };
        self.emit(diag);
    }

    /// The struct or enum an inherent `extend` block names, following aliases.
    fn extended(&mut self, module: usize, file: FileId, ty: &Type) -> Option<DefId> {
        let span = node_span(file, ty.syntax());
        let (mut module, mut ty) = (module, ty.clone());
        // Aliases that were followed, so that a cycle ends.
        let mut seen = Vec::new();
        loop {
            let Type::PathType(path) = &ty else {
                self.foreign_extend(span);
                return None;
            };
            let segments: Vec<Symbol> = path
                .segments()
                .filter_map(|s| Some(name_ref(file, &s.name()?)?.0))
                .collect();
            let mut through = Vec::new();
            let resolved = self
                .map
                .resolve(module, &segments, &mut |import| through.push(import));
            self.map.used.append(&mut through);
            let def = match resolved {
                Ok(Binding {
                    entity: Entity::Def(def),
                    ..
                }) => def,
                Ok(Binding {
                    entity: Entity::Primitive(primitive),
                    ..
                }) => {
                    let owner = self.map.primitive_owner(primitive);
                    if owner.is_none() || !self.map.is_std(module) {
                        self.foreign_extend(span);
                        return None;
                    }
                    return owner;
                }
                Ok(Binding {
                    entity: Entity::Error | Entity::Unsupported,
                    ..
                })
                | Err((_, PathError::Silent)) => return None,
                _ => {
                    self.emit(error(
                        Code::E1001,
                        span,
                        "cannot find this type",
                        "`extend` adds functions to a type.",
                        "declare the type or import it",
                    ));
                    return None;
                }
            };
            let data = self.map.def(def)?;
            match data.kind {
                DefKind::Struct | DefKind::Class | DefKind::Enum
                    if self.map.is_std(data.module) && !self.map.is_std(module) =>
                {
                    self.foreign_extend(span);
                    return None;
                }
                DefKind::Struct | DefKind::Class | DefKind::Enum => return Some(def),
                DefKind::Alias if !seen.contains(&def) => {
                    seen.push(def);
                    module = data.module;
                    let item = ast_node(self.cx, data.ast).and_then(TypeItem::cast)?;
                    ty = item.ty()?;
                }
                // The cycle is reported where the alias is declared.
                DefKind::Alias => return None,
                kind => {
                    self.emit(error(
                        Code::E1002,
                        span,
                        format!("name is a {}, expected a type", kind.describe()),
                        "`extend` adds functions to a type.",
                        "name a struct or an enum",
                    ));
                    return None;
                }
            }
        }
    }

    fn foreign_extend(&mut self, span: Span) {
        self.emit(error(
            Code::E3040,
            span,
            "only the package that declares a type adds functions to it",
            "An `extend` block without a trait is for a type of this package.",
            "declare a trait and implement it for the type",
        ));
    }

    fn extends(&mut self) {
        for extend in std::mem::take(&mut self.extends) {
            let Extend {
                module,
                file,
                item,
                members,
                ast,
            } = extend;
            if item.trait_type().is_none()
                && let Some(token) = item.unsafe_token()
            {
                let span = crate::report::token_span(file, &token);
                self.emit(crate::report::misplaced_unsafe(span));
            }
            // Only a function has a condition on its const parameters.
            let conditions = item
                .syntax()
                .children()
                .filter_map(mote_syntax::ast::WhereClause::cast);
            for value in conditions.flat_map(|c| c.predicates().filter_map(|p| p.value())) {
                let span = crate::report::node_span(file, value.syntax());
                self.emit(unsupported(span, "a `where` condition outside a function"));
            }
            let listed = item.members().into_iter().flat_map(|l| l.members());
            if item.trait_type().is_some() {
                self.conformance_block(module, file, ast, listed, &members);
                continue;
            }
            self.inherent_block(module, file, ast, &item, &members);
        }
    }

    /// Declares the members of an `extend` block that names no trait.
    fn inherent_block(
        &mut self,
        module: usize,
        file: FileId,
        ast: AstId,
        item: &ExtendItem,
        members: &[Item],
    ) {
        let listed = item.members().into_iter().flat_map(|l| l.members());
        let Some(ty) = item.self_type() else {
            return;
        };
        if self.names_parameter(item, &ty) {
            self.foreign_extend(node_span(file, ty.syntax()));
            return;
        }
        let Some(owner) = self.extended(module, file, &ty) else {
            return;
        };
        self.map.extends.push((module, ast));
        let mut entries = members.iter();
        for member in listed {
            let Some(entry) = entries.find(|i| i.kind == member.syntax().kind()) else {
                continue;
            };
            if !self.admits(file, member.syntax()) {
                continue;
            }
            let (kind, found, vis) = match &member {
                Member::FnItem(f) => {
                    self.function_qualifiers(file, f);
                    (DefKind::Function, name_of(file, f), visibility(f))
                }
                Member::AssocConst(c) => (DefKind::Const, name_of(file, c), visibility(c)),
                // A type with a name of its own is an alias the type owns.
                Member::AssocType(t) => (DefKind::Alias, name_of(file, t), visibility(t)),
            };
            if let Some(found) = found {
                self.member(module, owner, kind, found, vis, entry.id);
            }
        }
    }

    /// Declares an `extend` block that gives a type a trait.
    fn conformance_block(
        &mut self,
        module: usize,
        file: FileId,
        ast: AstId,
        listed: impl Iterator<Item = Member>,
        members: &[Item],
    ) -> DefId {
        let parent = self.map.modules[module].def;
        let name = intern("extend");
        let def = self.def_id(parent, DefKind::Extend, name);
        self.define(DefData {
            def,
            kind: DefKind::Extend,
            name,
            module,
            vis: Vis::Public,
            ast,
            owner: None,
            methods: Vec::new(),
            assoc: Vec::new(),
            variants: Vec::new(),
            local: None,
        });
        self.members(module, file, def, Vis::Private, listed, members);
        def
    }

    /// Adds what every `@derive` writes. Generated text is read in a module
    /// with the names of the derived type's module, where `std` is `std`.
    fn derives(&mut self) {
        let mut generated: FxHashMap<usize, usize> = FxHashMap::default();
        for (module, ast, of) in std::mem::take(&mut self.derivable) {
            let mut through = Vec::new();
            let requested = derive::requested(self.cx, &self.map, module, ast, of, &mut through);
            self.map.used.append(&mut through);
            for request in requested {
                if request.body.is_some() {
                    self.derive_from_bodies(module, ast, of, request);
                    continue;
                }
                let into = match generated.get(&module) {
                    Some(&into) => into,
                    None => {
                        let into = self.generated_module(module);
                        generated.insert(module, into);
                        into
                    }
                };
                self.derive_one(into, of, request);
            }
        }
    }

    fn generated_module(&mut self, of: usize) -> usize {
        let data = &self.map.modules[of];
        let (def, file, outer, mut names) = (data.def, data.file, data.of, data.names.clone());
        let root = Binding {
            entity: Entity::Module(self.map.modules[self.map.std_root].def),
            vis: Vis::Private,
            import: None,
        };
        names.insert(intern("std"), root);
        self.map.modules.push(ModuleData {
            def,
            parent: Some(of),
            file,
            children: Vec::new(),
            names,
            of: outer,
        });
        self.map.modules.len() - 1
    }

    /// Declares the conformance of a derive from `@derivable` bodies, which
    /// has no members and no text: it stands at the declaration of `of`.
    fn derive_from_bodies(
        &mut self,
        module: usize,
        ast: AstId,
        of: DefId,
        request: derive::Requested,
    ) {
        let derive::Requested {
            file,
            at,
            trait_name,
            body,
        } = request;
        let extend = self.conformance_block(module, file, ast, std::iter::empty(), &[]);
        self.map.derives.push(Derived {
            of,
            extend,
            file,
            at,
            trait_name,
            body,
        });
    }

    fn derive_one(&mut self, module: usize, of: DefId, request: derive::Requested) {
        let derive::Requested {
            file,
            at,
            trait_name,
            body,
        } = request;
        let (Some(tree), Some(parse)) = (item_tree(self.cx, file), parse_file(self.cx, file))
        else {
            return;
        };
        let root = parse.syntax();
        let mut entries = tree.items.iter();
        for node in root.children() {
            let Some(item) = AstItem::cast(node) else {
                continue;
            };
            let Some(entry) = entries.find(|i| i.kind == item.syntax().kind()) else {
                continue;
            };
            let AstItem::ExtendItem(block) = item else {
                continue;
            };
            if block.trait_type().is_none() {
                self.inherent_block(module, file, entry.id, &block, &entry.members);
                continue;
            }
            let listed = block.members().into_iter().flat_map(|l| l.members());
            let extend = self.conformance_block(module, file, entry.id, listed, &entry.members);
            self.map.derives.push(Derived {
                of,
                extend,
                file,
                at,
                trait_name,
                body,
            });
        }
    }

    /// Whether the extended type is one of the block's own parameters.
    fn names_parameter(&self, item: &ExtendItem, ty: &Type) -> bool {
        let Type::PathType(path) = ty else {
            return false;
        };
        let Some(written) = path.segments().next().and_then(|s| s.name()?.ident()) else {
            return false;
        };
        let params = item.generic_params().into_iter().flat_map(|l| l.params());
        params
            .filter_map(|p| p.name()?.ident())
            .any(|name| name.text() == written.text())
    }
}
