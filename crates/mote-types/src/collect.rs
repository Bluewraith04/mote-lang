//! Builds the [`DefMap`]: declarations, imports, then `extend` blocks.

use mote_base::{Code, FileId, Span, Symbol, intern};
use mote_db::Cx;
use mote_db::syntax::{Item, item_tree, parse_file};
use mote_syntax::ast::Item as AstItem;
use mote_syntax::ast::*;
use rustc_hash::FxHashMap;

use crate::defs::{
    Binding, DefData, DefMap, Entity, ImportData, ModuleData, PathError, StdModule, Vis, prelude,
};
use crate::modules::{module_tree, package};
use crate::report::{attributes, error, node_span, unsupported, warning};
use crate::ty::{DefId, DefKey, DefKind};

/// One name of an import line before it is resolved.
struct RawImport {
    data: ImportData,
    /// Each segment with its span.
    path: Vec<(Symbol, Span)>,
    name_span: Span,
    /// Whether the name is the one the module's namespace holds.
    bound: bool,
}

#[derive(Clone, Copy)]
enum State {
    NotStarted,
    InProgress,
    Done(Entity),
}

struct Extend {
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

pub fn name_ref(file: FileId, name: &NameRef) -> Option<(Symbol, Span)> {
    Some((intern(name.ident()?.text()), node_span(file, name.syntax())))
}

pub fn collect(cx: &Cx<'_>) -> DefMap {
    let tree = module_tree(cx, ());
    let mut map = DefMap {
        prelude: package(cx, ()).is_some_and(|p| p.prelude),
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
    };
    for module in 0..collector.map.modules.len() {
        collector.declare_module(module);
    }
    collector.bind_imports();
    for at in 0..collector.imports.len() {
        collector.resolve_import(at);
    }
    collector.check_duplicates();
    collector.extends();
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
        self.shadowed_prelude(name, span);
        self.spans.insert((module, name), span);
        let binding = Binding {
            entity,
            vis,
            import: None,
        };
        self.map.modules[module].names.insert(name, binding);
    }

    fn shadowed_prelude(&self, name: Symbol, span: Span) {
        if self.map.prelude && prelude(name.as_str()).is_some() {
            self.warn(warning(
                Code::W1003,
                span,
                format!("`{name}` shadows a name of the prelude"),
                "The names of the prelude are visible in every module.",
                "choose another name",
            ));
        }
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
            self.declare_item(module, file, item, entry);
        }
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
                self.generics(file, s.generic_params().map(|g| g.syntax().clone()));
                self.generics(file, s.where_clause().map(|w| w.syntax().clone()));
            }
            AstItem::EnumItem(e) => {
                let variants: Vec<Symbol> = e
                    .variants()
                    .into_iter()
                    .flat_map(|list| list.variants())
                    .filter_map(|v| Some(name_of(file, &v)?.0))
                    .collect();
                self.declare_def(module, file, e, DefKind::Enum, entry, &variants);
                self.generics(file, e.generic_params().map(|g| g.syntax().clone()));
                self.generics(file, e.where_clause().map(|w| w.syntax().clone()));
            }
            AstItem::TypeItem(t) => {
                self.declare_def(module, file, t, DefKind::Alias, entry, &[]);
                self.generics(file, t.generic_params().map(|g| g.syntax().clone()));
            }
            AstItem::ImportItem(i) => {
                attributes(file, i).into_iter().for_each(|d| self.emit(d));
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
            }),
            AstItem::ClassItem(c) => not_supported(self, &|| name_of(file, c), "classes"),
            AstItem::TraitItem(t) => not_supported(self, &|| name_of(file, t), "traits"),
            AstItem::ConstItem(c) => not_supported(self, &|| name_of(file, c), "constants"),
            AstItem::StaticItem(s) => not_supported(self, &|| name_of(file, s), "statics"),
            AstItem::IncludeItem(i) => {
                not_supported(self, &|| name_of(file, i), "foreign libraries");
            }
        }
    }

    fn function_qualifiers(&mut self, file: FileId, f: &FnItem) {
        self.generics(file, f.generic_params().map(|g| g.syntax().clone()));
        self.generics(file, f.where_clause().map(|w| w.syntax().clone()));
        if f.abi().is_some() || f.unsafe_token().is_some() {
            let span = name_of(file, f).map_or_else(|| node_span(file, f.syntax()), |(_, s)| s);
            let what = match f.abi() {
                Some(_) => "`extern` functions",
                None => "`unsafe` functions",
            };
            self.emit(unsupported(span, what));
        }
    }

    fn generics(&self, file: FileId, node: Option<mote_syntax::SyntaxNode>) {
        if let Some(node) = node {
            self.emit(unsupported(node_span(file, &node), "generics"));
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
        attributes(file, node)
            .into_iter()
            .for_each(|d| self.emit(d));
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
            variants: variants.to_vec(),
        });
        self.declare(module, name, span, Entity::Def(def), vis);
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
                let alias = name_of(file, tree);
                if let Some(&(last, last_span)) = prefix.last() {
                    let (name, name_span) = alias.unwrap_or((last, last_span));
                    if name.as_str() == "_" {
                        self.emit(unsupported(name_span, "imports of traits"));
                    } else {
                        self.imports.push(RawImport {
                            data: ImportData {
                                name,
                                leaf: *leaf,
                                ..base
                            },
                            path: prefix.clone(),
                            name_span,
                            bound: false,
                        });
                    }
                    *leaf += 1;
                }
            }
        }
        prefix.truncate(start);
    }

    /// Gives every import its name, so that paths can go through it.
    fn bind_imports(&mut self) {
        for at in 0..self.imports.len() {
            let ImportData {
                module, name, vis, ..
            } = self.imports[at].data;
            let taken = self.map.modules[module].names.get(&name).copied();
            let index = self.map.imports.len() as u32;
            self.map.imports.push(self.imports[at].data);
            match taken {
                None => {
                    self.imports[at].bound = true;
                    self.shadowed_prelude(name, self.imports[at].name_span);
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
        self.states = vec![State::NotStarted; self.imports.len()];
    }

    fn check_duplicates(&mut self) {
        for at in 0..self.imports.len() {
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
        let mut entity = match first.as_str() {
            "pkg" => Entity::Module(self.map.modules[0].def),
            "self" => Entity::Module(self.map.modules[module].def),
            "std" => Entity::Std(StdModule::Root),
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
                "A private name is visible in its module and the modules below it.",
                "make it `pub(pkg)` or `pub`",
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
            PathError::Unsupported => unsupported(span, "this part of `std`"),
            PathError::Silent => return,
        };
        self.emit(diag);
    }

    /// The type an `extend` block names, following aliases.
    fn extended(&mut self, module: usize, file: FileId, ty: &Type) -> Option<DefId> {
        let span = node_span(file, ty.syntax());
        let Type::PathType(path) = ty else {
            self.emit(unsupported(span, "`extend` of a built-in type"));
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
        match resolved {
            Ok(Binding {
                entity: Entity::Def(def),
                ..
            }) => {
                let data = self.map.def(def)?;
                match data.kind {
                    DefKind::Struct | DefKind::Enum => Some(def),
                    DefKind::Alias => {
                        self.emit(unsupported(span, "`extend` through a type alias"));
                        None
                    }
                    _ => {
                        self.emit(error(
                            Code::E1002,
                            span,
                            format!("name is a {}, expected a type", data.kind.describe()),
                            "`extend` adds functions to a type.",
                            "name a struct or an enum",
                        ));
                        None
                    }
                }
            }
            Ok(Binding {
                entity: Entity::Primitive(_),
                ..
            }) => {
                self.emit(unsupported(span, "`extend` of a built-in type"));
                None
            }
            Ok(Binding {
                entity: Entity::Error | Entity::Unsupported,
                ..
            })
            | Err((_, PathError::Silent)) => None,
            _ => {
                self.emit(error(
                    Code::E1001,
                    span,
                    "cannot find this type",
                    "`extend` adds functions to a type.",
                    "declare the type or import it",
                ));
                None
            }
        }
    }

    fn extends(&mut self) {
        for extend in std::mem::take(&mut self.extends) {
            let Extend {
                module,
                file,
                item,
                members,
            } = extend;
            attributes(file, &item)
                .into_iter()
                .for_each(|d| self.emit(d));
            self.generics(file, item.generic_params().map(|g| g.syntax().clone()));
            self.generics(file, item.where_clause().map(|w| w.syntax().clone()));
            if let Some(token) = item.unsafe_token() {
                let span = crate::report::token_span(file, &token);
                self.emit(unsupported(span, "`unsafe` blocks of functions"));
            }
            if let Some(conformance) = item.trait_type() {
                let span = node_span(file, conformance.syntax());
                self.emit(unsupported(span, "traits"));
                continue;
            }
            let Some(ty) = item.self_type() else {
                continue;
            };
            let Some(owner) = self.extended(module, file, &ty) else {
                continue;
            };
            let Some(list) = item.members() else {
                continue;
            };
            let mut listed = members.iter();
            for member in list.members() {
                let Some(entry) = listed.find(|i| i.kind == member.syntax().kind()) else {
                    continue;
                };
                match member {
                    Member::FnItem(f) => self.method(module, file, owner, &f, entry),
                    Member::AssocConst(c) => {
                        let span = node_span(file, c.syntax());
                        self.emit(unsupported(span, "constants"));
                    }
                    Member::AssocType(t) => {
                        let span = node_span(file, t.syntax());
                        self.emit(unsupported(span, "associated types"));
                    }
                }
            }
        }
    }

    fn method(&mut self, module: usize, file: FileId, owner: DefId, f: &FnItem, entry: &Item) {
        self.function_qualifiers(file, f);
        attributes(file, f).into_iter().for_each(|d| self.emit(d));
        let Some((name, span)) = name_of(file, f) else {
            return;
        };
        let def = self.def_id(owner, DefKind::Function, name);
        let at = self.map.index[&owner] as usize;
        let data = &self.map.defs[at];
        if data.variants.contains(&name) || data.methods.iter().any(|(n, _)| *n == name) {
            self.emit(error(
                Code::E1003,
                span,
                format!("`{name}` is declared twice in one type"),
                "The functions and variants of a type share a namespace.",
                "rename one of the two",
            ));
        } else {
            self.map.defs[at].methods.push((name, def));
        }
        self.define(DefData {
            def,
            kind: DefKind::Function,
            name,
            module,
            vis: visibility(f),
            ast: entry.id,
            owner: Some(owner),
            methods: Vec::new(),
            variants: Vec::new(),
        });
    }
}
