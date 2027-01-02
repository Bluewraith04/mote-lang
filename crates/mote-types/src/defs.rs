//! What each module of the package declares and imports.

use std::sync::Arc;

use mote_base::FxHashMap;
use mote_base::{StableHash, StableHasher, Symbol};
use mote_db::syntax::AstId;
use mote_db::{Cx, query};

use crate::collect::collect;
use crate::lang::Lang;
use crate::ty::{DefId, DefKind, IntTy, Ty};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Vis {
    /// The declaring module and the modules below it.
    Private,
    Package,
    Public,
}

impl Vis {
    pub fn describe(self) -> &'static str {
        match self {
            Vis::Private => "private",
            Vis::Package => "pub(pkg)",
            Vis::Public => "pub",
        }
    }
}

/// The structs of `std.mem` that are one address each.
const POINTERS: [(&str, Pointer); 4] = [
    ("UnsafePointer", Pointer::new(false, false)),
    ("UnsafeMutablePointer", Pointer::new(false, true)),
    ("UnsafeRawPointer", Pointer::new(true, false)),
    ("UnsafeMutableRawPointer", Pointer::new(true, true)),
];

/// What a thin pointer of `std.mem` allows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pointer {
    /// It addresses bytes of no type.
    pub raw: bool,
    pub writes: bool,
}

impl Pointer {
    const fn new(raw: bool, writes: bool) -> Pointer {
        Pointer { raw, writes }
    }
}

/// The functions of `std` that the compiler provides itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Builtin {
    /// `std.sys.write`.
    Write,
    /// `std.sys.exit`.
    Exit,
    /// The count of the bytes of a text. Only `std` names this and the next two.
    ByteLength,
    /// Writes the low bytes of a word.
    WritePacked,
    /// Faults because standard output could not be written.
    BrokenPipe,
    /// Faults because a caller broke what a function asks of it.
    ContractViolated,
    /// Faults after the caller wrote what went wrong to standard error.
    ReportedFault,
    /// `std.sys.page_size`.
    PageSize,
}

impl Builtin {
    pub fn path(self) -> &'static str {
        match self {
            Builtin::Write => "std.sys.write",
            Builtin::Exit => "std.sys.exit",
            Builtin::ByteLength => "std.sys.byte_length",
            Builtin::WritePacked => "std.sys.write_packed",
            Builtin::BrokenPipe => "std.sys.broken_pipe",
            Builtin::ContractViolated => "std.sys.contract_violated",
            Builtin::ReportedFault => "std.sys.reported_fault",
            Builtin::PageSize => "std.sys.page_size",
        }
    }

    pub fn params(self) -> &'static [(&'static str, Ty)] {
        match self {
            Builtin::Write => &[("fd", Ty::INT), ("text", Ty::StrSlice)],
            Builtin::Exit => &[("code", Ty::INT)],
            Builtin::ByteLength => &[("text", Ty::StrSlice)],
            Builtin::WritePacked => &[
                ("fd", Ty::INT),
                ("bytes", Ty::Int(IntTy::U32)),
                ("count", Ty::INT),
            ],
            Builtin::PageSize
            | Builtin::BrokenPipe
            | Builtin::ContractViolated
            | Builtin::ReportedFault => &[],
        }
    }

    pub fn ret(self) -> Ty {
        match self {
            Builtin::Write | Builtin::ByteLength | Builtin::WritePacked => Ty::INT,
            Builtin::PageSize => Ty::Int(IntTy::USize),
            Builtin::Exit
            | Builtin::BrokenPipe
            | Builtin::ContractViolated
            | Builtin::ReportedFault => Ty::Never,
        }
    }
}

/// What a name stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Entity {
    Module(DefId),
    Def(DefId),
    Primitive(Ty),
    Builtin(Builtin),
    /// A variant of an enum, by position.
    Variant(DefId, u32),
    /// A name of something that was reported as not supported.
    Unsupported,
    /// A name that failed to resolve and was reported.
    Error,
}

/// The names of the prelude that stand for nothing this compiler implements.
const UNSUPPORTED_PRELUDE: &[&str] = &[
    "List",
    "Slice",
    "MutSlice",
    "Range",
    "RangeInclusive",
    "AnyError",
    "Hash",
    "Debug",
    "Display",
    "ToString",
    "From",
    "Into",
    "TryFrom",
    "Iter",
    "IntoIter",
    "IterExt",
    "FromIter",
    "Extend",
    "Drop",
    "Close",
    "Send",
    "Copyable",
    "Error",
    "print",
    "println",
    "eprint",
    "eprintln",
    "fault",
    "debug_assert",
    "unreachable",
    "todo",
    "fail",
    "min",
    "max",
    "clamp",
    "drop",
    "dbg",
];

/// The names of the prelude that `std` declares, and the variants among them.
const DECLARED_PRELUDE: &[&str] = &[
    "Box",
    "Bytes",
    "Clone",
    "Default",
    "Eq",
    "FromStr",
    "Map",
    "Set",
    "Ord",
    "Ordering",
    "TotalOrd",
    "Option",
    "Some",
    "None",
    "Result",
    "Ok",
    "Err",
    "assert",
    "assert_eq",
    "assert_ne",
];

/// Whether `name` is a name of the prelude.
pub fn in_prelude(name: &str) -> bool {
    built_in(name).is_some() || DECLARED_PRELUDE.contains(&name)
}

/// What a prelude name that `std` does not declare stands for, if it is one.
pub fn built_in(name: &str) -> Option<Entity> {
    if let Some(ty) = Ty::primitive(name) {
        return Some(Entity::Primitive(ty));
    }
    UNSUPPORTED_PRELUDE
        .contains(&name)
        .then_some(Entity::Unsupported)
}

/// A name in a module's namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    pub entity: Entity,
    pub vis: Vis,
    /// The import that made the binding, in [`DefMap::imports`].
    pub import: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleData {
    pub def: DefId,
    pub parent: Option<usize>,
    pub file: mote_base::FileId,
    pub children: Vec<(Symbol, usize)>,
    pub names: FxHashMap<Symbol, Binding>,
    /// The item whose body holds the block, for the names a block declares.
    pub of: Option<DefId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefData {
    pub def: DefId,
    pub kind: DefKind,
    pub name: Symbol,
    pub module: usize,
    pub vis: Vis,
    pub ast: AstId,
    /// The type, trait or conformance this is a member of.
    pub owner: Option<DefId>,
    /// The functions of a type's `extend` blocks, of a trait or of a
    /// conformance.
    pub methods: Vec<(Symbol, DefId)>,
    /// The associated types and constants, likewise.
    pub assoc: Vec<(Symbol, DefId)>,
    /// The variant names of an enum.
    pub variants: Vec<Symbol>,
    /// For an item written in a body: the item around it and its place among
    /// those written there.
    pub local: Option<(DefId, u32)>,
}

/// One name that an import line binds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImportData {
    pub module: usize,
    pub name: Symbol,
    pub vis: Vis,
    /// The import item and the place of the name among those it binds.
    pub ast: AstId,
    pub leaf: u32,
}

/// The names of the package.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DefMap {
    pub modules: Vec<ModuleData>,
    /// In module order, then source order.
    pub defs: Vec<DefData>,
    pub imports: Vec<ImportData>,
    /// The imports that other imports and `extend` blocks go through.
    pub used: Vec<u32>,
    /// The `extend` blocks of the structs and enums, with their modules.
    pub extends: Vec<(usize, AstId)>,
    /// The traits each module imported as `_`, with the import.
    pub unnamed: Vec<(usize, DefId, u32)>,
    pub index: FxHashMap<DefId, u32>,
    pub module_index: FxHashMap<DefId, usize>,
    pub prelude: bool,
    /// The position of the root of `std`; its modules follow it.
    pub std_root: usize,
    /// The position of the first module that is no file or inline module; the
    /// modules of `std` are those before it.
    pub generated_from: usize,
    /// What `@derive` added.
    pub derives: Vec<crate::derive::Derived>,
    /// The package sees what `std` declares `pub(pkg)`.
    pub std_internals: bool,
    /// The blocks that declare names, each by its first item.
    pub blocks: FxHashMap<AstId, usize>,
    /// The names that `std.prelude` gives every module.
    pub prelude_names: FxHashMap<Symbol, Entity>,
    /// The traits of `std` the compiler knows.
    pub lang: FxHashMap<Lang, DefId>,
}

impl StableHash for DefMap {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_u64(self.modules.len() as u64);
        for module in &self.modules {
            hasher.write_u32(module.def.index());
            hasher.write_u32(module.names.len() as u32);
        }
        hasher.write_u64(self.defs.len() as u64);
        for def in &self.defs {
            hasher.write_u32(def.def.index());
            hasher.write_u32(def.ast.index());
            hasher.write_u8(def.vis as u8);
            def.variants.stable_hash(hasher);
        }
        hasher.write_u64(self.imports.len() as u64);
        for import in &self.imports {
            hasher.write_u32(import.ast.index());
            import.name.stable_hash(hasher);
        }
        self.prelude.stable_hash(hasher);
        hasher.write_u64(self.std_root as u64);
        self.std_internals.stable_hash(hasher);
        for derived in &self.derives {
            hasher.write_u32(derived.at.file.index());
            hasher.write_u32(derived.at.lo());
            hasher.write_u32(derived.body.index());
        }
        hasher.write_u64(self.prelude_names.len() as u64);
        for (_, ast) in &self.extends {
            hasher.write_u32(ast.index());
        }
        for &(module, def, _) in &self.unnamed {
            hasher.write_u64(module as u64);
            hasher.write_u32(def.index());
        }
    }
}

/// Why a path segment names nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathError {
    NotFound,
    /// The name exists but is visible only in and below a module.
    Private(usize),
    /// The entity before the segment has no members.
    NoMembers,
    Unsupported,
    /// Several `extend` blocks declare the name.
    Ambiguous,
    /// The segment follows something already reported.
    Silent,
}

impl DefMap {
    pub fn def(&self, def: DefId) -> Option<&DefData> {
        self.index.get(&def).map(|&at| &self.defs[at as usize])
    }

    /// Whether something declared at `vis` in `from` is visible in `at`.
    pub fn visible(&self, vis: Vis, from: usize, at: usize) -> bool {
        // What a function body declares is as private as its module.
        let written = |module: usize| match self.modules[module].parent {
            Some(parent) if module >= self.generated_from => parent,
            _ => module,
        };
        let from = written(from);
        let one_package = self.is_std(from) == self.is_std(written(at));
        vis == Vis::Public
            || (vis == Vis::Package && (one_package || self.std_internals))
            || std::iter::successors(Some(at), |&m| self.modules[m].parent).any(|m| m == from)
    }

    /// Whether a module is part of `std`.
    pub fn is_std(&self, module: usize) -> bool {
        (self.std_root..self.generated_from).contains(&module)
    }

    /// Whether `def` is a class, whose values are references to heap objects.
    pub fn is_class(&self, def: DefId) -> bool {
        self.def(def).is_some_and(|d| d.kind == DefKind::Class)
    }

    /// The struct of `std` that is a fixed array.
    pub fn array_def(&self) -> Option<DefId> {
        self.std_item("array", "Array")
    }

    /// The struct of `std` that is the tuple of `arity` elements.
    pub fn tuple_def(&self, arity: usize) -> Option<DefId> {
        self.std_item("tuple", &format!("Tuple{arity}"))
    }

    /// Whether `def` is the struct of a tuple type.
    pub fn is_tuple(&self, def: DefId) -> bool {
        self.def(def)
            .is_some_and(|d| self.is_std(d.module) && self.module_path(d.module) == "std.tuple")
    }

    /// The type whose layout a value of `ty` has: a slice is a length and an
    /// address, as a `StrSlice` is, and a reference or a pointer is one
    /// address, as a `String` is.
    pub fn represented(&self, ty: Ty) -> Ty {
        let Ty::Adt(def, _) = ty else {
            return ty;
        };
        let def = Some(def);
        if def == self.std_item("list", "Slice") || def == self.std_item("list", "MutSlice") {
            Ty::StrSlice
        } else if def == self.std_item("list", "MutRef")
            || def == self.std_item("list", "Ref")
            || def == self.std_item("arena", "ArenaRef")
            || def.and_then(|d| self.pointer(d)).is_some()
        {
            Ty::String
        } else {
            ty
        }
    }

    /// What `def` allows, if it is one of the four thin pointers of `std.mem`.
    pub fn pointer(&self, def: DefId) -> Option<Pointer> {
        POINTERS
            .iter()
            .find(|(name, _)| self.std_item("mem", name) == Some(def))
            .map(|&(_, pointer)| pointer)
    }

    /// The element of a `Slice` or a `MutSlice`.
    pub fn slice_element(&self, ty: Ty) -> Option<Ty> {
        match ty {
            Ty::Adt(_, args) if self.represented(ty) == Ty::StrSlice => {
                args.as_slice().first().copied()
            }
            _ => None,
        }
    }

    /// The declaration `name` of the module `module` of `std`.
    pub fn std_item(&self, module: &str, name: &str) -> Option<DefId> {
        let mut at = self.std_root;
        for segment in module.split('.') {
            let segment = mote_base::intern(segment);
            let children = &self.modules.get(at)?.children;
            at = children.iter().find(|(n, _)| *n == segment)?.1;
        }
        match self.modules[at].names.get(&mote_base::intern(name))?.entity {
            Entity::Def(def) => Some(def),
            _ => None,
        }
    }

    /// The declaration of `std` that the methods of a built-in type belong to.
    pub fn primitive_owner(&self, ty: Ty) -> Option<DefId> {
        match ty {
            Ty::Int(int) => self.std_item("num", &format!("Owner{}", int.name())),
            Ty::Char => self.std_item("text", "OwnerChar"),
            Ty::String => self.std_item("text", "OwnerString"),
            Ty::StrSlice => self.std_item("text", "OwnerStrSlice"),
            _ => None,
        }
    }

    /// The trait of `std` that the compiler knows as `lang`.
    pub fn lang_item(&self, lang: Lang) -> Option<DefId> {
        self.lang.get(&lang).copied()
    }

    /// Which trait the compiler knows `def` is.
    pub fn lang_of(&self, def: DefId) -> Option<Lang> {
        let module = self.def(def)?.module;
        #[allow(clippy::disallowed_methods)] // A definition is listed once.
        let mut entries = self.lang.iter().filter(|_| self.is_std(module));
        entries.find(|&(_, &d)| d == def).map(|(&lang, _)| lang)
    }

    /// A bare name as seen by a module: its own names, then the prelude.
    pub fn lookup(&self, module: usize, name: Symbol) -> Option<Binding> {
        let mut around = self.scopes(module);
        if let Some(&binding) = around.find_map(|at| self.modules[at].names.get(&name)) {
            return Some(binding);
        }
        let declared = self.prelude_names.get(&name).copied();
        let entity = declared
            .or_else(|| built_in(name.as_str()))
            .filter(|_| self.prelude)?;
        Some(Binding {
            entity,
            vis: Vis::Public,
            import: None,
        })
    }

    /// A module and, for the names of a block, everything around the block up
    /// to the module that holds it.
    pub fn scopes(&self, module: usize) -> impl Iterator<Item = usize> {
        std::iter::successors(Some(module), |&at| {
            let data = &self.modules[at];
            data.parent.filter(|_| data.of.is_some())
        })
    }

    /// The module that `module` is written in.
    pub fn written_in(&self, module: usize) -> usize {
        self.scopes(module).last().unwrap_or(module)
    }

    /// The full name of a definition: its module, its type and its name. An
    /// item written in a body takes the name of the item around it.
    pub fn path(&self, data: &DefData) -> String {
        if let Some((around, place)) = data.local {
            let around = self
                .def(around)
                .map(|d| mote_base::stack_guard(|| self.path(d)));
            return format!("{}.L{place}{}", around.unwrap_or_default(), data.name);
        }
        let owner = data.owner.and_then(|o| self.def(o));
        let around = match owner {
            Some(owner) if owner.local.is_some() => self.path(owner),
            Some(owner) => format!("{}.{}", self.module_path(data.module), owner.name),
            None => self.module_path(data.module),
        };
        format!("{around}.{}", data.name)
    }

    /// The path of a module as written from the root of its package.
    pub fn module_path(&self, module: usize) -> String {
        // A body's items are of the module around it.
        if module >= self.generated_from
            && let Some(of) = self.modules[module].parent
        {
            return self.module_path(of);
        }
        match self.modules[module].parent {
            None if self.is_std(module) => "std".to_string(),
            None => "pkg".to_string(),
            Some(parent) => {
                let name = self.modules[parent]
                    .children
                    .iter()
                    .find(|&&(_, child)| child == module)
                    .map_or("?", |(name, _)| name.as_str());
                format!("{}.{name}", self.module_path(parent))
            }
        }
    }

    /// The member `name` of `entity`, seen from the module `at`.
    pub fn member(&self, entity: Entity, name: Symbol, at: usize) -> Result<Binding, PathError> {
        let public = |entity| Binding {
            entity,
            vis: Vis::Public,
            import: None,
        };
        match entity {
            Entity::Module(def) => {
                let module = self.module_index[&def];
                let data = &self.modules[module];
                let of_std = self.is_std(module) && !self.is_std(at);
                // The compiler provides the functions of `std.sys`.
                if self.is_std(module) && self.module_path(module) == "std.sys" {
                    let builtin = match name.as_str() {
                        "write" => Builtin::Write,
                        "exit" => Builtin::Exit,
                        "page_size" => Builtin::PageSize,
                        "byte_length" if !of_std => Builtin::ByteLength,
                        "write_packed" if !of_std => Builtin::WritePacked,
                        "broken_pipe" if !of_std => Builtin::BrokenPipe,
                        "contract_violated" if !of_std => Builtin::ContractViolated,
                        "reported_fault" if !of_std => Builtin::ReportedFault,
                        _ => return Err(PathError::Unsupported),
                    };
                    return Ok(public(Entity::Builtin(builtin)));
                }
                let own = data.names.get(&name).copied();
                // A child module wins over an import of the same name.
                if let Some(&(_, child)) = data.children.iter().find(|(n, _)| *n == name)
                    && own.is_none_or(|b| b.import.is_some())
                {
                    return Ok(public(Entity::Module(self.modules[child].def)));
                }
                // The prelude also has the names that nothing declares.
                if own.is_none() && self.is_std(module) && self.module_path(module) == "std.prelude"
                {
                    match built_in(name.as_str()) {
                        Some(Entity::Unsupported) => return Err(PathError::Unsupported),
                        Some(entity) => return Ok(public(entity)),
                        None => {}
                    }
                }
                // A name `std` lacks may be one this compiler lacks.
                let missing = if of_std {
                    PathError::Unsupported
                } else {
                    PathError::NotFound
                };
                let binding = own.ok_or(missing)?;
                if self.visible(binding.vis, module, at) {
                    Ok(binding)
                } else {
                    Err(PathError::Private(module))
                }
            }
            Entity::Def(def) => {
                let data = self.def(def).ok_or(PathError::Silent)?;
                if let Some(at) = data.variants.iter().position(|&v| v == name) {
                    return Ok(public(Entity::Variant(def, at as u32)));
                }
                let mut named = data.methods.iter().filter(|(n, _)| *n == name);
                if let Some(&(_, method)) = named.next() {
                    if named.next().is_some() {
                        return Err(PathError::Ambiguous);
                    }
                    let method = self.def(method).ok_or(PathError::Silent)?;
                    if !self.visible(method.vis, method.module, at) {
                        return Err(PathError::Private(method.module));
                    }
                    return Ok(public(Entity::Def(method.def)));
                }
                if let Some(&(_, item)) = data.assoc.iter().find(|(n, _)| *n == name) {
                    return Ok(public(Entity::Def(item)));
                }
                Err(match data.kind {
                    DefKind::Function => PathError::NoMembers,
                    _ => PathError::NotFound,
                })
            }
            // Methods of built-in types belong to `std`.
            Entity::Primitive(ty) => self
                .primitive_owner(ty)
                .and_then(|owner| self.def(owner))
                .and_then(|data| {
                    let mut members = data.methods.iter().chain(&data.assoc);
                    members.find(|(n, _)| *n == name)
                })
                .map(|&(_, item)| Ok(public(Entity::Def(item))))
                .unwrap_or(Err(PathError::Unsupported)),
            Entity::Builtin(_) | Entity::Variant(..) => Err(PathError::NoMembers),
            Entity::Unsupported | Entity::Error => Err(PathError::Silent),
        }
    }

    /// Resolves a dotted path as written in `module`; the error holds the
    /// position of the segment that names nothing. `used` sees each import
    /// the path goes through.
    pub fn resolve(
        &self,
        module: usize,
        segments: &[Symbol],
        used: &mut impl FnMut(u32),
    ) -> Result<Binding, (usize, PathError)> {
        let Some(&first) = segments.first() else {
            return Err((0, PathError::Silent));
        };
        let fixed = |def| Binding {
            entity: Entity::Module(def),
            vis: Vis::Public,
            import: None,
        };
        let root = if self.is_std(module) {
            self.std_root
        } else {
            0
        };
        let mut binding = match first.as_str() {
            "pkg" => fixed(self.modules[root].def),
            "self" => fixed(self.modules[self.written_in(module)].def),
            "super" => {
                let parent = self.modules[self.written_in(module)].parent;
                fixed(self.modules[parent.ok_or((0, PathError::NoMembers))?].def)
            }
            _ => self.lookup(module, first).ok_or((0, PathError::NotFound))?,
        };
        binding.import.into_iter().for_each(&mut *used);
        for (at, &name) in segments.iter().enumerate().skip(1) {
            binding = self
                .member(binding.entity, name, module)
                .map_err(|error| (at, error))?;
            binding.import.into_iter().for_each(&mut *used);
        }
        Ok(binding)
    }

    /// The derive that added a block of `@derivable` bodies.
    pub fn body_derive(&self, extend: DefId) -> Option<&crate::derive::Derived> {
        let mut bodies = self.derives.iter();
        bodies.find(|d| d.extend == extend)
    }

    /// The conformance blocks of the package, in module order.
    pub fn conformances(&self) -> impl Iterator<Item = &DefData> {
        self.defs.iter().filter(|d| d.kind == DefKind::Extend)
    }

    /// The traits whose methods a module can call with method syntax, each
    /// with the import that brought it.
    pub fn traits_in_scope(&self, module: usize) -> Vec<(DefId, Option<u32>)> {
        let is_trait = |def| self.def(def).is_some_and(|d| d.kind == DefKind::Trait);
        #[allow(clippy::disallowed_methods)] // Sorted below.
        let names = self
            .scopes(module)
            .flat_map(|at| self.modules[at].names.values());
        let mut found: Vec<(DefId, Option<u32>)> = names
            .filter_map(|binding| match binding.entity {
                Entity::Def(def) if is_trait(def) => Some((def, binding.import)),
                _ => None,
            })
            .collect();
        let unnamed = self
            .unnamed
            .iter()
            .filter(|(m, ..)| self.scopes(module).any(|at| at == *m));
        found.extend(unnamed.map(|&(_, def, import)| (def, Some(import))));
        // The traits of the prelude are in scope everywhere.
        #[allow(clippy::disallowed_methods)] // Sorted below.
        let prelude = self.prelude_names.values().filter(|_| self.prelude);
        found.extend(prelude.filter_map(|&entity| match entity {
            Entity::Def(def) if is_trait(def) => Some((def, None)),
            _ => None,
        }));
        found.sort_unstable();
        found.dedup_by_key(|&mut (def, _)| def);
        found
    }

    /// The names that could have been meant by `name` in a module.
    pub fn similar(&self, module: usize, name: &str) -> Option<&'static str> {
        #[allow(clippy::disallowed_methods)] // Sorted below.
        let names = self.modules[module].names.keys().map(|s| s.as_str());
        let mut names: Vec<&'static str> = names.collect();
        names.sort_unstable();
        nearest(name, names.into_iter())
    }
}

/// The candidate closest to `name`, if it is close.
pub fn nearest<'a>(name: &str, candidates: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    candidates
        .map(|c| (distance(name, c), c))
        .filter(|&(d, c)| d <= 2 && d < name.len() || c.eq_ignore_ascii_case(name))
        .min_by_key(|&(d, c)| {
            let shared = name.chars().zip(c.chars()).take_while(|(a, b)| a == b);
            (d, std::cmp::Reverse(shared.count()), c)
        })
        .map(|(_, c)| c)
}

fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.chars().enumerate() {
        let mut previous = row[0];
        row[0] = i + 1;
        for (j, &y) in b.iter().enumerate() {
            let substituted = previous + usize::from(x != y);
            previous = row[j + 1];
            row[j + 1] = substituted.min(row[j] + 1).min(row[j + 1] + 1);
        }
    }
    row[b.len()]
}

query! {
    /// Every declaration and import of the package, resolved.
    pub struct DefMapQuery as fn def_map(cx, key: ()) -> Arc<DefMap> {
        let () = key;
        Arc::new(collect(cx))
    }
}

/// The definitions of the package that have a signature, in a fixed order.
pub fn all_defs(cx: &Cx<'_>) -> Vec<DefId> {
    def_map(cx, ()).defs.iter().map(|d| d.def).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn suggests_close_names() {
        let names = ["length", "width", "Height"];
        assert_eq!(nearest("lenght", names.into_iter()), Some("length"));
        assert_eq!(nearest("height", names.into_iter()), Some("Height"));
        assert_eq!(nearest("x", names.into_iter()), None);
    }
}
