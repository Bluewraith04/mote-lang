//! Type expressions to types.

use mote_base::{Code, Diag, FileId, Span, Symbol};
use mote_db::Cx;
use mote_syntax::ast::*;

use crate::collect::name_ref;
use crate::defs::{DefMap, Entity, PathError};
use crate::generics::{GenericParam, generics_of};
use crate::report::{error, node_span, unsupported};
use crate::sig::alias_type;
use crate::ty::{DefId, DefKind, Ty, TyList};

/// Where a type is written.
pub struct TypeScope<'a, 'db> {
    pub cx: &'a Cx<'db>,
    pub map: &'a DefMap,
    pub module: usize,
    pub file: FileId,
    /// The type of `Self`, inside a type or an `extend` block.
    pub self_ty: Option<Ty>,
    /// The type parameters in scope.
    pub params: &'a [GenericParam],
    /// The imports that paths went through.
    pub used: &'a mut Vec<u32>,
    pub diags: &'a mut Vec<Diag>,
}

impl TypeScope<'_, '_> {
    pub fn lower(&mut self, ty: &Type) -> Ty {
        let span = node_span(self.file, ty.syntax());
        let what = match ty {
            Type::PathType(path) => return self.path(path),
            Type::ParenType(paren) => {
                return paren.inner().map_or(Ty::Error, |t| self.lower(&t));
            }
            // `()` is reported by the parser.
            Type::TupleType(tuple) if tuple.types().next().is_none() => return Ty::Error,
            Type::TupleType(_) => "tuples",
            Type::ArrayType(_) => "arrays",
            Type::FnType(_) => "function types",
            Type::DynType(_) | Type::QualPathType(_) => "traits",
            Type::OptionType(_) => "optional types",
            Type::InferType(_) => "`_` as a type",
        };
        self.diags.push(unsupported(span, what));
        Ty::Error
    }

    fn wrong_count(&mut self, span: Span, what: &str, takes: usize, given: usize) {
        self.diags.push(error(
            Code::E3004,
            span,
            format!("`{what}` takes {takes} type arguments, {given} are given"),
            "An item is given one argument for each of its type parameters.",
            "add or remove arguments",
        ));
    }

    /// The type written as one argument of a list.
    pub fn argument(&mut self, arg: &GenericArg) -> Ty {
        let span = node_span(self.file, arg.syntax());
        match arg.ty() {
            Some(written) => {
                let ty = mote_base::stack_guard(|| self.lower(&written));
                if ty == Ty::StrSlice {
                    self.diags.push(error(
                        Code::E2018,
                        span,
                        "a type argument cannot be a `StrSlice`",
                        "A borrow type is not a type argument.",
                        "use a `String`",
                    ));
                    return Ty::Error;
                }
                ty
            }
            None => {
                self.diags.push(error(
                    Code::E3005,
                    span,
                    "a value is given for a type parameter",
                    "A type parameter takes a type.",
                    "write a type",
                ));
                Ty::Error
            }
        }
    }

    /// The type of a struct or enum written with `written` arguments, the
    /// omitted ones taking their defaults.
    fn instance(&mut self, def: DefId, written: Vec<Ty>, name: Symbol, span: Span) -> Ty {
        let generics = generics_of(self.cx, def);
        self.used.extend(&generics.imports);
        let total = generics.params.len();
        let required = generics
            .params
            .iter()
            .filter(|p| p.default.is_none())
            .count();
        if written.len() < required || written.len() > total {
            let takes = if written.len() > total {
                total
            } else {
                required
            };
            self.wrong_count(span, name.as_str(), takes, written.len());
            return Ty::Error;
        }
        let mut args = written;
        for param in &generics.params[args.len()..] {
            let default = param.default.unwrap_or(Ty::Error);
            args.push(default.substitute(&args));
        }
        Ty::Adt(def, TyList::new(&args))
    }

    fn path(&mut self, path: &PathType) -> Ty {
        let span = node_span(self.file, path.syntax());
        let mut segments: Vec<Symbol> = Vec::new();
        let mut arguments: Option<GenericArgList> = None;
        let count = path.segments().count();
        for (at, segment) in path.segments().enumerate() {
            if let Some(args) = segment.generic_args() {
                if at + 1 < count {
                    let span = node_span(self.file, args.syntax());
                    self.wrong_count(span, "this name", 0, args.args().count());
                    return Ty::Error;
                }
                arguments = Some(args);
            }
            let Some((name, _)) = segment.name().and_then(|n| name_ref(self.file, &n)) else {
                return Ty::Error;
            };
            segments.push(name);
        }
        let Some(&first) = segments.first() else {
            return Ty::Error;
        };
        let mut written = Vec::new();
        if let Some(list) = &arguments {
            if let Some(binding) = list.bindings().next() {
                self.diags.push(error(
                    Code::E3007,
                    node_span(self.file, binding.syntax()),
                    "an associated type binding is not expected here",
                    "`Name = Type` is written in a bound.",
                    "write a type",
                ));
                return Ty::Error;
            }
            written = list.args().map(|a| self.argument(&a)).collect();
        }
        if let Some(at) = self.params.iter().position(|p| p.name == first) {
            if segments.len() > 1 {
                self.diags.push(unsupported(span, "associated types"));
                return Ty::Error;
            }
            if arguments.is_some() {
                self.wrong_count(span, first.as_str(), 0, written.len());
                return Ty::Error;
            }
            return Ty::Param(at as u32);
        }
        if segments.len() == 1
            && first.as_str() == "Self"
            && let Some(ty) = self.self_ty
        {
            if arguments.is_some() {
                self.wrong_count(span, "Self", 0, written.len());
            }
            return ty;
        }
        let used = &mut *self.used;
        let binding = self
            .map
            .resolve(self.module, &segments, &mut |i| used.push(i));
        let name = segments[segments.len() - 1];
        let entity = match binding {
            Ok(binding) => binding.entity,
            Err((at, problem)) => {
                if let Some(diag) = self.path_error(&segments, at, problem, path) {
                    self.diags.push(diag);
                }
                return Ty::Error;
            }
        };
        let kind = match entity {
            Entity::Primitive(ty) => {
                if arguments.is_some() {
                    self.wrong_count(span, name.as_str(), 0, written.len());
                }
                return ty;
            }
            Entity::Def(def) => match self.map.def(def).map(|d| d.kind) {
                Some(DefKind::Struct | DefKind::Enum) => {
                    return self.instance(def, written, name, span);
                }
                Some(DefKind::Alias) => {
                    let alias = alias_type(self.cx, def);
                    self.used.extend(&alias.imports);
                    if arguments.is_some() {
                        self.wrong_count(span, name.as_str(), 0, written.len());
                    }
                    return alias.ty;
                }
                Some(kind) => kind.describe(),
                None => return Ty::Error,
            },
            Entity::Module(_) | Entity::Std(_) => "module",
            Entity::Variant(..) => "variant",
            Entity::Builtin(_) => "function",
            Entity::Unsupported => {
                // A declaration or an import was already reported.
                if !self.map.modules[self.module].names.contains_key(&first) {
                    self.diags.push(unsupported(
                        span,
                        &format!("`{name}`, which is part of `std`"),
                    ));
                }
                return Ty::Error;
            }
            Entity::Error => return Ty::Error,
        };
        self.diags.push(error(
            Code::E1002,
            span,
            format!("name is a {kind}, expected a type"),
            "A type is a primitive, a struct, an enum or an alias.",
            "name a type",
        ));
        Ty::Error
    }

    fn path_error(
        &self,
        segments: &[Symbol],
        at: usize,
        problem: PathError,
        path: &PathType,
    ) -> Option<Diag> {
        let name = segments[at];
        let span = path
            .segments()
            .nth(at)
            .and_then(|s| s.name())
            .map(|n| node_span(self.file, n.syntax()))?;
        Some(match problem {
            PathError::Silent => return None,
            PathError::Ambiguous => error(
                Code::E3060,
                span,
                format!("`{name}` is declared by more than one `extend` block"),
                "A name stands for one thing.",
                "name it through the type and its arguments",
            ),
            PathError::Unsupported => unsupported(span, "this part of `std`"),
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
            PathError::NotFound | PathError::NoMembers => {
                let diag = error(
                    Code::E1001,
                    span,
                    format!("cannot find `{name}`"),
                    "Every name is declared or imported.",
                    "declare it or import it",
                );
                match self.map.similar(self.module, name.as_str()) {
                    Some(close) if at == 0 => {
                        diag.suggest_maybe(span, "a similar name exists", close)
                    }
                    _ => diag,
                }
            }
        })
    }
}
