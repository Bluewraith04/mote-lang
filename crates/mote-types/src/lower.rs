//! Type expressions to types.

use mote_base::{Code, Diag, FileId, Symbol};
use mote_db::Cx;
use mote_syntax::ast::*;

use crate::collect::name_ref;
use crate::defs::{DefMap, Entity, PathError};
use crate::report::{error, node_span, unsupported};
use crate::sig::alias_type;
use crate::ty::{DefKind, Ty};

/// Where a type is written.
pub struct TypeScope<'a, 'db> {
    pub cx: &'a Cx<'db>,
    pub map: &'a DefMap,
    pub module: usize,
    pub file: FileId,
    /// The type of `Self`, inside an `extend` block.
    pub self_ty: Option<Ty>,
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

    fn path(&mut self, path: &PathType) -> Ty {
        let span = node_span(self.file, path.syntax());
        let mut segments: Vec<Symbol> = Vec::new();
        for segment in path.segments() {
            if let Some(args) = segment.generic_args() {
                let span = node_span(self.file, args.syntax());
                self.diags.push(unsupported(span, "generics"));
                return Ty::Error;
            }
            let Some((name, _)) = segment.name().and_then(|n| name_ref(self.file, &n)) else {
                return Ty::Error;
            };
            segments.push(name);
        }
        let Some(&first) = segments.first() else {
            return Ty::Error;
        };
        if segments.len() == 1
            && first.as_str() == "Self"
            && let Some(ty) = self.self_ty
        {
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
            Entity::Primitive(ty) => return ty,
            Entity::Def(def) => match self.map.def(def).map(|d| d.kind) {
                Some(DefKind::Struct | DefKind::Enum) => return Ty::Adt(def),
                Some(DefKind::Alias) => {
                    let alias = alias_type(self.cx, def);
                    self.used.extend(&alias.imports);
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
