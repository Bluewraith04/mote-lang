//! Type arguments: those written in paths and those inferred.

use mote_base::{Code, Span, Symbol};
use mote_syntax::ast::{self, AstNode};

use super::Checker;
use crate::defs::Entity;
use crate::generics::{Generics, generics_of};
use crate::infer::VarKind;
use crate::lower::TypeScope;
use crate::sig::{AdtSig, VariantSig, alias_type};
use crate::ty::{DefId, DefKind, Ty, TyList};

/// The type arguments written in a path.
#[derive(Clone, Default)]
pub(super) struct Written {
    /// Those of the type that the last name is a member of.
    pub owner: Vec<Ty>,
    /// Those of the last name.
    pub own: Vec<Ty>,
}

impl Checker<'_, '_> {
    /// The type a type expression in the body stands for.
    pub(super) fn lower_type(&mut self, written: &ast::Type) -> Ty {
        TypeScope {
            cx: self.cx,
            map: self.map,
            module: self.module,
            file: self.file,
            self_ty: self.generics.self_ty,
            params: &self.generics.params,
            used: &mut self.used,
            diags: &mut self.diags,
        }
        .lower(written)
    }

    /// The arguments of a list in an expression, where `_` is inferred.
    pub(super) fn written(&mut self, list: Option<ast::GenericArgList>) -> Vec<Ty> {
        let Some(list) = list else {
            return Vec::new();
        };
        if let Some(binding) = list.bindings().next() {
            let span = self.span(binding.syntax());
            self.report(
                Code::E3007,
                span,
                "an associated type binding is not expected here",
                "`Name = Type` is written in a bound.",
                "write a type",
            );
        }
        list.args()
            .map(|arg| {
                if matches!(arg.ty(), Some(ast::Type::InferType(_))) {
                    return self.table.fresh(VarKind::Any);
                }
                TypeScope {
                    cx: self.cx,
                    map: self.map,
                    module: self.module,
                    file: self.file,
                    self_ty: self.generics.self_ty,
                    params: &self.generics.params,
                    used: &mut self.used,
                    diags: &mut self.diags,
                }
                .argument(&arg)
            })
            .collect()
    }

    pub(super) fn wrong_arguments(&mut self, span: Span, what: &str, takes: usize, given: usize) {
        self.report(
            Code::E3004,
            span,
            format!("`{what}` takes {takes} type arguments, {given} are given"),
            "An item is given one argument for each of its type parameters.",
            "add or remove arguments",
        );
    }

    /// One argument for each parameter: `written` from the position `from`,
    /// variables for the rest.
    pub(super) fn instantiate(
        &mut self,
        generics: &Generics,
        from: usize,
        written: &[Ty],
        span: Span,
        name: Symbol,
    ) -> Vec<Ty> {
        let args: Vec<Ty> = generics
            .params
            .iter()
            .map(|_| self.table.fresh(VarKind::Any))
            .collect();
        if written.is_empty() {
            return args;
        }
        let own = &generics.params[from..];
        let required = own.iter().filter(|p| p.default.is_none()).count();
        if written.len() > own.len() || written.len() < required {
            let takes = if written.len() > own.len() {
                own.len()
            } else {
                required
            };
            self.wrong_arguments(span, name.as_str(), takes, written.len());
            return args;
        }
        for (&arg, &given) in args[from..].iter().zip(written) {
            self.table.unify(arg, given);
        }
        args
    }

    /// The arguments of the struct or enum a path names, or a variant of.
    pub(super) fn adt_arguments(
        &mut self,
        def: DefId,
        variant: bool,
        written: &Written,
        span: Span,
    ) -> Vec<Ty> {
        let name = self.name_of_def(def);
        if variant && !written.own.is_empty() {
            self.wrong_arguments(span, "a variant", 0, written.own.len());
        }
        let list = if variant {
            &written.owner
        } else {
            &written.own
        };
        let generics = generics_of(self.cx, def);
        self.instantiate(&generics, 0, list, span, name)
    }

    /// The member `name` of what a path named so far.
    pub(super) fn member_written(
        &mut self,
        entity: Entity,
        mut written: Written,
        name: Symbol,
        span: Span,
    ) -> (Entity, Written) {
        let entity = self.through_alias(entity, &mut written, span);
        let member = self.member_of(entity, name, span);
        let of_type = matches!(entity, Entity::Def(def) if matches!(
            self.kind_of(def),
            Some(DefKind::Struct | DefKind::Enum)
        ));
        if of_type {
            written.owner = std::mem::take(&mut written.own);
        } else if !written.own.is_empty() {
            self.wrong_arguments(span, "this name", 0, written.own.len());
            written.own.clear();
        }
        (member, written)
    }

    /// The struct or enum an alias stands for, with the arguments it gives.
    pub(super) fn through_alias(
        &mut self,
        entity: Entity,
        written: &mut Written,
        span: Span,
    ) -> Entity {
        let Entity::Def(def) = entity else {
            return entity;
        };
        if self.kind_of(def) != Some(DefKind::Alias) {
            return entity;
        }
        let alias = alias_type(self.cx, def);
        self.used.extend(&alias.imports);
        match alias.ty {
            Ty::Adt(adt, args) => {
                if !written.own.is_empty() {
                    let name = self.name_of_def(def);
                    self.wrong_arguments(span, name.as_str(), 0, written.own.len());
                }
                written.own = args.as_slice().to_vec();
                Entity::Def(adt)
            }
            Ty::Error => Entity::Error,
            ty => Entity::Primitive(ty),
        }
    }

    /// A struct or enum at the arguments of an instance.
    pub(super) fn adt_at(&mut self, def: DefId, args: &[Ty]) -> Option<AdtSig> {
        let mut adt = self.adt(def)?;
        for field in adt.variants.iter_mut().flat_map(|v| &mut v.fields) {
            field.ty = field.ty.substitute(args);
        }
        Some(adt)
    }

    pub(super) fn variant_at(
        &mut self,
        def: DefId,
        variant: u32,
        args: &[Ty],
    ) -> Option<VariantSig> {
        self.adt_at(def, args)
            .map(|adt| adt.variants[variant as usize].clone())
    }

    /// Guides inference with the type a value is expected to have.
    pub(super) fn hint(&mut self, found: Ty, expected: Option<Ty>) {
        // A `StrSlice` is borrowed from a `String` at the value, not here.
        if let Some(expected) = expected
            && self.table.resolve(expected) != Ty::StrSlice
        {
            self.table.try_unify(expected, found);
        }
    }

    pub(super) fn adt_type(def: DefId, args: &[Ty]) -> Ty {
        Ty::Adt(def, TyList::new(args))
    }
}
