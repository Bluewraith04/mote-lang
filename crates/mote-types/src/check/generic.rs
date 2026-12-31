//! Type arguments: those written in paths and those inferred.

use mote_base::{Code, Span, Symbol};
use mote_syntax::ast::{self, AstNode};

use super::Checker;
use super::method::Member;
use crate::constexpr::fit;
use crate::defs::{Entity, PathError, nearest};
use crate::generics::{
    Generics, default_at, generics_of, headers_unify, is_specialised, outer_arguments,
};
use crate::infer::VarKind;
use crate::lower::TypeScope;
use crate::sig::FnSig;
use crate::sig::{AdtSig, VariantSig, alias_type};
use crate::ty::{DefId, DefKind, IntTy, Ty, TyList};

/// Which function of a name a type has.
pub(super) enum Choice {
    One(DefId),
    Missing,
    /// Reported: several blocks fit.
    Ambiguous,
}

/// The type arguments written in a path.
#[derive(Clone, Default)]
pub(super) struct Written {
    /// Those of the type that the last name is a member of.
    pub owner: Vec<Ty>,
    /// Those of the last name.
    pub own: Vec<Ty>,
    /// The type a member of a trait was named through.
    pub self_ty: Option<Ty>,
}

impl Checker<'_, '_> {
    /// The type a type expression in the body stands for.
    pub(super) fn lower_type(&mut self, written: &ast::Type) -> Ty {
        let ty = TypeScope {
            cx: self.cx,
            map: self.map,
            module: self.module,
            file: self.file,
            context: Some(self.def),
            owner: Some(self.def),
            self_ty: self.generics.self_ty,
            params: &self.generics.params,
            used: &mut self.used,
            diags: &mut self.diags,
            projecting: 0,
        }
        .lower(written);
        let ty = self.replaced(ty);
        let span = self.span(written.syntax());
        self.require_well_formed(ty, span);
        self.normalize(ty, span)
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
                if let Some(ty) = self.type_argument_value(&arg) {
                    return ty;
                }
                if matches!(arg.ty(), Some(ast::Type::InferType(_))) {
                    return self.table.fresh(VarKind::Any);
                }
                let ty = TypeScope {
                    cx: self.cx,
                    map: self.map,
                    module: self.module,
                    file: self.file,
                    context: Some(self.def),
                    owner: Some(self.def),
                    self_ty: self.generics.self_ty,
                    params: &self.generics.params,
                    used: &mut self.used,
                    diags: &mut self.diags,
                    projecting: 0,
                }
                .argument(&arg);
                let ty = self.replaced(ty);
                let span = self.span(arg.syntax());
                self.require_well_formed(ty, span);
                self.normalize(ty, span)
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
        let args = self.open_arguments(generics);
        if written.is_empty() {
            return args;
        }
        // A local item is named inside the items whose parameters it takes on.
        let from = from.max(generics.outer_at + generics.outer);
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
        for ((&arg, &given), param) in args[from..].iter().zip(written).zip(own) {
            match fit(param, &self.generics.params, given, span) {
                Err(diag) => self.diags.push(*diag),
                Ok(given) => {
                    self.table.unify(arg, given);
                }
            }
        }
        args
    }

    /// Arguments to infer. The parameters of the items around a local one
    /// stand for themselves.
    fn open_arguments(&mut self, generics: &Generics) -> Vec<Ty> {
        let outer = outer_arguments(generics, &self.generics.params);
        (0..generics.params.len())
            .map(|at| match at.checked_sub(generics.outer_at) {
                Some(of) if of < outer.len() => outer[of],
                _ => self.table.fresh(VarKind::Any),
            })
            .collect()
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
        let args = self.instantiate(&generics, 0, list, span, name);
        self.register(def, &args, span);
        args
    }

    /// The type a type name in an expression stands for, to look up the
    /// members it has through traits.
    fn self_type_of(&mut self, entity: Entity, written: &Written) -> Option<Ty> {
        match entity {
            Entity::Primitive(ty) => Some(ty),
            Entity::Def(def)
                if matches!(
                    self.kind_of(def),
                    Some(DefKind::Struct | DefKind::Class | DefKind::Enum)
                ) =>
            {
                let generics = generics_of(self.cx, def);
                let mut args = self.open_arguments(&generics);
                for (arg, &given) in args.iter_mut().skip(generics.outer).zip(&written.own) {
                    *arg = given;
                }
                Some(Checker::adt_type(def, &args))
            }
            _ => None,
        }
    }

    /// The member `name` that a type has through a trait, if the type
    /// declares none of that name itself.
    fn through_trait(
        &mut self,
        entity: Entity,
        written: &mut Written,
        name: Symbol,
        span: Span,
    ) -> Option<Entity> {
        let own = self.map.member(entity, name, self.module);
        if !matches!(own, Err(PathError::NotFound | PathError::Unsupported)) {
            return None;
        }
        let self_ty = self.self_type_of(entity, written)?;
        match self.trait_item(self_ty, name, span) {
            Member::Trait(member) => {
                written.own.clear();
                written.self_ty = Some(self_ty);
                Some(Entity::Def(member))
            }
            Member::Error => Some(Entity::Error),
            Member::Missing if matches!(self_ty, Ty::Param(_)) => {
                let owner = self.name_of_ty(self_ty);
                let mut diag = crate::report::error(
                    Code::E3062,
                    span,
                    format!("no bound gives `{owner}` a member `{name}`"),
                    "A type parameter has the members its bounds promise.",
                    "add a bound that declares it",
                );
                let names = self.member_names(self_ty);
                if let Some(close) = nearest(name.as_str(), names.into_iter()) {
                    diag = diag.suggest_maybe(span, "a similar member exists", close);
                }
                self.diags.push(diag);
                Some(Entity::Error)
            }
            Member::Missing => None,
        }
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
        if let Entity::Def(owner) = entity
            && self.has_method(owner, name)
        {
            written.owner = std::mem::take(&mut written.own);
            let member = self.associated(owner, name, &written.owner, span);
            return (member, written);
        }
        if let Some(member) = self.through_trait(entity, &mut written, name, span) {
            return (member, written);
        }
        let member = self.member_of(entity, name, span);
        let of_type = matches!(entity, Entity::Def(def) if matches!(
            self.kind_of(def),
            Some(DefKind::Struct | DefKind::Class | DefKind::Enum | DefKind::Trait)
        ));
        if of_type {
            written.owner = std::mem::take(&mut written.own);
        } else if !written.own.is_empty() {
            self.wrong_arguments(span, "this name", 0, written.own.len());
            written.own.clear();
        }
        (member, written)
    }

    fn has_method(&self, owner: DefId, name: Symbol) -> bool {
        self.map
            .def(owner)
            .is_some_and(|d| d.methods.iter().any(|(n, _)| *n == name))
    }

    /// The function `Type.name`, chosen by the type arguments written.
    fn associated(&mut self, owner: DefId, name: Symbol, written: &[Ty], span: Span) -> Entity {
        let count = generics_of(self.cx, owner).params.len();
        let args: Vec<Ty> = (0..count)
            .map(|at| match written.get(at) {
                Some(&given) => given,
                None => self.table.fresh(VarKind::Any),
            })
            .collect();
        let ty = Checker::adt_type(owner, &args);
        let method = match self.choose_method(owner, name, ty, span) {
            Choice::One(method) => method,
            Choice::Ambiguous => return Entity::Error,
            Choice::Missing => {
                let owner = self.name_of_ty(ty);
                self.report(
                    Code::E1001,
                    span,
                    format!("`{owner}` has no function `{name}`"),
                    "A function of an `extend` block belongs to the types it extends.",
                    "check the type arguments",
                );
                return Entity::Error;
            }
        };
        self.check_method_visibility(method, name, span);
        Entity::Def(method)
    }

    pub(super) fn check_method_visibility(&mut self, method: DefId, name: Symbol, span: Span) {
        if let Some(data) = self.map.def(method)
            && !self.map.visible(data.vis, data.module, self.module)
        {
            self.report(
                Code::E1030,
                span,
                format!("the method `{name}` is private"),
                "A private name is visible in its module and the modules below it.",
                "make it `pub(pkg)` or `pub`",
            );
        }
    }

    /// The function `name` of the `extend` blocks of `owner` that extend `ty`.
    pub(super) fn choose_method(
        &mut self,
        owner: DefId,
        name: Symbol,
        ty: Ty,
        span: Span,
    ) -> Choice {
        let named: Vec<DefId> = self.map.def(owner).map_or_else(Vec::new, |d| {
            let same = d.methods.iter().filter(|(n, _)| *n == name);
            same.map(|&(_, method)| method).collect()
        });
        // One block for the type at any arguments leaves nothing to choose.
        if let [one] = named[..]
            && !is_specialised(&generics_of(self.cx, one))
        {
            return Choice::One(one);
        }
        let mut fitting = Vec::new();
        for method in named {
            let generics = generics_of(self.cx, method);
            let fits = generics.self_ty.is_none_or(|self_ty| {
                let open: Vec<Ty> = (0..generics.inherited)
                    .map(|_| self.table.fresh(VarKind::Any))
                    .collect();
                self.table.can_unify(self_ty.substitute(&open), ty)
            });
            if fits {
                fitting.push(method);
            }
        }
        let Some((&first, rest)) = fitting.split_first() else {
            return Choice::Missing;
        };
        let first_generics = generics_of(self.cx, first);
        // Blocks that overlap are reported where they are declared.
        let overlap = rest
            .iter()
            .any(|&other| headers_unify(&first_generics, &generics_of(self.cx, other)));
        if rest.is_empty() || overlap {
            return Choice::One(first);
        }
        self.report(
            Code::E3060,
            span,
            format!("cannot tell which `{name}` is called"),
            "Type arguments that are not known yet fit more than one `extend` block.",
            "write the type arguments",
        );
        Choice::Ambiguous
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
        let generics = generics_of(self.cx, def);
        let given = written.own.len();
        let own = &generics.params[generics.outer..];
        let (total, takes_up_to) = (generics.params.len(), own.len());
        let required = own.iter().filter(|p| p.default.is_none()).count();
        let mut args = std::mem::take(&mut written.own);
        if given != 0 && (given < required || given > takes_up_to) {
            let takes = if given > takes_up_to {
                takes_up_to
            } else {
                required
            };
            let name = self.name_of_def(def);
            self.wrong_arguments(span, name.as_str(), takes, given);
            args.clear();
        }
        // Arguments that are not written are inferred from the value.
        if args.is_empty() {
            args = self.open_arguments(&generics);
        } else {
            let outer = outer_arguments(&generics, &self.generics.params);
            args = outer.into_iter().chain(args).collect();
        }
        for at in args.len()..total {
            let default = default_at(self.cx, def, at).substitute(&args);
            args.push(self.normalize(default, span));
        }
        self.register(def, &args, span);
        match alias.ty.substitute(&args) {
            Ty::Adt(adt, of) => {
                let outer = generics_of(self.cx, adt).outer;
                written.own = of.as_slice()[outer..].to_vec();
                Entity::Def(adt)
            }
            Ty::Error => Entity::Error,
            ty => Entity::Primitive(ty),
        }
    }

    /// A struct or enum at the arguments of an instance.
    pub(super) fn adt_at(&mut self, def: DefId, args: &[Ty], span: Span) -> Option<AdtSig> {
        let mut adt = self.adt(def)?;
        for field in adt.variants.iter_mut().flat_map(|v| &mut v.fields) {
            field.ty = self.normalize(field.ty.substitute(args), span);
        }
        Some(adt)
    }

    pub(super) fn variant_at(
        &mut self,
        def: DefId,
        variant: u32,
        args: &[Ty],
        span: Span,
    ) -> Option<VariantSig> {
        self.adt_at(def, args, span)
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

impl Checker<'_, '_> {
    /// The length a constant expression other than a literal stands for.
    pub(super) fn constant_length(&mut self, written: &ast::Expr) -> Ty {
        let length = TypeScope {
            cx: self.cx,
            map: self.map,
            module: self.module,
            file: self.file,
            context: Some(self.def),
            owner: Some(self.def),
            self_ty: self.generics.self_ty,
            params: &self.generics.params,
            used: &mut self.used,
            diags: &mut self.diags,
            projecting: 0,
        }
        .constant_expr(written, Some(Ty::Int(IntTy::USize)))
        .0;
        self.replaced(length)
    }
}

impl Checker<'_, '_> {
    /// Reports a const parameter that the arguments of a call cannot give,
    /// because no parameter or result names it on its own.
    pub(super) fn require_constants(
        &mut self,
        generics: &Generics,
        signature: &FnSig,
        args: &[Ty],
        span: Span,
    ) {
        for (at, (param, &arg)) in generics.params.iter().zip(args).enumerate() {
            if param.constant.is_none() || !matches!(self.table.zonk(arg), Ty::Var(_)) {
                continue;
            }
            let at = at as u32;
            let named = signature.params.iter().any(|p| names(p.ty, at));
            if named || names(signature.ret, at) {
                continue;
            }
            self.report(
                Code::E3011,
                span,
                format!("the const parameter `{}` cannot be inferred", param.name),
                "A const parameter is inferred only from a length that is the parameter itself.",
                "write the argument between `<` and `>`",
            );
            self.table.unify(arg, Ty::Error);
        }
    }
}

/// Whether a type names the parameter outside a constant expression.
fn names(ty: Ty, param: u32) -> bool {
    match ty {
        Ty::Param(at) => at == param,
        Ty::Adt(_, args) | Ty::Proj(_, args) => args.as_slice().iter().any(|&t| names(t, param)),
        _ => false,
    }
}
