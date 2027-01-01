//! Finding the trait a method or associated item comes from.

use mote_base::{Code, Span, Symbol};

use super::{Checker, Entry};
use crate::defs::Entity;
use crate::generics::generics_of;
use crate::infer::VarKind;
use crate::lang::Lang;
use crate::traits::{assoc_info, conformance, elaborate, impls_of, trait_member};
use crate::ty::{DefId, DefKind, Ty};

/// The import that put a trait in scope.
#[derive(Clone, Copy)]
enum Import {
    None,
    Module(u32),
    Block(usize),
}

/// What looking for a member through traits finds.
pub(super) enum Member {
    /// The member as the trait declares it.
    Trait(DefId),
    /// No trait has it.
    Missing,
    /// Reported.
    Error,
}

impl Checker<'_, '_> {
    /// The member `name` that a value or type `ty` has through a trait: one of
    /// a trait in scope that `ty` conforms to, else one a bound promises.
    pub(super) fn trait_item(&mut self, ty: Ty, name: Symbol, span: Span) -> Member {
        let found = self.in_scope_with(ty, name);
        let traits: Vec<DefId> = found.iter().map(|&(t, _)| t).collect();
        match traits[..] {
            [] => {}
            [one] => {
                self.use_import(found[0].1);
                return self.member_from(one, name);
            }
            _ => return self.two_traits(&traits, name, span),
        }
        let traits = self.bounds_with(ty, name);
        match traits[..] {
            [] => {}
            [one] => {
                let found = self.member_from(one, name);
                return self.through_dyn(ty, one, found, name, span);
            }
            _ => return self.two_traits(&traits, name, span),
        }
        match self.out_of_scope(ty, name) {
            Some(trait_) => {
                self.not_imported(trait_, name, span);
                Member::Error
            }
            None => Member::Missing,
        }
    }

    /// The names of the members `ty` has: those of its own blocks, of the
    /// traits it conforms to and of the bounds on it.
    pub(super) fn member_names(&mut self, ty: Ty) -> Vec<&'static str> {
        let own = match ty {
            Ty::Adt(owner, _) => Some(owner),
            _ => self.map.primitive_owner(ty),
        };
        let traits: Vec<DefId> = self
            .map
            .defs
            .iter()
            .filter(|d| d.kind == DefKind::Trait)
            .map(|d| d.def)
            .collect();
        let mut owners: Vec<DefId> = own.into_iter().collect();
        owners.extend(traits.into_iter().filter(|&t| self.conforms(ty, t)));
        for bound in &self.env {
            if self.table.resolve(bound.self_ty()) == ty {
                owners.push(bound.trait_);
            }
        }
        owners
            .into_iter()
            .filter_map(|owner| self.map.def(owner))
            .flat_map(|d| d.methods.iter().chain(&d.assoc))
            .map(|(name, _)| name.as_str())
            .collect()
    }

    /// `found`, unless it is a method that a `dyn` value does not have.
    fn through_dyn(
        &mut self,
        ty: Ty,
        trait_: DefId,
        found: Member,
        name: Symbol,
        span: Span,
    ) -> Member {
        if let (Ty::Dyn(..), Member::Trait(def)) = (ty, &found)
            && crate::dyns::safety_of(self.cx, trait_)
                .excluded
                .contains(def)
        {
            self.report(
                Code::E3095,
                span,
                format!(
                    "`{name}` cannot be called on a `dyn` value",
                    name = name.as_str()
                ),
                "A method marked `@no_dyn` is called where the type is known.",
                "call it on the concrete value",
            );
            return Member::Error;
        }
        found
    }

    fn member_from(&self, trait_: DefId, name: Symbol) -> Member {
        trait_member(self.map, trait_, name).map_or(Member::Missing, |d| Member::Trait(d.def))
    }

    fn two_traits(&mut self, traits: &[DefId], name: Symbol, span: Span) -> Member {
        let first = self.name_of_def(traits[0]);
        let second = self.name_of_def(traits[1]);
        self.report(
            Code::E3060,
            span,
            format!("`{name}` is declared by both `{first}` and `{second}`"),
            "A name stands for one thing.",
            format!("write `{first}.{name}(..)` or `{second}.{name}(..)`"),
        );
        Member::Error
    }

    /// Whether an `extend` block gives `trait_` to a type that `ty` can be.
    fn conforms(&mut self, ty: Ty, trait_: DefId) -> bool {
        let lang = self.map.lang_of(trait_);
        let of = self.table.resolve(ty);
        if lang.is_some_and(|l| l.built_in(of, None)) {
            return true;
        }
        // Whether the call fits is the solver's to say.
        if matches!(lang, Some(Lang::Call | Lang::CallMut | Lang::CallOnce))
            && matches!(of, Ty::Fn(..) | Ty::Closure(..))
        {
            return true;
        }
        impls_of(self.cx, trait_).0.iter().any(|&extend| {
            let Some(header) = conformance(self.cx, extend) else {
                return false;
            };
            let count = generics_of(self.cx, extend).params.len();
            let snapshot = self.table.snapshot();
            let open: Vec<Ty> = (0..count).map(|_| self.table.fresh(VarKind::Any)).collect();
            let fits = self.table.unify(header.self_ty().substitute(&open), ty);
            self.table.rollback(snapshot);
            fits
        })
    }

    /// Whether a bound or a conformance gives `ty` the trait that declares
    /// `method`.
    pub(super) fn implements(&mut self, ty: Ty, trait_: DefId, method: Symbol) -> bool {
        self.bounds_with(ty, method).contains(&trait_) || self.conforms(ty, trait_)
    }

    fn in_scope_with(&mut self, ty: Ty, name: Symbol) -> Vec<(DefId, Import)> {
        let module = self.map.traits_in_scope(self.module);
        let mut traits: Vec<(DefId, Import)> = module
            .into_iter()
            .map(|(def, import)| (def, import.map_or(Import::None, Import::Module)))
            .collect();
        for &(_, entry) in &self.scope {
            if let Entry::Entity(Entity::Def(def), Some(at)) = entry {
                traits.push((def, Import::Block(at)));
            }
        }
        let mut found: Vec<(DefId, Import)> = Vec::new();
        for (def, import) in traits {
            if self.kind_of(def) == Some(DefKind::Trait)
                && found.iter().all(|&(t, _)| t != def)
                && trait_member(self.map, def, name).is_some()
                && self.conforms(ty, def)
            {
                found.push((def, import));
            }
        }
        found
    }

    /// The traits a bound on `ty` names, or a supertrait of one.
    fn bounds_with(&mut self, ty: Ty, name: Symbol) -> Vec<DefId> {
        let declared = match ty {
            Ty::Proj(assoc, args) => {
                let info = assoc_info(self.cx, assoc);
                let bounds: Vec<_> = info
                    .bounds
                    .iter()
                    .map(|p| p.substitute(args.as_slice()))
                    .collect();
                elaborate(self.cx, &bounds)
            }
            Ty::Dyn(..) => crate::dyns::predicates(self.cx, ty),
            _ => Vec::new(),
        };
        let mut found = Vec::new();
        for bound in self.env.iter().chain(&declared) {
            if self.table.resolve(bound.self_ty()) == ty
                && !found.contains(&bound.trait_)
                && trait_member(self.map, bound.trait_, name).is_some()
            {
                found.push(bound.trait_);
            }
        }
        found
    }

    /// A trait that would give `ty` the member if it were imported.
    fn out_of_scope(&mut self, ty: Ty, name: Symbol) -> Option<DefId> {
        let traits: Vec<DefId> = self
            .map
            .defs
            .iter()
            .filter(|d| d.kind == DefKind::Trait)
            .map(|d| d.def)
            .collect();
        traits
            .into_iter()
            .find(|&def| trait_member(self.map, def, name).is_some() && self.conforms(ty, def))
    }

    fn not_imported(&mut self, trait_: DefId, name: Symbol, span: Span) {
        let Some(data) = self.map.def(trait_) else {
            return;
        };
        let path = format!("{}.{}", self.map.module_path(data.module), data.name);
        self.report(
            Code::E3044,
            span,
            format!(
                "`{name}` comes from the trait `{}`, which is not imported",
                data.name
            ),
            "A trait method is called with `.` only where the trait is declared or imported.",
            format!("add `import {path}`"),
        );
    }

    fn use_import(&mut self, import: Import) {
        match import {
            Import::None => {}
            Import::Module(at) => self.used.push(at),
            Import::Block(at) => self.block_imports[at].used = true,
        }
    }
}
