//! Calls, methods, arguments and the `var` and `move` markers.

use mote_base::{Code, Span, Symbol, intern};
use mote_syntax::ast::{self, AstNode};
use mote_syntax::{SyntaxKind, SyntaxNode};

use super::expr::Resolved;
use super::generic::{Choice, Written};
use super::method::Member;
use super::ops::{Operand, Place};
use super::slice::Seq;
use super::{Checker, Site};
use crate::body::{Callee, ExprId, ExprKind};
use crate::collect::name_ref;
use crate::defs::{Builtin, Entity, nearest};
use crate::generics::{Generics, generics_of};
use crate::infer::VarKind;
use crate::lang::Lang;
use crate::sig::{Convention, FnSig, Shape, item_signature};
use crate::traits::trait_member;
use crate::ty::{DefId, DefKind, Ty, TyList};

/// A `var` or `move` written before an argument.
#[derive(Clone, Copy)]
struct Marker {
    var: bool,
    span: Span,
}

pub(super) struct Param {
    pub name: Symbol,
    pub convention: Convention,
    pub ty: Ty,
    pub has_default: bool,
}

pub(super) struct Argument {
    pub name: Option<(Symbol, Span)>,
    pub value: ast::Expr,
}

/// What a call names and where it is.
pub(super) struct Target {
    pub name: Symbol,
    pub at: Span,
    pub written: Written,
    pub span: Span,
    pub expected: Option<Ty>,
}

fn arguments(file: mote_base::FileId, list: Option<ast::ArgList>) -> Vec<Argument> {
    let Some(list) = list else {
        return Vec::new();
    };
    list.syntax()
        .children()
        .filter_map(|node: SyntaxNode| {
            if let Some(named) = ast::NamedArg::cast(node.clone()) {
                let name = named.name().and_then(|n| name_ref(file, &n))?;
                Some(Argument {
                    name: Some(name),
                    value: named.value()?,
                })
            } else {
                Some(Argument {
                    name: None,
                    value: ast::Expr::cast(node)?,
                })
            }
        })
        .collect()
}

impl Checker<'_, '_> {
    pub(super) fn marked(
        &mut self,
        marked: &ast::MarkedExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let Some(inner) = marked.inner() else {
            return self.poison(span);
        };
        // Outside an argument list the parser has reported the marker.
        let listed = marked
            .syntax()
            .parent()
            .is_some_and(|p| matches!(p.kind(), SyntaxKind::ARG_LIST | SyntaxKind::NAMED_ARG));
        if listed {
            self.unexpected_marker(Marker {
                var: marked.var_token().is_some(),
                span,
            });
        }
        self.expr(&inner, expected)
    }

    fn unexpected_marker(&mut self, marker: Marker) {
        let word = if marker.var { "var" } else { "move" };
        self.report(
            Code::E2032,
            marker.span,
            format!("`{word}` is not expected here"),
            "A marker goes on an argument that the function changes or takes.",
            format!("remove `{word}`"),
        );
    }

    /// Checks arguments nobody takes, so their own errors show.
    pub(super) fn stray(&mut self, args: Vec<Argument>) {
        for arg in args {
            let value = match &arg.value {
                ast::Expr::MarkedExpr(m) => m.inner(),
                other => Some(other.clone()),
            };
            if let Some(value) = value {
                self.expr(&value, None);
            }
        }
    }

    pub(super) fn call(
        &mut self,
        call: &ast::CallExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let args = arguments(self.file, call.args());
        let Some(callee) = call.callee() else {
            self.stray(args);
            return self.poison(span);
        };
        if let ast::Expr::OptChainExpr(opt) = &callee {
            return self.opt_method(opt, args, span, expected);
        }
        // A constant is called as the value it is.
        let resolved = match self.resolve_value(&callee) {
            Resolved::Entity(Entity::Def(def), ..) if self.kind_of(def) == Some(DefKind::Const) => {
                Resolved::Value
            }
            found => found,
        };
        match resolved {
            Resolved::Entity(entity, at, name, written) => {
                let target = Target {
                    name,
                    at,
                    written,
                    span,
                    expected,
                };
                self.call_entity(entity, target, args)
            }
            Resolved::Inferred(name, at) => match self.inferred_variant(name, at, expected) {
                Some((def, variant)) => {
                    let entity = Entity::Variant(def, variant);
                    let written = Written {
                        owner: self.expected_arguments(expected),
                        ..Written::default()
                    };
                    let target = Target {
                        name,
                        at,
                        written,
                        span,
                        expected,
                    };
                    self.call_entity(entity, target, args)
                }
                None => {
                    self.stray(args);
                    self.poison(span)
                }
            },
            Resolved::Value => {
                let callee = self.expr(&callee, None);
                match self.value_call(callee, args, span, expected) {
                    Ok(id) => id,
                    Err(args) => {
                        if self.ty_of(callee) != Ty::Error {
                            self.not_a_function(self.body.expr(callee).span);
                        }
                        self.stray(args);
                        self.poison(span)
                    }
                }
            }
        }
    }

    fn not_a_function(&mut self, span: Span) {
        self.report(
            Code::E2037,
            span,
            "this is not a function",
            "Functions, tuple structs and tuple variants are called.",
            "remove the arguments",
        );
    }

    fn call_entity(&mut self, entity: Entity, target: Target, args: Vec<Argument>) -> ExprId {
        let Target { name, at, span, .. } = target;
        let written = &target.written;
        let takes_arguments = matches!(entity, Entity::Def(_) | Entity::Variant(..));
        if !takes_arguments && !written.own.is_empty() {
            self.wrong_arguments(at, name.as_str(), 0, written.own.len());
        }
        match entity {
            Entity::Def(def) => match self.kind_of(def) {
                Some(DefKind::Function) => {
                    let item = item_signature(self.cx, def);
                    let Some(signature) = item.as_fn() else {
                        self.stray(args);
                        return self.poison(span);
                    };
                    if signature.is_unsafe {
                        self.unsafe_call(def, at);
                    }
                    let type_args = self.item_arguments(def, &item.generics, &target);
                    // `Type.method(value, ..)` passes the receiver first.
                    let mut params = params_of(signature, true);
                    let expected = target.expected;
                    let ret =
                        self.at_instance(&mut params, signature.ret, &type_args, expected, at);
                    self.require_constants(&item.generics, signature, &type_args, at);
                    let args = self.arguments(&params, args, at, name);
                    let kind = ExprKind::Call {
                        callee: Callee::Function(def, TyList::new(&type_args)),
                        receiver: None,
                        args,
                    };
                    self.push(ret, span, kind)
                }
                Some(DefKind::Struct) => self.call_tuple(def, 0, false, &target, args),
                _ => {
                    self.not_a_function(at);
                    self.stray(args);
                    self.poison(span)
                }
            },
            Entity::Variant(def, variant) => self.call_tuple(def, variant, true, &target, args),
            Entity::Builtin(builtin) => {
                let params = builtin_params(builtin);
                let args = self.arguments(&params, args, at, name);
                let kind = ExprKind::Call {
                    callee: Callee::Builtin(builtin),
                    receiver: None,
                    args,
                };
                self.push(builtin.ret(), span, kind)
            }
            Entity::Unsupported | Entity::Error => {
                self.stray(args);
                self.poison(span)
            }
            _ => {
                self.not_a_function(at);
                self.stray(args);
                self.poison(span)
            }
        }
    }

    /// A tuple struct or tuple variant written as a call.
    fn call_tuple(
        &mut self,
        def: DefId,
        variant: u32,
        is_variant: bool,
        target: &Target,
        args: Vec<Argument>,
    ) -> ExprId {
        let Target { at, span, .. } = *target;
        let type_args = self.adt_arguments(def, is_variant, &target.written, at);
        let declared = self.variant_at(def, variant, &type_args, at);
        let Some(declared) = declared.filter(|v| v.shape == Shape::Tuple) else {
            self.not_a_function(at);
            self.stray(args);
            return self.poison(span);
        };
        self.check_literal_visibility(def, &declared, at);
        let params: Vec<Param> = declared
            .fields
            .iter()
            .map(|f| Param {
                name: f.name,
                convention: Convention::Read,
                ty: f.ty,
                has_default: false,
            })
            .collect();
        let ty = Checker::adt_type(def, &type_args);
        if !type_args.is_empty() {
            self.hint(ty, target.expected);
        }
        let fields = self.arguments(&params, args, at, declared.name);
        let kind = ExprKind::Construct {
            adt: def,
            variant,
            fields,
            base: None,
        };
        self.push(ty, span, kind)
    }

    pub(super) fn method_call(
        &mut self,
        call: &ast::MethodCall,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let args = arguments(self.file, call.args());
        let name = call.name().and_then(|n| name_ref(self.file, &n));
        let (Some(receiver), Some((name, name_span))) = (call.receiver(), name) else {
            self.stray(args);
            return self.poison(span);
        };
        let own = self.written(call.generic_args());
        // A method of a constant is called on its value.
        let resolved = match self.resolve_value(&receiver) {
            Resolved::Entity(Entity::Def(def), ..) if self.kind_of(def) == Some(DefKind::Const) => {
                Resolved::Value
            }
            found => found,
        };
        match resolved {
            Resolved::Entity(entity, _, _, written) => {
                let (entity, mut written) = self.member_written(entity, written, name, name_span);
                written.own = own;
                let target = Target {
                    name,
                    at: name_span,
                    written,
                    span,
                    expected,
                };
                self.call_entity(entity, target, args)
            }
            Resolved::Inferred(variant, at) => {
                self.inferred_variant(variant, at, expected);
                self.stray(args);
                self.poison(span)
            }
            Resolved::Value => {
                let mut receiver = self.place_expr(&receiver);
                // A weak reference has methods of its own; the others are
                // those of its object.
                if !super::weak::WEAK_METHODS.contains(&name.as_str()) {
                    receiver = self.weak_read(receiver, None);
                }
                let target = Target {
                    name,
                    at: name_span,
                    written: Written {
                        own,
                        ..Written::default()
                    },
                    span,
                    expected,
                };
                self.method(receiver, target, args)
            }
        }
    }

    /// `a?.name(..)`.
    fn opt_method(
        &mut self,
        opt: &ast::OptChainExpr,
        args: Vec<Argument>,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let receiver = self.chain_receiver(opt, span);
        let name = opt.name().and_then(|n| name_ref(self.file, &n));
        let (Some(receiver), Some((name, at))) = (receiver, name) else {
            self.stray(args);
            return self.poison(span);
        };
        let written = Written {
            own: self.written(opt.generic_args()),
            ..Written::default()
        };
        let target = Target {
            name,
            at,
            written,
            span,
            expected,
        };
        self.method(receiver, target, args)
    }

    fn method(&mut self, receiver: ExprId, target: Target, args: Vec<Argument>) -> ExprId {
        let Target {
            name,
            at: name_span,
            written,
            span,
            expected,
        } = target;
        self.select();
        let mut ty = self.ty_of(receiver);
        // A number whose type nothing has said takes its default to be called.
        if matches!(self.table.kind(ty), Some(VarKind::Int | VarKind::Float)) {
            let default = self.table.default_of(ty);
            self.table.unify(ty, default);
            ty = default;
        }
        if name.as_str() == "len"
            && args.is_empty()
            && let Some(len) = self.array_len(receiver, span)
        {
            return len;
        }
        let (receiver, ty) = self.arena_value(receiver, ty, Some(name));
        // The elements of an array or a list are changed through a slice of it.
        let (receiver, ty) = match self.elements_of(ty) {
            Some(Seq::Array(element, _) | Seq::List(element)) if name.as_str() == "iter_mut" => {
                self.require_mutable(receiver);
                let ty = self.mut_slice_of(element);
                (self.view(receiver, ty), ty)
            }
            _ => (receiver, ty),
        };
        // A `String` has the methods of its text that it has none of itself.
        let (receiver, ty) = if self.table.resolve(ty) == Ty::String
            && !self.member_names(Ty::String).contains(&name.as_str())
            && self.member_names(Ty::StrSlice).contains(&name.as_str())
        {
            (self.view(receiver, Ty::StrSlice), Ty::StrSlice)
        } else {
            (receiver, ty)
        };
        if self.asks_dyn(ty, name) {
            return self.dyn_query(receiver, name, &written.own, args, span, expected);
        }
        let Some(method) = self.find_method(ty, name, name_span, span) else {
            self.stray(args);
            return self.poison(span);
        };
        let item = item_signature(self.cx, method);
        let Some(signature) = item.as_fn() else {
            self.stray(args);
            return self.poison(span);
        };
        let Some((convention, _)) = signature.receiver else {
            let owner = self.name_of_ty(ty);
            self.report(
                Code::E1001,
                name_span,
                format!("`{name}` takes no receiver"),
                "Only a function with `self` is called on a value.",
                format!("call it as `{owner}.{name}(..)`"),
            );
            self.stray(args);
            return self.poison(span);
        };
        // `a[i]` of an `Index` type is a copy, so a change to it would be lost.
        if convention == Convention::Var && self.writes_through_index(receiver) {
            let at = self.body.expr(receiver).span;
            self.report(
                Code::E2033,
                at,
                format!("`{name}` would change a copy"),
                "`a[i]` gives a copy of the value.",
                "bind it with `var`, change it and assign it back",
            );
        }
        if convention == Convention::Var && self.place(receiver) == Place::ReadOnly {
            let at = self.body.expr(receiver).span;
            self.report(
                Code::E2033,
                at,
                format!("`{name}` would change an element of a `Slice`"),
                "A `Slice` is read only.",
                "take a `MutSlice`",
            );
        }
        // A class value is a reference, and what it refers to may change.
        let reference = self.is_class_ty(ty);
        if convention == Convention::Var
            && !reference
            && let Place::Fixed(field) = self.place(receiver)
        {
            let at = self.body.expr(receiver).span;
            self.report(
                Code::E2033,
                at,
                format!("`{name}` changes its receiver, the field `{field}`"),
                "A class field changes after construction only when it is `var`.",
                "declare the field with `var`",
            );
        }
        // A temporary may change: it is a place of its own.
        if convention == Convention::Var
            && !reference
            && let Place::Immutable(local) = self.place(receiver)
            && !self.bound_by_with(receiver)
        {
            let at = self.body.expr(receiver).span;
            let help = if self.links.iter().any(|link| link.local == local) {
                "take the value out with `match`"
            } else {
                "declare the variable with `var`"
            };
            self.report(
                Code::E2033,
                at,
                format!("`{name}` changes its receiver, which cannot change"),
                "A `var self` method is called on a value that can change.",
                help,
            );
        }
        if signature.is_unsafe {
            self.unsafe_call(method, name_span);
        }
        let generics = &item.generics;
        let from = generics.inherited;
        let type_args = self.instantiate(generics, from, &written.own, name_span, name);
        if let Some(self_ty) = generics.self_ty {
            self.table.unify(self_ty.substitute(&type_args), ty);
        }
        if self.drops_in_storage(method, ty) {
            self.report(
                Code::E4209,
                name_span,
                "`into_init` would leave elements that are never dropped".to_string(),
                "The elements of storage that is given back are copied values.",
                "keep the `InitBuf`, which drops them",
            );
            return self.poison(span);
        }
        self.register(method, &type_args, name_span);
        let mut params = params_of(signature, false);
        let ret = self.at_instance(&mut params, signature.ret, &type_args, expected, name_span);
        let args = self.arguments(&params, args, name_span, name);
        let kind = ExprKind::Call {
            callee: Callee::Function(method, TyList::new(&type_args)),
            receiver: Some(receiver),
            args,
        };
        self.push(ret, span, kind)
    }

    /// The call of a trait method that an operator on `left` stands for, or
    /// `None` when the type of `left` does not have the trait. `right` is left
    /// unchecked in that case.
    pub(super) fn operator_call(
        &mut self,
        lang: Lang,
        method: &str,
        left: ExprId,
        right: Option<Operand<'_>>,
        span: Span,
    ) -> Option<ExprId> {
        let ty = self.ty_of(left);
        let name = intern(method);
        let &trait_ = self.map.lang.get(&lang)?;
        let member = trait_member(self.map, trait_, name)?.def;
        if !self.implements(ty, trait_, name) {
            return None;
        }
        let item = item_signature(self.cx, member);
        let signature = item.as_fn()?;
        if signature.is_unsafe {
            self.unsafe_call(member, span);
        }
        let generics = &item.generics;
        let type_args = self.instantiate(generics, generics.inherited, &[], span, name);
        self.table.unify(*type_args.first()?, ty);
        self.register(member, &type_args, span);
        let mut params = params_of(signature, false);
        let ret = self.at_instance(&mut params, signature.ret, &type_args, None, span);
        let args = match (right, params.first()) {
            (Some(right), Some(param)) => {
                let id = self.operand(right, param.ty);
                let id = self.coerce(id, param.ty, Site::Borrow);
                self.select();
                vec![(0, id)]
            }
            _ => Vec::new(),
        };
        let kind = ExprKind::Call {
            callee: Callee::Function(member, TyList::new(&type_args)),
            receiver: Some(left),
            args,
        };
        let ret = self.normalize(ret, span);
        Some(self.push(ret, span, kind))
    }

    /// The call of `IndexMut.set`, or `None` when the type of `receiver` does
    /// not have the trait. `value` is left unchecked in that case.
    pub(super) fn set_call(
        &mut self,
        receiver: ExprId,
        at: ExprId,
        value: Operand<'_>,
        span: Span,
    ) -> Option<ExprId> {
        let ty = self.ty_of(receiver);
        let name = intern("set");
        let &trait_ = self.map.lang.get(&Lang::IndexMut)?;
        let member = trait_member(self.map, trait_, name)?.def;
        if !self.implements(ty, trait_, name) {
            return None;
        }
        let item = item_signature(self.cx, member);
        let signature = item.as_fn()?;
        if signature.is_unsafe {
            self.unsafe_call(member, span);
        }
        let generics = &item.generics;
        let type_args = self.instantiate(generics, generics.inherited, &[], span, name);
        self.table.unify(*type_args.first()?, ty);
        self.register(member, &type_args, span);
        let mut params = params_of(signature, false);
        self.at_instance(&mut params, signature.ret, &type_args, None, span);
        let mut args = Vec::new();
        for (slot, (operand, param)) in [Operand::Checked(at), value]
            .into_iter()
            .zip(&params)
            .enumerate()
        {
            let expected = self.normalize(param.ty, span);
            let id = self.operand(operand, expected);
            args.push((slot as u32, self.coerce(id, expected, Site::Borrow)));
            self.select();
        }
        let kind = ExprKind::Call {
            callee: Callee::Function(member, TyList::new(&type_args)),
            receiver: Some(receiver),
            args,
        };
        Some(self.push(Ty::Null, span, kind))
    }

    /// The function a value of type `ty` has under `name`: one of its own
    /// `extend` blocks, else one of a trait.
    fn find_method(&mut self, ty: Ty, name: Symbol, name_span: Span, span: Span) -> Option<DefId> {
        match ty {
            Ty::Error | Ty::Never => return None,
            Ty::Var(_) => {
                self.report(
                    Code::E2009,
                    span,
                    "the type must be known before a method is called",
                    "Types are inferred from left to right.",
                    "write the type of the value",
                );
                return None;
            }
            _ => {}
        }
        match self.method_named(ty, name, name_span) {
            Member::Trait(method) => return Some(method),
            Member::Error => {}
            Member::Missing => match ty {
                Ty::Adt(..) | Ty::Param(_) | Ty::Proj(..) | Ty::Fn(..) | Ty::Closure(..) => {
                    self.no_method(ty, name, name_span)
                }
                _ if self.map.primitive_owner(ty).is_some() => self.no_method(ty, name, name_span),
                _ => {
                    let names = self.member_names(ty);
                    if nearest(name.as_str(), names.into_iter()).is_some() {
                        self.no_method(ty, name, name_span);
                    } else {
                        self.unsupported(name_span, "methods of built-in types");
                    }
                }
            },
        }
        None
    }

    /// [`Self::find_method`] without a report when there is none. The member
    /// is one of an `extend` block or of a trait.
    pub(super) fn method_named(&mut self, ty: Ty, name: Symbol, name_span: Span) -> Member {
        let owner = match ty {
            Ty::Adt(def, _) => Some(def),
            _ => self.map.primitive_owner(ty),
        };
        if let Some(def) = owner {
            match self.choose_method(def, name, ty, name_span) {
                Choice::One(method) => {
                    self.check_method_visibility(method, name, name_span);
                    return Member::Trait(method);
                }
                Choice::Ambiguous => return Member::Error,
                Choice::Missing => {}
            }
        }
        self.trait_item(ty, name, name_span)
    }

    /// Puts type arguments into parameters and a result, and returns the result.
    pub(super) fn at_instance(
        &mut self,
        params: &mut [Param],
        ret: Ty,
        type_args: &[Ty],
        expected: Option<Ty>,
        span: Span,
    ) -> Ty {
        self.select();
        for param in params {
            param.ty = self.normalize(param.ty.substitute(type_args), span);
        }
        let ret = self.normalize(ret.substitute(type_args), span);
        if !type_args.is_empty() {
            self.hint(ret, expected);
            self.select();
        }
        ret
    }

    /// The type arguments of a function or constant named by a path, with its
    /// bounds required.
    pub(super) fn item_arguments(
        &mut self,
        def: DefId,
        generics: &Generics,
        target: &Target,
    ) -> Vec<Ty> {
        let owner = self.map.def(def).and_then(|d| d.owner);
        let Some(trait_) = owner.filter(|&o| self.kind_of(o) == Some(DefKind::Trait)) else {
            let args = self.function_arguments(generics, target);
            self.register(def, &args, target.at);
            return args;
        };
        let from = generics.inherited;
        let args = self.instantiate(generics, from, &target.written.own, target.at, target.name);
        if let Some(self_ty) = target.written.self_ty {
            self.table.unify(args[0], self_ty);
            self.register(def, &args, target.at);
            return args;
        }
        if !target.written.owner.is_empty() {
            let trait_generics = generics_of(self.cx, trait_);
            let written = &target.written.owner;
            let name = self.name_of_def(trait_);
            let given = self.instantiate(&trait_generics, 1, written, target.at, name);
            for (&arg, &given) in args[1..from].iter().zip(&given[1..]) {
                self.table.unify(arg, given);
            }
        }
        self.register_bare(def, &args, target.at);
        args
    }

    /// The type arguments of a function named by a path.
    fn function_arguments(&mut self, generics: &Generics, target: &Target) -> Vec<Ty> {
        let from = generics.inherited;
        let own = &target.written.own;
        let args = self.instantiate(generics, from, own, target.at, target.name);
        if let Some(Ty::Adt(owner, of)) = generics.self_ty
            && !target.written.owner.is_empty()
        {
            let written = Written {
                own: target.written.owner.clone(),
                ..Written::default()
            };
            let given = self.adt_arguments(owner, false, &written, target.at);
            let extended = Ty::Adt(owner, of).substitute(&args);
            self.table.unify(extended, Checker::adt_type(owner, &given));
        }
        args
    }

    /// The type arguments that the expected type gives `.Name`.
    fn expected_arguments(&mut self, expected: Option<Ty>) -> Vec<Ty> {
        match expected.map(|ty| self.table.resolve(ty)) {
            Some(Ty::Adt(_, args)) => args.as_slice().to_vec(),
            _ => Vec::new(),
        }
    }

    fn no_method(&mut self, ty: Ty, name: Symbol, span: Span) {
        let written = self.name_of_ty(ty);
        let methods = match ty {
            Ty::Adt(owner, _) => self.map.def(owner).map_or(&[][..], |d| &d.methods),
            _ => &[],
        };
        // A block for other type arguments has the name.
        let (code, help) = if methods.iter().any(|(n, _)| *n == name) {
            (Code::E1001, "check the type arguments".to_string())
        } else if self.has_field(ty, name) {
            let help = format!("call the field as `(value.{name})(..)`");
            (Code::E3062, help)
        } else {
            (Code::E3062, "check the spelling".to_string())
        };
        let mut diag = crate::report::error(
            code,
            span,
            format!("`{written}` has no method `{name}`"),
            "A method is a function with `self` of an `extend` block or of a trait.",
            help,
        );
        let others = self.member_names(ty);
        let others = others.into_iter().filter(|&n| n != name.as_str());
        if let Some(close) = nearest(name.as_str(), others) {
            diag = diag.suggest_maybe(span, "a similar method exists", close);
        }
        self.diags.push(diag);
    }

    fn has_field(&mut self, ty: Ty, name: Symbol) -> bool {
        let Ty::Adt(def, _) = ty else {
            return false;
        };
        self.adt(def).is_some_and(|adt| {
            !adt.is_enum && adt.variants[0].fields.iter().any(|f| f.name == name)
        })
    }

    fn missing_var(&mut self, span: Span) {
        let start = span.shrink_to_start();
        self.diags.push(
            crate::report::error(
                Code::E2031,
                span,
                "the argument is changed by the call and is not marked `var`",
                "An argument that a call changes is marked `var`.",
                "write `var` in front",
            )
            .suggest_machine(start, "add the marker", "var "),
        );
    }

    pub(super) fn require_mutable(&mut self, id: ExprId) {
        if self.place(id) == Place::Mutable {
            return;
        }
        let span = self.body.expr(id).span;
        self.report(
            Code::E2033,
            span,
            "`var` needs a value that can change",
            "`var` goes on a `var` binding, a `var` parameter or a field of one.",
            "declare the variable with `var`",
        );
    }

    /// Matches arguments to parameters and checks them, in written order.
    pub(super) fn arguments(
        &mut self,
        params: &[Param],
        args: Vec<Argument>,
        at: Span,
        function: Symbol,
    ) -> Vec<(u32, ExprId)> {
        let positional = args.iter().filter(|a| a.name.is_none()).count();
        let defaults = params.iter().any(|p| p.has_default);
        let named = positional < args.len();
        if positional > params.len() {
            self.wrong_count(at, function, params.len(), args.len());
        }
        let mut given = vec![false; params.len()];
        let mut checked = Vec::new();
        let mut next = 0;
        for arg in args {
            let target = match arg.name {
                None => {
                    next += 1;
                    (next <= params.len()).then(|| next - 1)
                }
                Some((name, span)) => {
                    let found = params.iter().position(|p| p.name == name);
                    match found {
                        None => {
                            let mut diag = crate::report::error(
                                Code::E2420,
                                span,
                                format!("`{function}` has no parameter `{name}`"),
                                "A named argument names a parameter.",
                                "check the spelling",
                            );
                            let names = params.iter().map(|p| p.name.as_str());
                            if let Some(close) = nearest(name.as_str(), names) {
                                diag = diag.suggest_maybe(span, "a similar name exists", close);
                            }
                            self.diags.push(diag);
                        }
                        Some(_) if name.as_str().starts_with('_') => self.report(
                            Code::E2424,
                            span,
                            format!("`{name}` is passed by position only"),
                            "A parameter starting with `_` has no name to callers.",
                            "remove the name",
                        ),
                        Some(found) if given[found] => self.report(
                            Code::E2421,
                            span,
                            format!("`{name}` is given twice"),
                            "A parameter is given once.",
                            "remove one of the arguments",
                        ),
                        Some(_) => {}
                    }
                    found.filter(|&f| !given[f])
                }
            };
            let Some(index) = target else {
                self.stray(vec![arg]);
                continue;
            };
            given[index] = true;
            let id = self.argument(&params[index], &arg.value);
            self.select();
            checked.push((index as u32, id));
        }
        let missing: Vec<&Param> = params
            .iter()
            .zip(&given)
            .filter(|&(p, &given)| !given && !p.has_default)
            .map(|(p, _)| p)
            .collect();
        if let Some(first) = missing.first()
            && positional <= params.len()
        {
            if named || defaults {
                let name = first.name;
                self.report(
                    Code::E2422,
                    at,
                    format!("missing the argument `{name}` of `{function}`"),
                    "A parameter without a default is given.",
                    format!("pass `{name}`"),
                );
            } else {
                let given = given.iter().filter(|g| **g).count();
                self.wrong_count(at, function, params.len(), given);
            }
        }
        checked
    }

    fn wrong_count(&mut self, at: Span, function: Symbol, expected: usize, found: usize) {
        self.report(
            Code::E2036,
            at,
            format!("`{function}` takes {expected} arguments, {found} are given"),
            "A call passes one argument for each parameter.",
            "add or remove arguments",
        );
    }

    fn argument(&mut self, param: &Param, value: &ast::Expr) -> ExprId {
        let (value, marker) = match value {
            ast::Expr::MarkedExpr(marked) => {
                let marker = Marker {
                    var: marked.var_token().is_some(),
                    span: self.span(marked.syntax()),
                };
                match marked.inner() {
                    Some(inner) => (inner, Some(marker)),
                    None => (value.clone(), None),
                }
            }
            other => (other.clone(), None),
        };
        let id = self.expr(&value, Some(param.ty));
        // A closure or a function written in the call is a temporary of its own.
        let written_here = matches!(self.body.expr(id).kind, ExprKind::Closure { .. });
        // `var array` lends the elements to a `MutSlice`.
        if marker.as_ref().is_some_and(|m| m.var)
            && let Some(slice) = self.lend_mutably(id, param.ty)
        {
            return slice;
        }
        match (param.convention, marker) {
            // A `MutRef` names a place that may change, whatever holds it.
            (Convention::Var, Some(marker))
                if marker.var
                    && self.referred(self.ty_of(id)).is_some()
                    && !self.is_read_reference(self.ty_of(id)) => {}
            (Convention::Var, Some(marker)) if marker.var => self.require_mutable(id),
            (Convention::Var, None) if written_here => {}
            (Convention::Var, _) => {
                let at = self.body.expr(id).span;
                self.missing_var(at);
            }
            (Convention::Move, Some(marker)) if !marker.var => self.body.forced.push(id),
            (_, Some(marker)) => self.unexpected_marker(marker),
            (_, None) => {}
        }
        // A `var` argument is the place itself, so nothing converts it.
        let site = match param.convention {
            Convention::Var => Site::Plain,
            _ => Site::Borrow,
        };
        self.coerce(id, param.ty, site)
    }
}

/// The parameters of a built-in.
pub(super) fn builtin_params(builtin: Builtin) -> Vec<Param> {
    builtin
        .params()
        .iter()
        .map(|&(name, ty)| Param {
            name: mote_base::intern(name),
            convention: Convention::Read,
            ty,
            has_default: false,
        })
        .collect()
}

/// The parameters a call matches; `with_receiver` puts `self` first.
pub(super) fn params_of(signature: &FnSig, with_receiver: bool) -> Vec<Param> {
    let receiver = signature
        .receiver
        .filter(|_| with_receiver)
        .map(|(convention, ty)| Param {
            name: mote_base::intern("self"),
            convention,
            ty,
            has_default: false,
        });
    receiver
        .into_iter()
        .chain(signature.params.iter().map(|p| Param {
            name: p.name,
            convention: p.convention,
            ty: p.ty,
            has_default: p.has_default,
        }))
        .collect()
}
