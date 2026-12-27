//! Closures, functions used as values and calls of them.

use mote_base::{Code, Span, Symbol, intern};
use mote_syntax::ast::{self, AstNode};

use super::call::{Argument, Param, params_of};
use super::obligations::Goal;
use super::ops::Place;
use super::{Checker, Site};
use crate::body::{Callee, ClosureBody, ExprId, ExprKind, LocalId, PatKind, Stmt};
use crate::callable;
use crate::infer::VarKind;
use crate::lang::Lang;
use crate::sig::{Convention, item_signature};
use crate::traits::Predicate;
use crate::ty::{DefId, Ty, TyList};

/// The function type `ty` with the `unsafe` bit that `wanted` has.
fn as_unsafe(ty: Ty, wanted: u64) -> Ty {
    match ty {
        Ty::Fn(shape, list) => Ty::Fn(shape | (wanted & callable::UNSAFE), list),
        other => other,
    }
}

/// What a value that is called takes and gives.
pub(super) struct CalledAs {
    pub params: Vec<(Convention, Ty)>,
    pub ret: Ty,
    /// A call may change what the value captured.
    pub changes: bool,
}

impl Checker<'_, '_> {
    /// Takes the place of the next closure of the body and names it.
    fn reserve_closure(&mut self) -> u32 {
        let index = self.body.closures.len() as u32;
        self.body.closures.push(ClosureBody {
            def: callable::closure_def(self.cx, self.def, index),
            params: Vec::new(),
            captures: Vec::new(),
            root: 0,
        });
        index
    }

    /// The type of a closure of this body.
    fn closure_ty(&self, index: u32, signature: Ty, mutates: bool, captures: &[Ty]) -> Ty {
        let args: Vec<Ty> = (0..self.generics.params.len())
            .map(|at| Ty::Param(at as u32))
            .collect();
        callable::closure_type((self.def, index), signature, mutates, captures, &args)
    }

    /// The function type the closure is expected to have: the one asked for, or
    /// the one a bound on the expected variable names.
    fn expected_signature(&mut self, expected: Option<Ty>) -> (Vec<Option<Ty>>, Option<Ty>) {
        let Some(expected) = expected.map(|ty| self.table.resolve(ty)) else {
            return (Vec::new(), None);
        };
        if let Some(found) = callable::callable(expected) {
            let params = found.parameters().map(|(_, ty)| Some(ty)).collect();
            return (params, Some(found.ret));
        }
        if !matches!(expected, Ty::Var(_)) {
            return (Vec::new(), None);
        }
        self.select();
        let found = self.pending.iter().find_map(|obligation| {
            let Goal::Trait(goal) = &obligation.goal else {
                return None;
            };
            let asks = goal.shape.is_some() && self.table.resolve(goal.self_ty()) == expected;
            asks.then(|| goal.clone())
        });
        let Some(goal) = found else {
            return (Vec::new(), None);
        };
        let params = self.bound_parameters(&goal).into_iter().map(Some).collect();
        let ret = goal.bindings.first().map(|&(_, ty)| ty);
        (params, ret)
    }

    /// The parameter types of a callable bound.
    fn bound_parameters(&self, goal: &Predicate) -> Vec<Ty> {
        let taken = goal.args.as_slice().get(1);
        match taken.map(|&t| self.table.resolve(t)) {
            Some(Ty::Adt(_, args)) => args.as_slice().to_vec(),
            _ => Vec::new(),
        }
    }

    /// `|a, b| body`.
    pub(super) fn closure(
        &mut self,
        closure: &ast::Closure,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let (hints, ret_hint) = self.expected_signature(expected);
        let index = self.reserve_closure();
        let first_local = self.body.locals.len() as LocalId;
        let first_expr = self.body.exprs.len();
        let first_change = self.changed.len();

        let scope = self.scope.len();
        let loops = std::mem::take(&mut self.loops);
        let spine = std::mem::take(&mut self.spine);
        let links = std::mem::take(&mut self.links);
        let jumped = std::mem::take(&mut self.jumped);
        let outer_ret = self.ret;

        let mut params = Vec::new();
        let mut types = Vec::new();
        let mut conventions = Vec::new();
        let mut taken_apart = Vec::new();
        for (at, param) in closure.params().enumerate() {
            let at_span = self.span(param.syntax());
            let ty = match param.ty() {
                Some(written) => self.lower_type(&written),
                None => match hints.get(at).copied().flatten() {
                    Some(hint) => hint,
                    None => {
                        self.report(
                            Code::E2010,
                            at_span,
                            "the type of this closure parameter is not known",
                            "A closure parameter takes its type from the expected function.",
                            "write the type",
                        );
                        Ty::Error
                    }
                },
            };
            let convention = if param.var_token().is_some() {
                Convention::Var
            } else if param.move_token().is_some() {
                Convention::Move
            } else {
                Convention::Read
            };
            let mutable = convention != Convention::Read;
            let local = match param.pat() {
                Some(pattern) => {
                    let (pat, bindings) = self.pattern(&pattern, ty, mutable);
                    let whole = match self.body.pat(pat).kind {
                        PatKind::Binding { local, sub: None } => Some(local),
                        _ => None,
                    };
                    self.bind(bindings);
                    whole.unwrap_or_else(|| {
                        let local = self.local(intern("_"), ty, mutable, at_span);
                        taken_apart.push((pat, local, ty, at_span));
                        local
                    })
                }
                None => self.local(intern("_"), ty, mutable, at_span),
            };
            params.push(local);
            types.push(ty);
            conventions.push(convention);
        }
        if params.len() > callable::MAX_PARAMS {
            self.unsupported(span, "closures of more than 32 parameters");
        }

        let ret = match closure.ret_type().and_then(|r| r.ty()) {
            Some(written) => self.lower_type(&written),
            None => match ret_hint.map(|ty| self.table.resolve(ty)) {
                Some(hint) if !matches!(hint, Ty::Var(_) | Ty::Proj(..)) => hint,
                _ => self.table.fresh(VarKind::Any),
            },
        };
        self.ret = ret;
        let mut stmts = Vec::new();
        for (pat, local, ty, at_span) in taken_apart {
            let value = self.push(ty, at_span, ExprKind::Local(local));
            stmts.push(Stmt::Let {
                pat,
                init: Some(value),
                otherwise: None,
            });
        }
        let mut root = match closure.body() {
            Some(body) => {
                let id = self.expr(&body, Some(ret));
                if self.ty_of(id) == Ty::Never {
                    if matches!(self.table.resolve(ret), Ty::Var(_)) {
                        self.table.unify(ret, Ty::Null);
                    }
                    id
                } else {
                    self.coerce(id, ret, Site::Plain)
                }
            }
            None => self.poison(span),
        };
        if !stmts.is_empty() {
            let ty = self.ty_of(root);
            let block = ExprKind::Block {
                stmts,
                tail: Some(root),
            };
            root = self.push(ty, span, block);
        }

        self.scope.truncate(scope);
        self.loops = loops;
        self.spine = spine;
        self.links = links;
        self.jumped = jumped;
        self.ret = outer_ret;

        let captures = self.captured(first_expr, first_local);
        let mutates = self.changed[first_change..]
            .iter()
            .any(|local| captures.contains(local));
        self.check_captured_changes(first_change, &captures);
        let captured: Vec<Ty> = captures.iter().map(|&l| self.body.local(l).ty).collect();
        let signature = callable::function_type(callable::shape(conventions), &types, ret);
        let ty = self.closure_ty(index, signature, mutates, &captured);
        let entry = &mut self.body.closures[index as usize];
        entry.params = params;
        entry.captures = captures;
        entry.root = root;
        self.push(ty, span, ExprKind::Closure { index })
    }

    /// The locals from before a closure that its expressions name.
    fn captured(&self, first_expr: usize, first_local: LocalId) -> Vec<LocalId> {
        let mut captures: Vec<LocalId> = self.body.exprs[first_expr..]
            .iter()
            .filter_map(|expr| match expr.kind {
                ExprKind::Local(local) if local < first_local => Some(local),
                _ => None,
            })
            .collect();
        captures.sort_unstable();
        captures.dedup();
        captures
    }

    /// A closure may run twice or not at all, so it cannot give a `let`
    /// without a value its value.
    fn check_captured_changes(&mut self, first_change: usize, captures: &[LocalId]) {
        let mut wrong: Vec<LocalId> = self.changed[first_change..]
            .iter()
            .copied()
            .filter(|local| captures.contains(local))
            .filter(|&local| {
                let local = self.body.local(local);
                local.deferred && !local.mutable
            })
            .collect();
        wrong.sort_unstable();
        wrong.dedup();
        for local in wrong {
            let local = self.body.local(local);
            let (name, span) = (local.name, local.span);
            self.report(
                Code::E2041,
                span,
                format!("`{name}` cannot be given a value by a closure"),
                "Only a `var` binding or parameter changes.",
                "declare it with `var`",
            );
        }
    }

    /// A closure that calls `callee` with its parameters, after `bound`.
    fn forwarding(
        &mut self,
        callee: Callee,
        bound: Option<(LocalId, Ty)>,
        params: &[(Convention, Ty)],
        ret: Ty,
        unsafety: u64,
        span: Span,
    ) -> ExprId {
        let index = self.reserve_closure();
        let receiver = bound.map(|(local, ty)| self.push(ty, span, ExprKind::Local(local)));
        let mut locals = Vec::new();
        let mut args = Vec::new();
        for (at, &(convention, ty)) in params.iter().enumerate() {
            let mutable = convention != Convention::Read;
            let local = self.local(intern("_"), ty, mutable, span);
            locals.push(local);
            args.push((at as u32, self.push(ty, span, ExprKind::Local(local))));
        }
        let call = ExprKind::Call {
            callee,
            receiver,
            args,
        };
        let root = self.push(ret, span, call);
        let types: Vec<Ty> = params.iter().map(|&(_, ty)| ty).collect();
        let shape = callable::shape(params.iter().map(|&(convention, _)| convention)) | unsafety;
        let signature = callable::function_type(shape, &types, ret);
        let captured: Vec<Ty> = bound.iter().map(|&(_, ty)| ty).collect();
        let ty = self.closure_ty(index, signature, false, &captured);
        let entry = &mut self.body.closures[index as usize];
        entry.params = locals;
        entry.captures = bound.iter().map(|&(local, _)| local).collect();
        entry.root = root;
        self.push(ty, span, ExprKind::Closure { index })
    }

    /// A function or built-in named where a value is needed.
    pub(super) fn function_value(
        &mut self,
        callee: Callee,
        params: Vec<Param>,
        ret: Ty,
        span: Span,
    ) -> ExprId {
        if params.len() > callable::MAX_PARAMS {
            self.unsupported(span, "functions of more than 32 parameters as values");
            return self.poison(span);
        }
        // A function without type arguments is one value however often it is
        // named.
        let shared = matches!(callee, Callee::Function(_, args) if args.is_empty())
            || matches!(callee, Callee::Builtin(_));
        if shared && let Some(&(_, id)) = self.named.iter().find(|(c, _)| *c == callee) {
            let expr = self.body.expr(id);
            let (ty, kind) = (expr.ty, expr.kind.clone());
            return self.push(ty, span, kind);
        }
        let params: Vec<(Convention, Ty)> = params.iter().map(|p| (p.convention, p.ty)).collect();
        let is_unsafe = matches!(callee, Callee::Function(def, _)
            if item_signature(self.cx, def).as_fn().is_some_and(|s| s.is_unsafe));
        let unsafety = if is_unsafe { callable::UNSAFE } else { 0 };
        let id = self.forwarding(callee, None, &params, ret, unsafety, span);
        if shared {
            self.named.push((callee, id));
        }
        id
    }

    /// `value.name` without a call, which holds a copy of `value`.
    pub(super) fn bound_method(
        &mut self,
        base: ExprId,
        method: DefId,
        name: Symbol,
        name_span: Span,
        span: Span,
    ) -> ExprId {
        let ty = self.ty_of(base);
        let item = item_signature(self.cx, method);
        let Some(signature) = item.as_fn() else {
            return self.poison(span);
        };
        let Some((convention, _)) = signature.receiver else {
            let owner = self.name_of_ty(ty);
            self.report(
                Code::E1001,
                name_span,
                format!("`{name}` takes no receiver"),
                "Only a function with `self` is reached through a value.",
                format!("name it as `{owner}.{name}`"),
            );
            return self.poison(span);
        };
        if convention == Convention::Var {
            self.report(
                Code::E2465,
                name_span,
                format!("`{name}` changes its receiver, so it has no bound value"),
                "A bound method value holds a copy of its receiver.",
                "write a closure that calls the method",
            );
            return self.poison(span);
        }
        if crate::copy::is_move_only(self.cx, self.map, &self.generics.params, ty) {
            self.report(
                Code::E2016,
                name_span,
                format!("`{name}` cannot be bound to a value that is moved"),
                "A bound method value holds a copy of its receiver.",
                "write a closure that calls the method",
            );
            return self.poison(span);
        }
        let generics = &item.generics;
        let type_args = self.instantiate(generics, generics.inherited, &[], name_span, name);
        if let Some(self_ty) = generics.self_ty {
            self.table.unify(self_ty.substitute(&type_args), ty);
        }
        self.register(method, &type_args, name_span);
        let mut params = params_of(signature, false);
        let ret = self.at_instance(&mut params, signature.ret, &type_args, None, name_span);
        let params: Vec<(Convention, Ty)> = params.iter().map(|p| (p.convention, p.ty)).collect();
        let held = self.local(intern("_"), ty, false, span);
        let pat = self.pat_id(
            ty,
            span,
            PatKind::Binding {
                local: held,
                sub: None,
            },
        );
        let callee = Callee::Function(method, TyList::new(&type_args));
        let unsafety = if signature.is_unsafe {
            callable::UNSAFE
        } else {
            0
        };
        let value = self.forwarding(callee, Some((held, ty)), &params, ret, unsafety, span);
        let stmts = vec![Stmt::Let {
            pat,
            init: Some(base),
            otherwise: None,
        }];
        let ty = self.ty_of(value);
        let block = ExprKind::Block {
            stmts,
            tail: Some(value),
        };
        self.push(ty, span, block)
    }

    /// The closure `id` where `expected` is a function type.
    pub(super) fn closure_as_function(&mut self, id: ExprId, expected: Ty) -> Option<ExprId> {
        let found = self.ty_of(id);
        let closure = callable::closure(found)?;
        let Ty::Fn(wanted, _) = expected else {
            return None;
        };
        let span = self.body.expr(self.value_of(id)).span;
        if closure.mutates {
            self.report(
                Code::E3090,
                span,
                "a closure that changes what it captures is not a `fn` value",
                "Only a closure that changes nothing is a `fn` value.",
                "take `F: var fn(..)` as a type parameter in place of `fn(..)`",
            );
            return Some(self.poison(span));
        }
        if !closure.captures.is_empty() {
            self.report(
                Code::E8775,
                span,
                "this compiler does not support escaping closures",
                "A closure that captures is not a `fn` value.",
                "take `F: fn(..)` as a type parameter, or capture nothing",
            );
            return Some(self.poison(span));
        }
        let signature = as_unsafe(closure.signature, wanted);
        if !self.table.unify(expected, signature) {
            self.mismatch(id, expected, signature, Code::E2001, "mismatched types");
        }
        let span = self.body.expr(id).span;
        Some(self.push(expected, span, ExprKind::FnValue(id)))
    }

    /// How a value of type `ty` is called, if it is.
    pub(super) fn called_as(&mut self, ty: Ty) -> Option<CalledAs> {
        if let Some(found) = callable::callable(ty) {
            let changes = callable::closure(ty).is_some_and(|c| c.mutates);
            return Some(CalledAs {
                params: found.parameters().collect(),
                ret: found.ret,
                changes,
            });
        }
        if !matches!(ty, Ty::Param(_) | Ty::Proj(..)) {
            return None;
        }
        let bounds: Vec<(Lang, Predicate)> = self
            .env
            .iter()
            .filter(|p| self.table.resolve(p.self_ty()) == ty)
            .filter_map(|p| match self.map.lang_of(p.trait_)? {
                lang @ (Lang::Call | Lang::CallMut | Lang::CallOnce) => Some((lang, p.clone())),
                _ => None,
            })
            .collect();
        let bound = bounds.iter().map(|(_, p)| p).find(|p| p.shape.is_some())?;
        let shape = bound.shape?;
        let types = self.bound_parameters(bound);
        let params = types
            .into_iter()
            .enumerate()
            .map(|(at, ty)| (callable::convention(shape, at), ty))
            .collect();
        let ret = bounds.iter().find_map(|(_, p)| p.bindings.first())?.1;
        let has = |wanted: Lang| bounds.iter().any(|&(lang, _)| lang == wanted);
        Some(CalledAs {
            params,
            ret,
            changes: has(Lang::CallMut) && !has(Lang::Call),
        })
    }

    /// A call of a value that changes its captures needs one that can change.
    fn require_callable_place(&mut self, callee: ExprId) {
        if let Place::Immutable(local) = self.place(callee) {
            let at = self.body.expr(callee).span;
            let name = self.body.local(local).name;
            self.report(
                Code::E2033,
                at,
                format!("calling this changes `{name}`, which cannot change"),
                "A closure that changes what it captures is called on a value that can change.",
                "declare it with `var`",
            );
        }
    }

    /// Whether `found` is a safe function type where `expected` is the `unsafe`
    /// one of the same signature. Both have one representation.
    pub(super) fn safe_as_unsafe(&mut self, found: Ty, expected: Ty) -> bool {
        let found = self.table.resolve(found);
        let (Ty::Fn(given, _), Ty::Fn(wanted, _)) = (found, expected) else {
            return false;
        };
        given & callable::UNSAFE == 0
            && wanted & callable::UNSAFE != 0
            && self.table.unify(expected, as_unsafe(found, wanted))
    }

    /// `f(a, b)` where `f` is a value.
    pub(super) fn value_call(
        &mut self,
        callee: ExprId,
        args: Vec<Argument>,
        span: Span,
        expected: Option<Ty>,
    ) -> Result<ExprId, Vec<Argument>> {
        self.select();
        let ty = self.ty_of(callee);
        let Some(called) = self.called_as(ty) else {
            return Err(args);
        };
        if matches!(self.table.resolve(ty), Ty::Fn(shape, _) if shape & callable::UNSAFE != 0) {
            let at = self.body.expr(callee).span;
            self.unsafe_operation(Code::E4201, at, "calling a value of an `unsafe fn` type");
        }
        if called.changes {
            self.require_callable_place(callee);
        }
        let params: Vec<Param> = called
            .params
            .iter()
            .map(|&(convention, ty)| Param {
                name: intern("_"),
                convention,
                ty,
                has_default: false,
            })
            .collect();
        let ret = self.normalize(called.ret, span);
        self.hint(ret, expected);
        let at = self.body.expr(callee).span;
        let mut args = self.arguments(&params, args, at, intern("this function"));
        args.sort_unstable_by_key(|&(param, _)| param);
        let kind = ExprKind::CallValue {
            callee,
            args: args.into_iter().map(|(_, id)| id).collect(),
            spread: false,
        };
        Ok(self.push(ret, span, kind))
    }
}
