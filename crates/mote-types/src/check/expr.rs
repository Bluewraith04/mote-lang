//! Expressions: literals, names, fields and struct literals.

use std::sync::Arc;

use mote_base::{Code, Span, Symbol, intern};
use mote_syntax::ast::{self, AstNode};
use mote_syntax::{SyntaxKind, literals};

use super::call::Target;
use super::generic::Written;
use super::method::Member;
use super::{Checker, Entry, Site};
use crate::body::{Callee, ExprId, ExprKind, Literal};
use crate::collect::name_ref;
use crate::comptime::ConstValue;
use crate::defs::{Entity, PathError, nearest};
use crate::infer::VarKind;
use crate::report::first_token;
use crate::sig::{AdtSig, Shape, alias_type, item_signature};
use crate::ty::{DefId, DefKind, FloatTy, IntTy, Ty, TyList};

/// What the head of a path or call turns out to be.
pub(super) enum Resolved {
    Entity(Entity, Span, Symbol, Written),
    /// `.Name`, a variant of the expected enum.
    Inferred(Symbol, Span),
    /// Anything that is a value.
    Value,
}

fn suffix_type(suffix: &str) -> Option<Ty> {
    Some(match suffix {
        "i8" => Ty::Int(IntTy::I8),
        "i16" => Ty::Int(IntTy::I16),
        "i32" => Ty::Int(IntTy::I32),
        "i64" => Ty::Int(IntTy::I64),
        "i128" => Ty::Int(IntTy::I128),
        "isize" => Ty::Int(IntTy::ISize),
        "u8" => Ty::Int(IntTy::U8),
        "u16" => Ty::Int(IntTy::U16),
        "u32" => Ty::Int(IntTy::U32),
        "u64" => Ty::Int(IntTy::U64),
        "u128" => Ty::Int(IntTy::U128),
        "usize" => Ty::Int(IntTy::USize),
        "f32" => Ty::Float(FloatTy::F32),
        "f64" => Ty::Float(FloatTy::F64),
        _ => return None,
    })
}

impl Checker<'_, '_> {
    /// Checks an expression; `expected` guides it and is enforced by the
    /// caller, except inside blocks and branches.
    pub(super) fn expr(&mut self, expr: &ast::Expr, expected: Option<Ty>) -> ExprId {
        self.cx.check_cancelled();
        let span = self.span(expr.syntax());
        let limit = self.cx.limits().expr_nesting;
        if self.depth >= limit {
            if !std::mem::replace(&mut self.too_deep, true) {
                self.report(
                    Code::E2551,
                    span,
                    "this expression is nested too deeply",
                    "Expressions nest to a limit.",
                    "bind parts of it to variables",
                );
            }
            return self.poison(span);
        }
        self.depth += 1;
        let raw = std::mem::take(&mut self.raw);
        // Parentheses name what is inside them.
        if let ast::Expr::ParenExpr(_) = expr {
            self.raw = raw;
        }
        let expected = expected.map(|ty| self.table.resolve(ty));
        let id = mote_base::stack_guard(|| self.expr_inner(expr, span, expected));
        self.depth -= 1;
        if raw {
            return id;
        }
        self.weak_read(id, expected)
    }

    /// Checks an expression that names a place: a weak reference there is not
    /// read.
    pub(super) fn place_expr(&mut self, expr: &ast::Expr) -> ExprId {
        self.raw = true;
        self.expr(expr, None)
    }

    fn expr_inner(&mut self, expr: &ast::Expr, span: Span, expected: Option<Ty>) -> ExprId {
        use ast::Expr as E;
        if !self.spine.contains(expr.syntax()) {
            let spine = super::optional::spine(expr);
            if super::optional::has_opt_chain(&spine) {
                return self.chain(expr, spine, span, expected);
            }
        }
        let what = match expr {
            E::Literal(literal) => return self.literal(literal, span, expected),
            E::PathExpr(_) | E::FieldExpr(_) => return self.path_or_field(expr, expected),
            E::ParenExpr(paren) => {
                return match paren.inner() {
                    Some(inner) => self.expr(&inner, expected),
                    None => self.poison(span),
                };
            }
            E::Block(block) => return self.block(block, expected),
            E::StructLit(literal) => return self.struct_literal(literal, span, expected),
            E::CallExpr(call) => return self.call(call, span, expected),
            E::MethodCall(call) => return self.method_call(call, span, expected),
            E::MarkedExpr(marked) => return self.marked(marked, span, expected),
            E::PrefixExpr(prefix) => return self.prefix(prefix, span, expected),
            E::BinaryExpr(binary) => return self.binary(binary, span, expected),
            E::AssignExpr(assign) => return self.assign(assign, span),
            E::CastExpr(cast) => return self.cast(cast, span),
            E::IfExpr(e) => return self.branching(|c| c.if_expr(e, span, expected)),
            E::MatchExpr(e) => return self.branching(|c| c.match_expr(e, span, expected)),
            E::LoopExpr(e) => return self.loop_expr(e, span, expected),
            E::WhileExpr(e) => return self.while_expr(e, span),
            E::ForExpr(e) => return self.for_expr(e, span),
            E::BreakExpr(e) => return self.break_expr(e, span),
            E::ContinueExpr(e) => return self.continue_expr(e, span),
            E::ReturnExpr(e) => return self.return_expr(e, span),
            E::TupleExpr(tuple) => return self.tuple(tuple, span, expected),
            E::ArrayExpr(e) => return self.array_literal(e, span, expected),
            E::RepeatExpr(e) => return self.repeat(e, span, expected),
            E::MapExpr(_) => "map literals",
            E::Closure(e) => return self.closure(e, span, expected),
            E::FstringExpr(_) => "f-strings",
            E::WithExpr(e) => return self.with_expr(e, span, expected),
            E::ScopeExpr(_) | E::SpawnExpr(_) => "tasks",
            E::ComptimeExpr(e) => return self.comptime_expr(e, span, expected),
            E::UnsafeExpr(e) => return self.unsafe_expr(e, span, expected),
            E::BuiltinCall(e) => return self.builtin_call(e, span, expected),
            E::TryExpr(e) => return self.try_expr(e, span),
            E::UnwrapExpr(e) => return self.unwrap(e, span, expected),
            E::OptChainExpr(e) => return self.opt_field(e, span),
            E::IndexExpr(e) => return self.index(e, span),
            E::RangeExpr(e) => return self.range_value(e, span, expected),
            // The parser reports a `let` outside a condition.
            E::LetCond(_) => return self.poison(span),
        };
        self.unsupported(span, what);
        self.poison(span)
    }

    fn literal(&mut self, literal: &ast::Literal, span: Span, expected: Option<Ty>) -> ExprId {
        let Some(token) = first_token(literal.syntax()) else {
            return self.poison(span);
        };
        let text = token.text();
        let (ty, value) = match token.kind() {
            SyntaxKind::INT | SyntaxKind::FLOAT => {
                let float = token.kind() == SyntaxKind::FLOAT;
                let suffix = literals::split_suffix(token.kind(), text).1;
                let ty = if suffix.is_empty() {
                    let kind = if float { VarKind::Float } else { VarKind::Int };
                    self.table.fresh(kind)
                } else if let Some(ty) = suffix_type(suffix) {
                    ty
                } else {
                    self.report(
                        Code::E2410,
                        span,
                        format!("unknown literal suffix `{suffix}`"),
                        "A suffix names a built-in number type.",
                        "remove the suffix",
                    );
                    return self.poison(span);
                };
                // A suffix fixes the class of the number.
                if float || matches!(ty, Ty::Float(_)) {
                    let digits = text[..text.len() - suffix.len()].replace('_', "");
                    let Ok(value) = digits.parse::<f64>() else {
                        self.unsupported(span, "hexadecimal floats");
                        return self.poison(span);
                    };
                    let single = ty == Ty::Float(FloatTy::F32);
                    if value.is_infinite() || single && (value as f32).is_infinite() {
                        self.report(
                            Code::E2003,
                            span,
                            "this number is too large for its type",
                            "A literal fits its type.",
                            "use a smaller number",
                        );
                    }
                    (ty, Literal::Float(value.to_bits()))
                } else {
                    let Some(value) = literals::int_value(text) else {
                        self.report(
                            Code::E2002,
                            span,
                            "this number does not fit any integer type",
                            "A literal fits its type.",
                            "use a smaller number",
                        );
                        return self.poison(span);
                    };
                    (ty, Literal::Int(value))
                }
            }
            SyntaxKind::CHAR => match literals::char_value(text) {
                Some(c) => (Ty::Char, Literal::Char(c)),
                None => return self.poison(span),
            },
            SyntaxKind::BYTE_STRING => {
                let value = literals::string_value(token.kind(), text, &mut Vec::new());
                // Each character of a byte string is one byte.
                let bytes: Vec<u8> = value.chars().map(|c| c as u8).collect();
                let ty = self.slice_of(Ty::Int(IntTy::U8));
                (ty, Literal::Bytes(bytes.into()))
            }
            SyntaxKind::STRING => {
                let value = literals::string_value(token.kind(), text, &mut Vec::new());
                (Ty::String, Literal::String(Arc::from(value)))
            }
            SyntaxKind::RAW_STRING => match literals::raw_string_value(text) {
                Some(value) => (Ty::String, Literal::String(Arc::from(value))),
                None => return self.poison(span),
            },
            SyntaxKind::KW_TRUE => (Ty::Bool, Literal::Bool(true)),
            SyntaxKind::KW_FALSE => (Ty::Bool, Literal::Bool(false)),
            SyntaxKind::KW_NULL => {
                // Where an optional is expected, `null` is its `None`.
                if let Some(ty) = expected.filter(|&ty| self.as_option(ty).is_some()) {
                    return self.none(ty, span);
                }
                (Ty::Null, Literal::Null)
            }
            _ => {
                mote_base::ice!("a literal of an unknown kind")
            }
        };
        self.push(ty, span, ExprKind::Literal(value))
    }

    fn scoped(&mut self, name: Symbol, at: Span) -> Option<Entry> {
        let found = self.scope.iter().rposition(|(n, _)| *n == name)?;
        let entry = self.scope[found].1;
        if let Entry::Local(local) = entry {
            self.used_at_compile_time(found, local, name, at);
        }
        if let Entry::Entity(_, Some(import)) = entry {
            self.block_imports[import].used = true;
        }
        if let Entry::Declared(binding) = entry {
            self.used.extend(binding.import);
            return Some(Entry::Entity(binding.entity, None));
        }
        Some(entry)
    }

    /// The local a bare name stands for.
    fn local_named(&mut self, expr: &ast::Expr) -> Option<crate::body::LocalId> {
        let ast::Expr::PathExpr(path) = expr else {
            return None;
        };
        if first_token(path.syntax()).is_some_and(|t| t.kind() == SyntaxKind::DOT) {
            return None;
        }
        let name = path.segment()?.name()?;
        let (name, at) = name_ref(self.file, &name)?;
        match self.scoped(name, at)? {
            Entry::Local(local) => Some(local),
            Entry::Entity(..) | Entry::Declared(_) | Entry::Constant(_) => None,
        }
    }

    /// Resolves what a path names, reporting a name that does not exist.
    pub(super) fn resolve_value(&mut self, expr: &ast::Expr) -> Resolved {
        match expr {
            ast::Expr::PathExpr(path) => self.resolve_head(path, expr),
            ast::Expr::FieldExpr(field) => {
                let (Some(receiver), Some(name)) = (field.receiver(), field.name()) else {
                    return Resolved::Value;
                };
                let Resolved::Entity(entity, _, _, written) = self.resolve_value(&receiver) else {
                    return Resolved::Value;
                };
                let Some((name, span)) = name_ref(self.file, &name) else {
                    return Resolved::Value;
                };
                // What follows a constant is a field of its value.
                if let Entity::Def(def) = entity
                    && self.kind_of(def) == Some(DefKind::Const)
                {
                    return Resolved::Value;
                }
                let (entity, mut written) = self.member_written(entity, written, name, span);
                let arguments = field
                    .syntax()
                    .children()
                    .find_map(ast::GenericArgList::cast);
                written.own = self.written(arguments);
                Resolved::Entity(entity, self.span(expr.syntax()), name, written)
            }
            ast::Expr::ParenExpr(paren) => match paren.inner() {
                Some(inner) => self.resolve_value(&inner),
                None => Resolved::Value,
            },
            _ => Resolved::Value,
        }
    }

    fn resolve_head(&mut self, path: &ast::PathExpr, expr: &ast::Expr) -> Resolved {
        let span = self.span(expr.syntax());
        let Some(segment) = path.segment() else {
            return Resolved::Value;
        };
        let Some((name, name_span)) = segment.name().and_then(|n| name_ref(self.file, &n)) else {
            return Resolved::Value;
        };
        let own = self.written(segment.generic_args());
        if first_token(path.syntax()).is_some_and(|t| t.kind() == SyntaxKind::DOT) {
            if !own.is_empty() {
                self.wrong_arguments(span, "a variant", 0, own.len());
            }
            return Resolved::Inferred(name, span);
        }
        match self.head_entity(name, span, name_span) {
            Some(entity) => {
                let mut written = Written {
                    own,
                    ..Written::default()
                };
                if name.as_str() == "Self"
                    && matches!(entity, Entity::Def(_))
                    && written.own.is_empty()
                    && let Some(Ty::Adt(_, args)) = self.generics.self_ty
                {
                    written.own = args.as_slice().to_vec();
                }
                Resolved::Entity(entity, span, name, written)
            }
            None => {
                if !own.is_empty() {
                    self.wrong_arguments(span, name.as_str(), 0, own.len());
                }
                Resolved::Value
            }
        }
    }

    /// What the first name of a path stands for; `None` is a local.
    pub(super) fn head_entity(
        &mut self,
        name: Symbol,
        span: Span,
        name_span: Span,
    ) -> Option<Entity> {
        if let Some(entry) = self.scoped(name, name_span) {
            return match entry {
                Entry::Local(_) | Entry::Constant(_) | Entry::Declared(_) => None,
                Entry::Entity(entity, _) => Some(entity),
            };
        }
        let param = self.generics.params.iter().position(|p| p.name == name);
        if let Some(at) = param.filter(|_| name.as_str() != "Self") {
            return Some(Entity::Primitive(Ty::Param(at as u32)));
        }
        let entity = match name.as_str() {
            "self" => {
                self.report(
                    Code::E1015,
                    span,
                    "there is no `self` here",
                    "In an expression `self` is the receiver of a method.",
                    "use `pkg` or an import to name this module",
                );
                Entity::Error
            }
            "pkg" => Entity::Module(self.map.modules[0].def),
            "super" => match self.map.modules[self.map.written_in(self.module)].parent {
                Some(parent) => Entity::Module(self.map.modules[parent].def),
                None => {
                    self.report(
                        Code::E1014,
                        span,
                        "the root module has no `super`",
                        "`super` names the parent module.",
                        "write `pkg`",
                    );
                    Entity::Error
                }
            },
            "Self" if self.generics.self_ty.is_some() => match self.generics.self_ty {
                Some(Ty::Adt(def, _)) => Entity::Def(def),
                Some(ty) => Entity::Primitive(ty),
                None => Entity::Error,
            },
            _ => match self.map.lookup(self.module, name) {
                Some(binding) => {
                    self.used.extend(binding.import);
                    // Declarations and imports were reported where written.
                    if binding.entity == Entity::Unsupported
                        && !self.map.modules[self.module].names.contains_key(&name)
                    {
                        self.unsupported(name_span, &format!("`{name}`, which is part of `std`"));
                    }
                    binding.entity
                }
                None => {
                    self.not_found(name, name_span);
                    Entity::Error
                }
            },
        };
        Some(entity)
    }

    fn not_found(&mut self, name: Symbol, span: Span) {
        let mut names: Vec<&str> = self.scope.iter().map(|(n, _)| n.as_str()).collect();
        #[allow(clippy::disallowed_methods)] // Sorted below.
        names.extend(
            self.map.modules[self.module]
                .names
                .keys()
                .map(|n| n.as_str()),
        );
        names.sort_unstable();
        let mut diag = crate::report::error(
            Code::E1001,
            span,
            format!("cannot find `{name}`"),
            "Every name is declared or imported.",
            "declare it or import it",
        );
        if let Some(close) = nearest(name.as_str(), names.into_iter()) {
            diag = diag.suggest_maybe(span, "a similar name exists", close);
        }
        self.diags.push(diag);
    }

    /// The member of a module or type named after a dot.
    pub(super) fn member_of(&mut self, entity: Entity, name: Symbol, span: Span) -> Entity {
        // An alias of a struct or enum has its members.
        let entity = match entity {
            Entity::Def(def) if self.kind_of(def) == Some(DefKind::Alias) => {
                let alias = alias_type(self.cx, def);
                self.used.extend(&alias.imports);
                match alias.ty {
                    Ty::Adt(adt, _) => Entity::Def(adt),
                    Ty::Error => Entity::Error,
                    ty => Entity::Primitive(ty),
                }
            }
            other => other,
        };
        match self.map.member(entity, name, self.module) {
            Ok(binding) => {
                self.used.extend(binding.import);
                binding.entity
            }
            Err(problem) => {
                match problem {
                    PathError::Private(owner) => {
                        let owner = self.map.module_path(owner);
                        self.diags.push(
                            crate::report::error(
                                Code::E1030,
                                span,
                                format!("`{name}` is private"),
                                "A private name is visible in its module and the modules below it.",
                                "make it `pub(pkg)` or `pub`",
                            )
                            .note(format!("it is declared in `{owner}`")),
                        );
                    }
                    PathError::Unsupported => self.unsupported(span, "this part of `std`"),
                    PathError::Ambiguous => self.report(
                        Code::E3060,
                        span,
                        format!("`{name}` is declared by more than one `extend` block"),
                        "A name stands for one thing.",
                        "name it through the type and its arguments",
                    ),
                    PathError::Silent => {}
                    PathError::NotFound | PathError::NoMembers => self.report(
                        Code::E1001,
                        span,
                        format!("cannot find `{name}`"),
                        "A path names members of modules and types.",
                        "check the spelling",
                    ),
                }
                Entity::Error
            }
        }
    }

    pub(super) fn kind_of(&self, def: DefId) -> Option<DefKind> {
        self.map.def(def).map(|d| d.kind)
    }

    /// The signature of a struct or enum.
    pub(super) fn adt(&mut self, def: DefId) -> Option<AdtSig> {
        let signature = item_signature(self.cx, def);
        signature.as_adt().cloned()
    }

    fn path_or_field(&mut self, expr: &ast::Expr, expected: Option<Ty>) -> ExprId {
        let span = self.span(expr.syntax());
        if let Some(found) = self.const_parameter(expr, span) {
            return found;
        }

        if let Some((value, ty)) = self.constant_named(expr) {
            return self.push(ty, span, ExprKind::Const(value));
        }
        if let Some(local) = self.local_named(expr) {
            let ty = self.body.local(local).ty;
            return self.push(ty, span, ExprKind::Local(local));
        }
        match self.resolve_value(expr) {
            Resolved::Entity(entity, span, name, written) => {
                self.entity_value(entity, span, name, &written, expected)
            }
            Resolved::Inferred(name, span) => self.inferred_unit(name, span, expected),
            Resolved::Value => match expr {
                ast::Expr::FieldExpr(field) => self.field(field, span),
                _ => self.poison(span),
            },
        }
    }

    /// A struct, variant or function named where a value is needed.
    fn entity_value(
        &mut self,
        entity: Entity,
        span: Span,
        name: Symbol,
        written: &Written,
        expected: Option<Ty>,
    ) -> ExprId {
        let kind = match entity {
            Entity::Def(def) => match self.kind_of(def) {
                Some(DefKind::Struct) => match self.adt(def) {
                    Some(adt) if adt.variants[0].shape == Shape::Unit => {
                        return self.construct(def, 0, written, span, expected);
                    }
                    Some(_) => "struct",
                    None => return self.poison(span),
                },
                Some(DefKind::Function) => {
                    return self.function_named(def, span, name, written, expected);
                }
                Some(DefKind::Const) => {
                    return self.constant_value(def, span, name, written, expected);
                }
                Some(kind) => kind.describe(),
                None => return self.poison(span),
            },
            Entity::Variant(def, variant) => match self.adt(def) {
                Some(adt) if adt.variants[variant as usize].shape == Shape::Unit => {
                    return self.construct(def, variant, written, span, expected);
                }
                Some(_) => "variant with fields",
                None => return self.poison(span),
            },
            Entity::Module(_) => "module",
            Entity::Primitive(Ty::Param(_)) => {
                self.report(
                    Code::E3020,
                    span,
                    format!("`{name}` is a type parameter, expected a value"),
                    "A type parameter offers only what its bounds promise.",
                    "pass the value in",
                );
                return self.poison(span);
            }
            Entity::Primitive(_) => "type",
            Entity::Builtin(builtin) => {
                let params = super::call::builtin_params(builtin);
                let callee = Callee::Builtin(builtin);
                return self.function_value(callee, params, builtin.ret(), span);
            }
            Entity::Unsupported | Entity::Error => return self.poison(span),
        };
        self.report(
            Code::E1002,
            span,
            format!("`{name}` is a {kind}, expected a value"),
            "A value is a variable, a unit struct or a unit variant.",
            "call it, construct it or name a value",
        );
        self.poison(span)
    }

    /// A function named where a value is needed.
    fn function_named(
        &mut self,
        def: DefId,
        span: Span,
        name: Symbol,
        written: &Written,
        expected: Option<Ty>,
    ) -> ExprId {
        let item = item_signature(self.cx, def);
        let Some(signature) = item.as_fn() else {
            return self.poison(span);
        };
        let target = Target {
            name,
            at: span,
            written: written.clone(),
            span,
            expected,
        };
        let type_args = self.item_arguments(def, &item.generics, &target);
        let mut params = super::call::params_of(signature, true);
        let ret = self.at_instance(&mut params, signature.ret, &type_args, None, span);
        self.require_constants(&item.generics, signature, &type_args, span);
        let callee = Callee::Function(def, TyList::new(&type_args));
        self.function_value(callee, params, ret, span)
    }

    /// An associated constant, which is a call of its body.
    fn constant_value(
        &mut self,
        def: DefId,
        span: Span,
        name: Symbol,
        written: &Written,
        expected: Option<Ty>,
    ) -> ExprId {
        let item = item_signature(self.cx, def);
        let Some(signature) = item.as_fn() else {
            return self.poison(span);
        };
        let target = Target {
            name,
            at: span,
            written: written.clone(),
            span,
            expected,
        };
        let args = self.item_arguments(def, &item.generics, &target);
        self.select();
        let ty = self.normalize(signature.ret.substitute(&args), span);
        let kind = ExprKind::Call {
            callee: Callee::Function(def, TyList::new(&args)),
            receiver: None,
            args: Vec::new(),
        };
        self.push(ty, span, kind)
    }

    /// A unit struct or unit variant.
    fn construct(
        &mut self,
        adt: DefId,
        variant: u32,
        written: &Written,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let is_variant = self.kind_of(adt) == Some(DefKind::Enum);
        let args = self.adt_arguments(adt, is_variant, written, span);
        let ty = Ty::Adt(adt, TyList::new(&args));
        self.hint(ty, expected);
        let kind = ExprKind::Construct {
            adt,
            variant,
            fields: Vec::new(),
            base: None,
        };
        self.push(ty, span, kind)
    }

    /// The variant `.name` of the expected enum.
    pub(super) fn inferred_variant(
        &mut self,
        name: Symbol,
        span: Span,
        expected: Option<Ty>,
    ) -> Option<(DefId, u32)> {
        let ty = expected.map(|t| self.table.resolve(t));
        match ty {
            Some(found @ Ty::Adt(def, _)) if self.kind_of(def) == Some(DefKind::Enum) => {
                let variants = &self.map.def(def)?.variants;
                let at = variants.iter().position(|&v| v == name);
                if at.is_none() {
                    let owner = self.name_of_ty(found);
                    self.report(
                        Code::E1001,
                        span,
                        format!("`{owner}` has no variant `{name}`"),
                        "A variant is one of those the enum declares.",
                        "check the spelling",
                    );
                }
                Some((def, at? as u32))
            }
            Some(Ty::Error) => None,
            None | Some(Ty::Var(_)) => {
                self.report(
                    Code::E2009,
                    span,
                    format!("cannot tell which enum `.{name}` belongs to"),
                    "`.Name` needs a known enum type.",
                    "write the enum name in front",
                );
                None
            }
            Some(other) => {
                let other = self.name_of_ty(other);
                self.report(
                    Code::E2001,
                    span,
                    format!("mismatched types: expected `{other}`, found a variant"),
                    "`.Name` is a variant of an enum.",
                    format!("give a `{other}` here"),
                );
                None
            }
        }
    }

    fn inferred_unit(&mut self, name: Symbol, span: Span, expected: Option<Ty>) -> ExprId {
        let Some((def, variant)) = self.inferred_variant(name, span, expected) else {
            return self.poison(span);
        };
        let written = Written::default();
        self.entity_value(
            Entity::Variant(def, variant),
            span,
            name,
            &written,
            expected,
        )
    }

    fn field(&mut self, field: &ast::FieldExpr, span: Span) -> ExprId {
        let Some(receiver) = field.receiver() else {
            return self.poison(span);
        };
        let base = self.place_expr(&receiver);
        let (name, name_span) = match (field.name(), field.index()) {
            (Some(name), _) => match name_ref(self.file, &name) {
                Some(found) => found,
                None => return self.poison(span),
            },
            (None, Some(index)) => (
                intern(index.text()),
                crate::report::token_span(self.file, &index),
            ),
            (None, None) => return self.poison(span),
        };
        self.field_of(base, name, name_span, field.index().is_some(), span)
    }

    /// `(a, b)`.
    fn tuple(&mut self, tuple: &ast::TupleExpr, span: Span, expected: Option<Ty>) -> ExprId {
        let elements: Vec<ast::Expr> = tuple.elements().collect();
        let Some(def) = self.map.tuple_def(elements.len()) else {
            self.unsupported(span, "tuples of more than 64 elements");
            return self.poison(span);
        };
        let wanted = match expected {
            Some(Ty::Adt(d, args)) if d == def => args.as_slice().to_vec(),
            _ => Vec::new(),
        };
        let mut types = Vec::new();
        let mut fields = Vec::new();
        for (at, element) in elements.iter().enumerate() {
            let hint = wanted.get(at).copied();
            let mut value = self.expr(element, hint);
            if let Some(hint) = hint {
                value = self.coerce(value, hint, Site::Plain);
            }
            types.push(hint.unwrap_or_else(|| self.ty_of(value)));
            fields.push((at as u32, value));
        }
        let ty = Self::adt_type(def, &types);
        let kind = ExprKind::Construct {
            adt: def,
            variant: 0,
            fields,
            base: None,
        };
        self.push(ty, span, kind)
    }

    /// `a?.name`.
    fn opt_field(&mut self, opt: &ast::OptChainExpr, span: Span) -> ExprId {
        let Some(base) = self.chain_receiver(opt, span) else {
            return self.poison(span);
        };
        let Some((name, name_span)) = opt.name().and_then(|n| name_ref(self.file, &n)) else {
            return self.poison(span);
        };
        self.field_of(base, name, name_span, false, span)
    }

    /// The field `name` of `base`; `indexed` when it was written as a number.
    pub(super) fn field_of(
        &mut self,
        base: ExprId,
        name: Symbol,
        name_span: Span,
        indexed: bool,
        span: Span,
    ) -> ExprId {
        self.select();
        // The field of a weak reference itself is that of `std`; every other
        // is one of its object.
        let base = if name.as_str() == "object" {
            base
        } else {
            self.weak_read(base, None)
        };
        let ty = self.ty_of(base);
        let (base, ty) = self.dereferenced(base, ty);
        let (def, args) = match ty {
            Ty::Adt(def, args) => (Some(def), args),
            Ty::Error | Ty::Never => return self.poison(span),
            Ty::Param(_) | Ty::Proj(..) => {
                if !indexed {
                    match self.method_named(ty, name, name_span) {
                        Member::Trait(method) => {
                            return self.bound_method(base, method, name, name_span, span);
                        }
                        Member::Error => return self.poison(span),
                        Member::Missing => {}
                    }
                }
                let owner = self.name_of_ty(ty);
                self.report(
                    Code::E3020,
                    name_span,
                    format!("`{owner}` has no field `{name}`"),
                    "A type parameter offers only what its bounds promise.",
                    "take the field as a parameter",
                );
                return self.poison(span);
            }
            Ty::Var(_) if self.table.kind(ty) == Some(VarKind::Any) => {
                self.report(
                    Code::E2009,
                    span,
                    "the type must be known before a field is read",
                    "Types are inferred from left to right.",
                    "write the type of the value",
                );
                return self.poison(span);
            }
            _ => (None, TyList::EMPTY),
        };
        let adt = def.and_then(|def| Some((def, self.adt_at(def, args.as_slice(), name_span)?)));
        if let Some((def, adt)) = &adt
            && !adt.is_enum
        {
            let fields = &adt.variants[0].fields;
            if let Some(at) = fields.iter().position(|f| f.name == name) {
                self.check_field_access(*def, fields[at].vis, name, name_span);
                // A field of a value known here is a value known here.
                if let ExprKind::Const(ConstValue::Struct(values)) = &self.body.expr(base).kind {
                    let value = values[at].clone();
                    return self.push(fields[at].ty, span, ExprKind::Const(value));
                }
                let kind = ExprKind::Field {
                    base,
                    field: at as u32,
                };
                return self.push(fields[at].ty, span, kind);
            }
            if adt.variants[0].shape == Shape::Tuple && indexed {
                self.report(
                    Code::E2015,
                    name_span,
                    format!("there is no element {name}"),
                    "Positions count from 0 up to the number of fields.",
                    "use a smaller index",
                );
                return self.poison(span);
            }
        }
        if !indexed && !matches!(ty, Ty::Var(_)) {
            match self.method_named(ty, name, name_span) {
                Member::Trait(method) => {
                    return self.bound_method(base, method, name, name_span, span);
                }
                Member::Error => return self.poison(span),
                Member::Missing => {}
            }
        }
        let owner = self.name_of_ty(ty);
        self.report(
            Code::E2013,
            name_span,
            format!("`{owner}` has no field `{name}`"),
            "A field is one that the struct declares.",
            "check the spelling",
        );
        self.poison(span)
    }

    /// The module whose view of the fields of `def` the body takes.
    fn viewing(&self, def: DefId) -> usize {
        let args = self.instance.as_ref().map_or(&[][..], |a| a.as_slice());
        let of = match args.first() {
            Some(&own @ Ty::Adt(found, _)) if found == def => own,
            _ => return self.module,
        };
        crate::derive::asking_module(self.cx, self.map, self.def, args, of)
    }

    /// E1032: a field is used outside the modules that see it.
    pub(super) fn check_field_access(
        &mut self,
        def: DefId,
        vis: crate::defs::Vis,
        name: Symbol,
        span: Span,
    ) {
        let Some(data) = self.map.def(def) else {
            return;
        };
        if !self.map.visible(vis, data.module, self.viewing(def)) {
            let owner = self.map.module_path(data.module);
            self.diags.push(
                crate::report::error(
                    Code::E1032,
                    span,
                    format!("the field `{name}` is private"),
                    "A field is used only where it is visible.",
                    "make it `pub(pkg)` or add a function that reads it",
                )
                .note(format!("it is declared in `{owner}`")),
            );
        }
    }

    fn struct_literal(
        &mut self,
        literal: &ast::StructLit,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let Some(head) = literal.syntax().children().find_map(ast::Expr::cast) else {
            return self.poison(span);
        };
        let head_span = self.span(head.syntax());
        let target = match self.resolve_value(&head) {
            Resolved::Entity(entity, _, _, mut written) => {
                match self.through_alias(entity, &mut written, head_span) {
                    Entity::Def(def)
                        if matches!(self.kind_of(def), Some(DefKind::Struct | DefKind::Class)) =>
                    {
                        Some((def, 0, written))
                    }
                    Entity::Variant(def, variant) => Some((def, variant, written)),
                    Entity::Error | Entity::Unsupported => None,
                    _ => {
                        self.report(
                            Code::E1002,
                            head_span,
                            "name is not a struct, expected a struct or variant",
                            "A literal with braces builds a struct or a variant.",
                            "name a struct or a variant",
                        );
                        None
                    }
                }
            }
            Resolved::Inferred(name, _) => self
                .inferred_variant(name, head_span, expected)
                .map(|(def, variant)| (def, variant, Written::default())),
            Resolved::Value => {
                self.report(
                    Code::E1002,
                    head_span,
                    "this is a value, expected a struct or variant",
                    "A literal with braces builds a struct or a variant.",
                    "name a struct or a variant",
                );
                None
            }
        };
        let sig = target.and_then(|(def, v, written)| {
            let is_variant = self.kind_of(def) == Some(DefKind::Enum);
            let args = self.adt_arguments(def, is_variant, &written, head_span);
            let ty = Self::adt_type(def, &args);
            self.hint(ty, expected);
            Some((def, v, self.variant_at(def, v, &args, head_span)?, ty))
        });

        let mut fields: Vec<(u32, ExprId)> = Vec::new();
        // Fields whose initializer `@when` removed.
        let mut stripped = Vec::new();
        for written in literal.fields() {
            let kept = self.admits(written.syntax());
            let Some((name, name_span)) = written.name().and_then(|n| name_ref(self.file, &n))
            else {
                continue;
            };
            if !kept {
                stripped.push((name, name_span));
                continue;
            }
            if let Some((_, _, v, _)) = &sig
                && v.removed.contains(&name)
            {
                self.conditions_differ(name, name_span);
                continue;
            }
            let declared = sig.as_ref().and_then(|(_, _, v, _)| {
                let at = v.fields.iter().position(|f| f.name == name)?;
                Some((at as u32, v.fields[at].ty))
            });
            let value = match written.value() {
                Some(value) => self.expr(&value, declared.map(|d| d.1)),
                // `Name { a }` is `Name { a: a }`.
                None => self.shorthand(name, name_span),
            };
            let Some((at, ty)) = declared else {
                if let Some((.., ty)) = &sig {
                    let owner = self.name_of_ty(*ty);
                    self.report(
                        Code::E2013,
                        name_span,
                        format!("`{owner}` has no field `{name}`"),
                        "A literal sets the fields that are declared.",
                        "check the spelling",
                    );
                }
                continue;
            };
            if fields.iter().any(|&(f, _)| f == at) {
                self.report(
                    Code::E2011,
                    name_span,
                    format!("the field `{name}` is set twice"),
                    "A literal sets each field once.",
                    "remove one of them",
                );
                continue;
            }
            let value = self.coerce(value, ty, Site::Plain);
            fields.push((at, value));
        }
        let base = literal.base().and_then(|b| b.expr()).map(|base| {
            let ty = sig.as_ref().map(|&(.., ty)| ty);
            let id = self.expr(&base, ty);
            match ty {
                Some(ty) => self.coerce(id, ty, Site::Plain),
                None => id,
            }
        });

        let Some((def, variant, declared, ty)) = sig else {
            return self.poison(span);
        };
        if declared.shape != Shape::Named {
            self.report(
                Code::E1002,
                head_span,
                "this has no named fields",
                "A literal with braces builds a value with named fields.",
                "use `Name(..)` or the bare name",
            );
            return self.poison(span);
        }
        self.check_literal_visibility(def, &declared, head_span);
        let missing: Vec<&str> = declared
            .fields
            .iter()
            .enumerate()
            .filter(|(at, f)| !f.has_default && !fields.iter().any(|&(g, _)| g == *at as u32))
            .map(|(_, f)| f.name.as_str())
            .collect();
        let enum_base = base.is_some() && self.kind_of(def) == Some(DefKind::Enum);
        if enum_base {
            self.report(
                Code::E2001,
                span,
                "`..` fills the fields of a struct, not of a variant",
                "Only a struct literal takes the rest from another value.",
                "set every field",
            );
        } else if let Some(&(name, at)) = stripped
            .iter()
            .find(|(name, _)| missing.contains(&name.as_str()))
        {
            self.conditions_differ(name, at);
        } else if base.is_none() && !missing.is_empty() {
            let list = missing.join("`, `");
            self.report(
                Code::E2012,
                head_span,
                format!("missing fields `{list}`"),
                "A literal sets every field.",
                "set the missing fields",
            );
        }
        let kind = ExprKind::Construct {
            adt: def,
            variant,
            fields,
            base,
        };
        self.push(ty, span, kind)
    }

    fn conditions_differ(&mut self, name: Symbol, span: Span) {
        self.report(
            Code::E6082,
            span,
            format!("the field `{name}` and its initializer have different conditions"),
            "An initializer exists in the builds where its field does.",
            "write the same `@when` on both",
        );
    }

    /// E1033: building a value needs every field to be visible.
    pub(super) fn check_literal_visibility(
        &mut self,
        def: DefId,
        variant: &crate::sig::VariantSig,
        span: Span,
    ) {
        let Some(data) = self.map.def(def) else {
            return;
        };
        let hidden = variant
            .fields
            .iter()
            .find(|f| !self.map.visible(f.vis, data.module, self.viewing(def)));
        if let Some(field) = hidden {
            let name = field.name;
            self.report(
                Code::E1033,
                span,
                format!("this value has the private field `{name}`"),
                "Building a value needs every field to be visible.",
                "call a public function that builds it",
            );
        }
    }

    fn shorthand(&mut self, name: Symbol, span: Span) -> ExprId {
        match self.scoped(name, span) {
            Some(Entry::Local(local)) => {
                let ty = self.body.local(local).ty;
                self.push(ty, span, ExprKind::Local(local))
            }
            _ => {
                self.not_found(name, span);
                self.poison(span)
            }
        }
    }
}
