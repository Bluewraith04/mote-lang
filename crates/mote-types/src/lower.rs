//! Type expressions to types.

use mote_base::{Code, Diag, FileId, Span, Symbol};
use mote_db::Cx;
use mote_syntax::ast::{self, *};
use mote_syntax::{SyntaxKind, SyntaxNode};

use crate::callable;
use crate::collect::name_ref;
use crate::constexpr::fit;
use crate::defs::{DefMap, Entity, PathError};
use crate::dyns;
use crate::generics::{GenericParam, default_at, generics_of, inherent_args, outer_arguments};
use crate::lang::Lang;
use crate::report::{error, first_token, node_span, unsupported};
use crate::sig::{Convention, alias_type};
use crate::traits::{
    Predicate, Subject, assoc_info, elaborate, scopes_of, segment_name, trait_member,
    written_bounds,
};
use crate::ty::ConstType;
use crate::ty::{DefId, DefKind, IntTy, Ty, TyList};

/// What is written as the length of an array.
pub(crate) enum Length {
    Known(u64),
    /// Negative or too large.
    Invalid,
    /// A literal of another kind.
    NotInteger,
    /// Not a literal.
    Other,
}

pub(crate) fn array_length(expr: &ast::Expr) -> Length {
    match expr {
        ast::Expr::Literal(literal) => {
            let Some(token) = first_token(literal.syntax()) else {
                return Length::Other;
            };
            if token.kind() != SyntaxKind::INT {
                return Length::NotInteger;
            }
            match mote_syntax::literals::int_value(token.text()) {
                Some(value) if value <= u128::from(u32::MAX) => Length::Known(value as u64),
                _ => Length::Invalid,
            }
        }
        ast::Expr::PrefixExpr(_) => Length::Invalid,
        _ => Length::Other,
    }
}

/// Where a type is written.
pub struct TypeScope<'a, 'db> {
    pub cx: &'a Cx<'db>,
    pub map: &'a DefMap,
    pub module: usize,
    pub file: FileId,
    /// The definition whose bounds give associated types their meaning.
    pub context: Option<DefId>,
    /// The item the type is written in.
    pub owner: Option<DefId>,
    /// The type of `Self`, inside a type or an `extend` block.
    pub self_ty: Option<Ty>,
    /// The type parameters in scope.
    pub params: &'a [GenericParam],
    /// The imports that paths went through.
    pub used: &'a mut Vec<u32>,
    pub diags: &'a mut Vec<Diag>,
    /// How many associated types are being read through.
    pub projecting: u32,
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
            Type::TupleType(tuple) => return self.tuple(tuple),
            Type::ArrayType(array) => return self.array(array),
            Type::FnType(function) => return self.function_type(function),
            Type::QualPathType(path) => return self.qualified(path),
            Type::DynType(object) => return self.dyn_type(object),
            Type::OptionType(optional) => return self.optional(optional),
            Type::InferType(_) => "`_` as a type",
        };
        self.diags.push(unsupported(span, what));
        Ty::Error
    }

    /// `dyn Trait` and `dyn fn(A) -> R`, with or without `+ ?Copyable`.
    fn dyn_type(&mut self, written: &ast::DynType) -> Ty {
        let span = node_span(self.file, written.syntax());
        let mut flags = 0;
        let mut traits = Vec::new();
        let mut functions = Vec::new();
        for list in written.syntax().children().filter_map(ast::BoundList::cast) {
            functions.extend(list.callables());
            for bound in list.bounds() {
                if first_token(bound.syntax()).is_some_and(|t| t.text() == "?") {
                    // Reports any name but `Copyable`.
                    self.bound(Ty::Error, &bound, &mut Vec::new());
                    flags |= dyns::MOVABLE;
                } else {
                    traits.push(bound);
                }
            }
        }
        if traits.len() + functions.len() != 1 {
            self.diags.push(error(
                Code::E3092,
                span,
                "a `dyn` type names one trait",
                "Only one trait of a `dyn` type has methods.",
                "declare a trait with both as supertraits",
            ));
            return Ty::Error;
        }
        if let Some(function) = functions.first() {
            let lang = if function.var_token().is_some() {
                Lang::CallMut
            } else if function.move_token().is_some() {
                Lang::CallOnce
            } else {
                Lang::Call
            };
            let parts = function.ty().and_then(|ty| self.callable_parts(&ty));
            let (Some((shape, params, ret)), Some(&trait_)) = (parts, self.map.lang.get(&lang))
            else {
                return Ty::Error;
            };
            let signature = callable::function_type(shape, &params, ret);
            return dyns::dyn_type(trait_, flags | dyns::FUNCTION, &[signature]);
        }
        let Some(path) = traits.first().and_then(ast::Bound::ty) else {
            return Ty::Error;
        };
        // No argument is `Self`, which a `dyn` type does not name.
        let own = Ty::Param(u32::MAX);
        let Some(predicate) = self.trait_ref(own, &path) else {
            return Ty::Error;
        };
        self.object(flags, own, predicate, span)
    }

    /// The `dyn` type of the trait a bound names.
    fn object(&mut self, flags: u64, own: Ty, predicate: Predicate, span: Span) -> Ty {
        let trait_ = predicate.trait_;
        let object = dyns::object_of(self.cx, trait_);
        let name = self.map.def(trait_).map_or("?", |d| d.name.as_str());
        let mut problem = object
            .traits
            .iter()
            .find_map(|&t| dyns::safety_of(self.cx, t).problem.clone());
        let mut args: Vec<Ty> = predicate.args.as_slice().iter().copied().skip(1).collect();
        if args.contains(&own) {
            problem.get_or_insert("an argument left out is `Self`".into());
        }
        // A binding of a supertrait is passed up by the elaboration.
        let bound = elaborate(self.cx, std::slice::from_ref(&predicate));
        for &assoc in &object.assoc {
            let found = bound
                .iter()
                .flat_map(|p| &p.bindings)
                .find(|(a, _)| *a == assoc);
            match found {
                Some(&(_, ty)) => args.push(ty),
                None => {
                    let named = self.map.def(assoc).map_or("?", |d| d.name.as_str());
                    problem.get_or_insert(format!("the associated type `{named}` is not bound"));
                }
            }
        }
        if let Some(problem) = problem {
            self.diags.push(error(
                Code::E3093,
                span,
                format!("`{name}` cannot be a `dyn` type: {problem}"),
                "A `dyn` type calls methods without knowing the type that has them.",
                "bind the associated types, or mark the method `@no_dyn`",
            ));
            return Ty::Error;
        }
        if dyns::is_call(self.map, trait_) {
            self.diags
                .push(unsupported(span, "`dyn` of a call trait written by name"));
            return Ty::Error;
        }
        dyns::dyn_type(trait_, flags, &args)
    }

    /// `fn(A, var B) -> R`.
    fn function_type(&mut self, written: &FnType) -> Ty {
        match self.callable_parts(written) {
            Some((shape, params, ret)) => callable::function_type(shape, &params, ret),
            None => Ty::Error,
        }
    }

    /// The conventions, parameter types and result of a written function type.
    fn callable_parts(&mut self, written: &FnType) -> Option<(u64, Vec<Ty>, Ty)> {
        let span = node_span(self.file, written.syntax());
        let mut conventions = Vec::new();
        let mut params = Vec::new();
        let mut convention = Convention::Read;
        let mut unsafety = 0;
        for element in written.syntax().children_with_tokens() {
            let what = match element.kind() {
                SyntaxKind::KW_UNSAFE => {
                    unsafety = callable::UNSAFE;
                    continue;
                }
                SyntaxKind::KW_VAR => {
                    convention = Convention::Var;
                    continue;
                }
                SyntaxKind::KW_MOVE => {
                    convention = Convention::Move;
                    continue;
                }
                SyntaxKind::KW_NOSUSPEND => Some("`nosuspend` function types"),
                SyntaxKind::PLUS => Some("`+ Send` function types"),
                _ => None,
            };
            if let Some(what) = what {
                self.diags.push(unsupported(span, what));
                return None;
            }
            if let Some(ty) = element.into_node().and_then(Type::cast) {
                params.push(self.lower(&ty));
                conventions.push(std::mem::replace(&mut convention, Convention::Read));
            }
        }
        if params.len() > callable::MAX_PARAMS {
            self.diags.push(unsupported(
                span,
                "function types of more than 32 parameters",
            ));
            return None;
        }
        let ret = match written.ret_type().and_then(|r| r.ty()) {
            Some(ty) => self.lower(&ty),
            None => Ty::Null,
        };
        Some((callable::shape(conventions) | unsafety, params, ret))
    }

    /// `F: fn(A) -> R`, which is `F: Call<(A,), Output = R>`.
    fn callable_bound(
        &mut self,
        subject: Ty,
        bound: &ast::CallableBound,
        list: &mut Vec<Predicate>,
    ) {
        let Some(written) = bound.ty() else {
            return;
        };
        let span = node_span(self.file, bound.syntax());
        let lang = if bound.var_token().is_some() {
            Lang::CallMut
        } else if bound.move_token().is_some() {
            Lang::CallOnce
        } else {
            Lang::Call
        };
        let Some((shape, params, ret)) = self.callable_parts(&written) else {
            return;
        };
        let Some(&trait_) = self.map.lang.get(&lang) else {
            return;
        };
        let taken = match params.len() {
            0 => Ty::Null,
            count => match self.map.tuple_def(count) {
                Some(def) => Ty::Adt(def, TyList::new(&params)),
                None => return,
            },
        };
        let output = self
            .map
            .lang
            .get(&Lang::CallOnce)
            .and_then(|&once| trait_member(self.map, once, mote_base::intern("Output")));
        let Some(output) = output.map(|d| d.def) else {
            self.diags.push(unsupported(span, "function bounds"));
            return;
        };
        let mut predicate = Predicate::new(trait_, &[subject, taken]);
        predicate.bindings.push((output, ret));
        predicate.shape = Some(shape);
        list.push(predicate);
    }

    /// `[T; N]`, the struct `Array<T, N>` of `std`.
    fn array(&mut self, array: &ArrayType) -> Ty {
        let element = array.elem().map_or(Ty::Error, |t| self.lower(&t));
        let Some(written) = array.len() else {
            return Ty::Error;
        };
        let span = node_span(self.file, written.syntax());
        let length = match array_length(&written) {
            Length::Known(length) => Ty::Len(length, ConstType::LENGTH),
            Length::Invalid => {
                self.diags.push(error(
                    Code::E2054,
                    span,
                    "this is not a length an array can have",
                    "An array has from 0 to 4294967295 elements.",
                    "write a smaller, positive length",
                ));
                return Ty::Error;
            }
            Length::NotInteger => {
                self.not_a_length(span);
                return Ty::Error;
            }
            Length::Other => {
                let (length, ty) = self.constant_expr(&written, Some(Ty::Int(IntTy::USize)));
                if length == Ty::Error {
                    return Ty::Error;
                }
                if ty != Ty::Int(IntTy::USize) && !matches!(length, Ty::Len(..)) {
                    self.not_a_length(span);
                    return Ty::Error;
                }
                length
            }
        };
        self.map.array_def().map_or(Ty::Error, |def| {
            Ty::Adt(def, TyList::new(&[element, length]))
        })
    }

    fn not_a_length(&mut self, span: Span) {
        self.diags.push(error(
            Code::E2053,
            span,
            "an array length is a constant `USize`",
            "The length of an array is known when the program is compiled.",
            "write an integer or a `USize` constant",
        ));
    }

    /// `(A, B)`, a struct of `std`.
    fn tuple(&mut self, tuple: &TupleType) -> Ty {
        let span = node_span(self.file, tuple.syntax());
        let elements: Vec<Ty> = tuple.types().map(|t| self.lower(&t)).collect();
        let Some(def) = self.map.tuple_def(elements.len()) else {
            self.diags
                .push(unsupported(span, "tuples of more than 64 elements"));
            return Ty::Error;
        };
        Ty::Adt(def, TyList::new(&elements))
    }

    /// `T?`, which is `Option<T>`.
    fn optional(&mut self, optional: &OptionType) -> Ty {
        let inner = optional.inner().map_or(Ty::Error, |t| self.lower(&t));
        self.map
            .std_item("option", "Option")
            .map_or(Ty::Error, |def| Ty::Adt(def, TyList::new(&[inner])))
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

    /// The value of the constant a type written as one name stands for.
    fn named_constant(&mut self, written: &ast::Type) -> Option<Ty> {
        let ast::Type::PathType(path) = written else {
            return None;
        };
        let mut segments = path.segments();
        let (Some(segment), None) = (segments.next(), segments.next()) else {
            return None;
        };
        let name = segment_name(self.file, &segment)?;
        if segment.generic_args().is_some() || self.params.iter().any(|p| p.name == name) {
            return None;
        }
        let binding = self.map.resolve(self.module, &[name], &mut |_| {}).ok()?;
        let Entity::Def(def) = binding.entity else {
            return None;
        };
        if self.map.def(def)?.kind != DefKind::Const {
            return None;
        }
        self.used.extend(binding.import);
        Some(
            self.constant_value(def, node_span(self.file, written.syntax()))
                .0,
        )
    }

    /// The type written as one argument of a list.
    pub fn argument(&mut self, arg: &GenericArg) -> Ty {
        match arg.ty() {
            // A bare name of a constant is a constant argument.
            Some(written) if let Some(value) = self.named_constant(&written) => value,
            Some(written) => mote_base::stack_guard(|| self.lower(&written)),
            None => {
                let value = arg.value();
                let written = value.as_ref().and_then(|v| {
                    let block = v.block().map(ast::Expr::Block);
                    block.or_else(|| v.literal().map(ast::Expr::Literal))
                });
                match written {
                    Some(written) => {
                        let negated = value
                            .and_then(|v| first_token(v.syntax()))
                            .is_some_and(|t| t.text() == "-");
                        let found = self.constant_expr(&written, None).0;
                        match (negated, found) {
                            (true, Ty::Len(bits, ConstType::Literal { .. })) => {
                                Ty::Len(bits.wrapping_neg(), ConstType::Literal { negated: true })
                            }
                            _ => found,
                        }
                    }
                    None => Ty::Error,
                }
            }
        }
    }

    /// The type of a struct or enum written with `written` arguments, the
    /// omitted ones taking their defaults.
    fn instance(&mut self, def: DefId, written: Vec<Ty>, name: Symbol, span: Span) -> Ty {
        match self.arguments_of(def, written, name, span) {
            Some(args) => {
                if let Some((name, code)) = crate::copy::refers_to_class(self.map, def)
                    && let Some(&target) = args.first()
                    && !crate::copy::fits_weak(self.map, target)
                {
                    self.diags.push(crate::report::error(
                        code,
                        span,
                        format!("`{name}<T>` needs a class type"),
                        "It refers to the object of a class.",
                        "declare the type as a class",
                    ));
                    return Ty::Error;
                }
                Ty::Adt(def, TyList::new(&args))
            }
            None => Ty::Error,
        }
    }

    /// The written arguments of `def` with the defaults of the omitted ones.
    fn arguments_of(
        &mut self,
        def: DefId,
        written: Vec<Ty>,
        name: Symbol,
        span: Span,
    ) -> Option<Vec<Ty>> {
        let generics = generics_of(self.cx, def);
        self.used.extend(&generics.imports);
        let total = generics.params.len();
        let own = &generics.params[generics.outer..];
        let required = own.iter().filter(|p| p.default.is_none()).count();
        if written.len() < required || written.len() > own.len() {
            let takes = if written.len() > own.len() {
                own.len()
            } else {
                required
            };
            self.wrong_count(span, name.as_str(), takes, written.len());
            return None;
        }
        // A local type is named inside the items whose parameters it takes on.
        let mut args = outer_arguments(&generics, self.params);
        args.extend(written);
        for (param, arg) in generics.params.iter().zip(&mut args).skip(generics.outer) {
            match fit(param, self.params, *arg, span) {
                Ok(fitted) => *arg = fitted,
                Err(diag) => {
                    self.diags.push(*diag);
                    return None;
                }
            }
        }
        for at in args.len()..total {
            args.push(default_at(self.cx, def, at).substitute(&args));
        }
        Some(args)
    }

    fn path(&mut self, path: &PathType) -> Ty {
        let span = node_span(self.file, path.syntax());
        let mut segments: Vec<Symbol> = Vec::new();
        let mut arguments: Option<GenericArgList> = None;
        // The arguments of the type before an associated type.
        let mut of_owner: Option<GenericArgList> = None;
        let count = path.segments().count();
        for (at, segment) in path.segments().enumerate() {
            if let Some(args) = segment.generic_args() {
                if at + 1 == count {
                    arguments = Some(args);
                } else if at + 2 == count {
                    of_owner = Some(args);
                } else {
                    let span = node_span(self.file, args.syntax());
                    self.wrong_count(span, "this name", 0, args.args().count());
                    return Ty::Error;
                }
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
        let param = self.params.iter().position(|p| p.name == first);
        let base = param
            .map(|at| Ty::Param(at as u32))
            .or_else(|| self.self_ty.filter(|_| first.as_str() == "Self"));
        if let Some(base) = base {
            if arguments.is_some() {
                self.wrong_count(
                    span,
                    segments[segments.len() - 1].as_str(),
                    0,
                    written.len(),
                );
                return Ty::Error;
            }
            if let Some(args) = &of_owner {
                let span = node_span(self.file, args.syntax());
                self.wrong_count(span, "this name", 0, args.args().count());
                return Ty::Error;
            }
            // `T.Item` is an associated type of a bound of `T`.
            return segments[1..]
                .iter()
                .fold(base, |ty, &name| self.associated(ty, name, span));
        }
        if let Some(found) = self.inherent_path(&segments, of_owner.as_ref(), path, span) {
            return found;
        }
        if let Some(args) = &of_owner {
            let span = node_span(self.file, args.syntax());
            self.wrong_count(span, "this name", 0, args.args().count());
            return Ty::Error;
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
                Some(DefKind::Struct | DefKind::Class | DefKind::Enum) => {
                    return self.instance(def, written, name, span);
                }
                Some(DefKind::Alias) => {
                    let alias = alias_type(self.cx, def);
                    self.used.extend(&alias.imports);
                    let Some(args) = self.arguments_of(def, written, name, span) else {
                        return Ty::Error;
                    };
                    return alias.ty.substitute(&args);
                }
                Some(kind) => kind.describe(),
                None => return Ty::Error,
            },
            Entity::Module(_) => "module",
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

    /// The associated type an inherent block gives `owner` under `name`.
    fn inherent(&self, owner: DefId, name: Symbol) -> Option<DefId> {
        let members = &self.map.def(owner)?.assoc;
        let &(_, member) = members.iter().find(|(n, _)| *n == name)?;
        let kind = self.map.def(member)?.kind;
        (kind == DefKind::Alias).then_some(member)
    }

    fn inherent_type(&mut self, member: DefId, self_ty: Ty, span: Span) -> Ty {
        let alias = alias_type(self.cx, member);
        self.used.extend(&alias.imports);
        match inherent_args(self.cx, member, self_ty) {
            Some(args) => alias.ty.substitute(&args),
            None => {
                self.diags.push(error(
                    Code::E1001,
                    span,
                    "no `extend` block gives these type arguments this associated type",
                    "A block gives its members to the types its header names.",
                    "check the type arguments",
                ));
                Ty::Error
            }
        }
    }

    /// `Type.Name`, where `Name` is an associated type of an inherent block.
    fn inherent_path(
        &mut self,
        segments: &[Symbol],
        of_owner: Option<&GenericArgList>,
        path: &PathType,
        span: Span,
    ) -> Option<Ty> {
        let (&name, owner_path) = segments.split_last()?;
        let owner_name = *owner_path.last()?;
        let used = &mut *self.used;
        let binding = self
            .map
            .resolve(self.module, owner_path, &mut |i| used.push(i));
        let Entity::Def(owner) = binding.ok()?.entity else {
            return None;
        };
        let written: Vec<Ty> = of_owner
            .iter()
            .flat_map(|list| list.args())
            .map(|a| self.argument(&a))
            .collect();
        let (owner, self_ty) = match self.map.def(owner)?.kind {
            DefKind::Struct | DefKind::Class | DefKind::Enum => (owner, None),
            DefKind::Alias => match alias_type(self.cx, owner).ty {
                Ty::Adt(of, args) => (of, Some(Ty::Adt(of, args))),
                _ => return None,
            },
            _ => return None,
        };
        let member = self.inherent(owner, name)?;
        // Resolving the whole path checks that the member is visible.
        if let Err((at, problem)) = self.map.resolve(self.module, segments, &mut |_| {}) {
            let diag = self.path_error(segments, at, problem, path);
            self.diags.extend(diag);
            return Some(Ty::Error);
        }
        let self_ty = self_ty.unwrap_or_else(|| self.instance(owner, written, owner_name, span));
        Some(self.inherent_type(member, self_ty, span))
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
                "A private name is visible in its module and below, a `pub(pkg)` one in its package.",
                "make it visible to this module, or use what is `pub`",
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
/// The deepest chain of associated types a bound is read through.
const MAX_PROJECTION: u32 = 16;

/// Bounds, the traits they name and the associated types they give.
impl TypeScope<'_, '_> {
    /// Adds the bounds written on the parameters and `where` clause of `node`.
    pub(crate) fn bounds(&mut self, node: &SyntaxNode, list: &mut Vec<Predicate>) {
        let (bounds, callables) = written_bounds(self.file, node);
        for (subject, bound) in bounds {
            if let Some(subject) = self.subject(subject) {
                self.bound(subject, &bound, list);
            }
        }
        for (subject, bound) in callables {
            if let Some(subject) = self.subject(subject) {
                self.callable_bound(subject, &bound, list);
            }
        }
    }

    /// The type a written bound is about.
    fn subject(&mut self, subject: Subject) -> Option<Ty> {
        match subject {
            Subject::Param(name) => {
                let at = self.params.iter().position(|p| p.name == name)?;
                Some(Ty::Param(at as u32))
            }
            Subject::Written(written) => Some(self.lower(&written)),
        }
    }

    /// Adds the supertraits written after the name of a trait.
    pub(crate) fn supertraits(&mut self, node: &SyntaxNode, list: &mut Vec<Predicate>) {
        let bounds = node.children().filter_map(ast::BoundList::cast);
        for bounds in bounds {
            for bound in bounds.bounds() {
                self.bound(Ty::Param(0), &bound, list);
            }
        }
    }

    /// Adds what one bound asks of `subject`.
    pub(crate) fn bound(&mut self, subject: Ty, bound: &ast::Bound, list: &mut Vec<Predicate>) {
        let span = node_span(self.file, bound.syntax());
        let Some(path) = bound.ty() else {
            return;
        };
        if first_token(bound.syntax()).is_some_and(|t| t.text() == "?") {
            let name = path
                .segments()
                .last()
                .and_then(|s| segment_name(self.file, &s));
            // The parameter itself says that it may be moved.
            if name.is_none_or(|n| n.as_str() != "Copyable") {
                self.diags.push(error(
                    Code::E3006,
                    span,
                    "unknown `?` bound",
                    "`?Copyable` is the only bound that starts with `?`.",
                    "remove the `?`",
                ));
            }
            return;
        }
        list.extend(self.trait_ref(subject, &path));
    }

    /// The trait a path names, asked of `subject`.
    pub(crate) fn trait_ref(&mut self, subject: Ty, path: &PathType) -> Option<Predicate> {
        let span = node_span(self.file, path.syntax());
        let segments: Vec<Symbol> = path
            .segments()
            .filter_map(|s| segment_name(self.file, &s))
            .collect();
        let name = *segments.last()?;
        let used = &mut *self.used;
        let resolved = self
            .map
            .resolve(self.module, &segments, &mut |i| used.push(i));
        let def = match resolved {
            Ok(binding) => match binding.entity {
                Entity::Def(def) if self.map.def(def).is_some_and(|d| d.kind == DefKind::Trait) => {
                    def
                }
                // Every type is `Copyable`.
                Entity::Unsupported if name.as_str() == "Copyable" => return None,
                Entity::Unsupported => {
                    self.diags.push(unsupported(
                        span,
                        &format!("`{name}`, which is part of `std`"),
                    ));
                    return None;
                }
                Entity::Error => return None,
                _ => {
                    self.diags.push(error(
                        Code::E1002,
                        span,
                        format!("`{name}` is not a trait, expected a trait"),
                        "A bound and a conformance name a trait.",
                        "name a trait",
                    ));
                    return None;
                }
            },
            Err((at, problem)) => {
                if let Some(diag) = self.path_error(&segments, at, problem, path) {
                    self.diags.push(diag);
                }
                return None;
            }
        };
        let list = path.segments().last().and_then(|s| s.generic_args());
        let written: Vec<Ty> = list
            .iter()
            .flat_map(|l| l.args())
            .map(|a| self.argument(&a))
            .collect();
        let generics = generics_of(self.cx, def);
        self.used.extend(&generics.imports);
        // Those of the items around a local trait are not written.
        let first = 1 + generics.outer;
        let params = generics.params.get(first..).unwrap_or(&[]);
        let required = params.iter().filter(|p| p.default.is_none()).count();
        if written.len() < required || written.len() > params.len() {
            let takes = if written.len() > params.len() {
                params.len()
            } else {
                required
            };
            self.wrong_count(span, name.as_str(), takes, written.len());
            return None;
        }
        let mut written = written;
        for (param, arg) in params.iter().zip(&mut written) {
            match fit(param, self.params, *arg, span) {
                Ok(fitted) => *arg = fitted,
                Err(diag) => {
                    self.diags.push(*diag);
                    return None;
                }
            }
        }
        let mut args = vec![subject];
        args.extend(outer_arguments(&generics, self.params));
        args.extend(&written);
        // `Self` comes before the parameters that are written.
        for at in written.len() + first..first + params.len() {
            args.push(default_at(self.cx, def, at).substitute(&args));
        }
        let mut predicate = Predicate::new(def, &args);
        for binding in list.iter().flat_map(|l| l.bindings()) {
            let Some((name, span)) = binding.name().and_then(|n| name_ref(self.file, &n)) else {
                continue;
            };
            let ty = binding.ty().map_or(Ty::Error, |t| self.lower(&t));
            let found = self.declared_by(&predicate, name);
            match found.first() {
                Some(&(assoc, _)) => predicate.bindings.push((assoc, ty)),
                None => self.no_associated_type(def, name, span),
            }
        }
        Some(predicate)
    }

    pub(crate) fn misplaced_binding(&mut self, path: &PathType) {
        let span = node_span(self.file, path.syntax());
        self.diags.push(error(
            Code::E3007,
            span,
            "an associated type binding is not expected here",
            "`Name = Type` is written in a bound.",
            "write `type Name = Type` in the block",
        ));
    }

    fn no_associated_type(&mut self, trait_: DefId, name: Symbol, span: Span) {
        let owner = self.map.def(trait_).map(|d| d.name);
        let owner = owner.map_or("?", |n| n.as_str());
        self.diags.push(error(
            Code::E3121,
            span,
            format!("the trait `{owner}` has no associated type `{name}`"),
            "An associated type is one that the trait or a supertrait declares.",
            "check the spelling",
        ));
    }

    /// The associated types called `name` of a trait and its supertraits, each
    /// with the arguments of its trait.
    fn declared_by(&self, predicate: &Predicate, name: Symbol) -> Vec<(DefId, TyList)> {
        let mut found: Vec<(DefId, TyList)> = Vec::new();
        for above in elaborate(self.cx, std::slice::from_ref(predicate)) {
            let member = trait_member(self.map, above.trait_, name);
            if let Some(member) = member.filter(|m| m.kind == DefKind::AssocType)
                && !found.contains(&(member.def, above.args))
            {
                found.push((member.def, above.args));
            }
        }
        found
    }

    /// The bounds in scope that say what `base` implements.
    fn bounding(&mut self, base: Ty) -> Vec<Predicate> {
        let mut found = Vec::new();
        if let Ty::Proj(assoc, args) = base {
            let info = assoc_info(self.cx, assoc);
            found.extend(info.bounds.iter().map(|p| p.substitute(args.as_slice())));
        }
        let Some(context) = self.context else {
            return found;
        };
        for (def, node) in scopes_of(self.cx, self.map, context) {
            if let Ty::Param(at) = base
                && let Some(name) = self.params.get(at as usize).map(|p| p.name)
            {
                for (subject, bound) in written_bounds(self.file, &node).0 {
                    let names = match subject {
                        Subject::Param(subject) => subject == name,
                        Subject::Written(written) => single_name(self.file, &written) == Some(name),
                    };
                    if names && let Some(path) = bound.ty() {
                        found.extend(self.quiet_trait_ref(base, &path));
                    }
                }
            }
            if ast::TraitItem::cast(node.clone()).is_some() && base == Ty::Param(0) {
                let count = generics_of(self.cx, def).params.len().max(1);
                let inherited = self.map.def(def).is_some_and(|d| d.kind == DefKind::Trait);
                let count = match inherited {
                    true => count,
                    false => generics_of(self.cx, def).inherited,
                };
                let args: Vec<Ty> = (0..count as u32).map(Ty::Param).collect();
                found.push(Predicate::new(def, &args));
            }
            if Some(base) == self.self_ty
                && let Some(path) = ast::ExtendItem::cast(node).and_then(|e| e.trait_type())
            {
                found.extend(self.quiet_trait_ref(base, &path));
            }
        }
        found
    }

    /// [`Self::trait_ref`] of a bound that is reported where it is declared.
    fn quiet_trait_ref(&mut self, subject: Ty, path: &PathType) -> Option<Predicate> {
        let before = self.diags.len();
        let found = self.trait_ref(subject, path);
        self.diags.truncate(before);
        found
    }

    /// The type that `base.name` stands for.
    fn associated(&mut self, base: Ty, name: Symbol, span: Span) -> Ty {
        if base == Ty::Error {
            return Ty::Error;
        }
        if let Ty::Adt(owner, _) = base
            && let Some(member) = self.inherent(owner, name)
        {
            return self.inherent_type(member, base, span);
        }
        if self.projecting >= MAX_PROJECTION {
            self.diags.push(error(
                Code::E3013,
                span,
                "these associated types go round in a circle",
                "An associated type stands for a type that exists without it.",
                "name a type in one of the bounds",
            ));
            return Ty::Error;
        }
        self.projecting += 1;
        let mut found: Vec<(DefId, TyList)> = Vec::new();
        for predicate in self.bounding(base) {
            for one in self.declared_by(&predicate, name) {
                if !found.contains(&one) {
                    found.push(one);
                }
            }
        }
        self.projecting -= 1;
        match found[..] {
            [(assoc, args)] => Ty::Proj(assoc, args),
            [] => {
                self.diags.push(error(
                    Code::E1001,
                    span,
                    format!("cannot find `{name}`"),
                    "An associated type is declared by a bound of the type.",
                    "add a bound whose trait declares it",
                ));
                Ty::Error
            }
            _ => {
                self.diags.push(error(
                    Code::E3032,
                    span,
                    format!("`{name}` is an associated type of more than one bound"),
                    "A name stands for one thing.",
                    format!("write `(Type as Trait).{name}`"),
                ));
                Ty::Error
            }
        }
    }

    /// `(Type as Trait).Name`.
    fn qualified(&mut self, path: &ast::QualPathType) -> Ty {
        let (Some(subject), Some(trait_), Some(segment)) =
            (path.self_type(), path.trait_type(), path.segment())
        else {
            return Ty::Error;
        };
        let subject = self.lower(&subject);
        let Some(predicate) = self.trait_ref(subject, &trait_) else {
            return Ty::Error;
        };
        let Some((name, span)) = segment.name().and_then(|n| name_ref(self.file, &n)) else {
            return Ty::Error;
        };
        match self.declared_by(&predicate, name)[..] {
            [(assoc, args), ..] => Ty::Proj(assoc, args),
            [] => {
                self.no_associated_type(predicate.trait_, name, span);
                Ty::Error
            }
        }
    }
}

/// The name of a type written as one segment.
fn single_name(file: FileId, ty: &Type) -> Option<Symbol> {
    let Type::PathType(path) = ty else {
        return None;
    };
    let mut segments = path.segments();
    let first = segments.next()?;
    match segments.next() {
        Some(_) => None,
        None => segment_name(file, &first),
    }
}
