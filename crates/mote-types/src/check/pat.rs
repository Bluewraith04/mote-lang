//! Patterns: what they match and the names they bind.

use std::sync::Arc;

use mote_base::{Code, Span, Symbol};
use mote_syntax::ast::{self, AstNode};
use mote_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, literals};

use super::call::Target;
use super::comptime::has_param;
use super::generic::Written;
use super::slice::Seq;
use super::{Checker, Flags};
use crate::body::{Bound, LocalId, PatId, PatKind};
use crate::collect::{name_of, name_ref};
use crate::comptime::{ConstValue, const_value};
use crate::defs::Entity;
use crate::infer::VarKind;
use crate::report::{first_token, token_span};
use crate::sig::{Shape, VariantSig, item_signature};
use crate::ty::{DefId, DefKind, IntTy, Ty, TyList};

/// The names a pattern binds.
#[derive(Default)]
struct Bindings {
    bound: Vec<(Symbol, LocalId)>,
    /// The names of the first alternative, shared by the others.
    shared: Vec<(Symbol, LocalId)>,
}

/// What a name or a path in a pattern stands for.
enum Named {
    Variant(DefId, u32, Written),
    Constant(DefId, Written),
}

/// How the parts of a variant pattern are written.
enum Parts {
    Unit,
    Tuple(Vec<ast::Pat>),
    Named {
        fields: Vec<ast::FieldPat>,
        rest: bool,
    },
}

fn has_token(node: &SyntaxNode, kind: SyntaxKind) -> bool {
    node.children_with_tokens().any(|e| e.kind() == kind)
}

fn children<N: AstNode>(node: &SyntaxNode) -> Vec<N> {
    node.children().filter_map(N::cast).collect()
}

/// Whether `a` is below `b`.
fn below(a: Bound, b: Bound) -> bool {
    let negative = |bound: Bound| bound.negative && bound.magnitude != 0;
    match (negative(a), negative(b)) {
        (true, false) => true,
        (false, true) => false,
        (true, true) => a.magnitude > b.magnitude,
        (false, false) => a.magnitude < b.magnitude,
    }
}

impl Checker<'_, '_> {
    /// Checks a pattern against the type it takes apart. The caller brings
    /// the names into scope.
    pub(super) fn pattern(
        &mut self,
        pattern: &ast::Pat,
        ty: Ty,
        mutable: bool,
    ) -> (PatId, Vec<(Symbol, LocalId)>) {
        let mut bindings = Bindings::default();
        let pat = self.sub_pattern(pattern, ty, mutable, &mut bindings);
        (pat, bindings.bound)
    }

    fn sub_pattern(
        &mut self,
        pattern: &ast::Pat,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatId {
        let span = self.span(pattern.syntax());
        let limit = self.cx.limits().expr_nesting;
        if self.depth >= limit {
            return self.pat_id(ty, span, PatKind::Error);
        }
        self.depth += 1;
        let kind =
            mote_base::stack_guard(|| self.pattern_kind(pattern, span, ty, mutable, bindings));
        self.depth -= 1;
        self.pat_id(ty, span, kind)
    }

    fn pattern_kind(
        &mut self,
        pattern: &ast::Pat,
        span: Span,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatKind {
        use ast::Pat as P;
        match pattern {
            P::WildcardPat(_) => PatKind::Wild,
            P::IdentPat(ident) => {
                let var = ident.var_token().is_some();
                let Some((name, name_span)) = name_of(self.file, ident) else {
                    return PatKind::Error;
                };
                let named = (!var).then(|| self.pattern_name(name)).flatten();
                if let Some(named) = named {
                    return self.named_pattern(
                        Some(named),
                        Parts::Unit,
                        span,
                        ty,
                        mutable,
                        bindings,
                    );
                }
                // A `var` binding of a loop names the place of a `MutRef`.
                if self.walking
                    && (mutable || var)
                    && let Some(referred) = self.referred(ty)
                {
                    let inner = match self.binding(name, name_span, referred, true, bindings) {
                        Some(local) => PatKind::Binding { local, sub: None },
                        None => PatKind::Error,
                    };
                    self.aliased += 1;
                    return PatKind::Deref(self.pat_id(referred, span, inner));
                }
                match self.binding(name, name_span, ty, mutable || var, bindings) {
                    Some(local) => PatKind::Binding { local, sub: None },
                    None => PatKind::Error,
                }
            }
            P::BindAtPat(at) => {
                let Some((name, name_span)) = name_of(self.file, at) else {
                    return PatKind::Error;
                };
                let var = has_token(at.syntax(), SyntaxKind::KW_VAR);
                let local = self.binding(name, name_span, ty, mutable || var, bindings);
                let sub = at
                    .pat()
                    .map(|p| self.sub_pattern(&p, ty, mutable, bindings));
                match local {
                    Some(local) => PatKind::Binding { local, sub },
                    None => PatKind::Error,
                }
            }
            P::LiteralPat(literal) => self.literal_pattern(literal, span, ty),
            P::RangePat(range) => self.range_pattern(range, span, ty),
            P::OrPat(or) => self.or_pattern(or, ty, mutable, bindings),
            P::PathPat(path) => {
                let target = path.path().and_then(|p| self.pattern_path(&p));
                self.named_pattern(target, Parts::Unit, span, ty, mutable, bindings)
            }
            P::TupleStructPat(tuple) => {
                let target = tuple.path().and_then(|p| self.pattern_path(&p));
                let parts = Parts::Tuple(tuple.fields().collect());
                self.named_pattern(target, parts, span, ty, mutable, bindings)
            }
            P::StructPat(record) => {
                let target = record.path().and_then(|p| self.pattern_path(&p));
                let parts = Parts::Named {
                    fields: record
                        .fields()
                        .filter(|f| self.admits(f.syntax()))
                        .collect(),
                    rest: record.rest().is_some(),
                };
                self.named_pattern(target, parts, span, ty, mutable, bindings)
            }
            P::InferredVariantPat(inferred) => {
                let node = inferred.syntax();
                let parts = if has_token(node, SyntaxKind::L_PAREN) {
                    Parts::Tuple(inferred.elements().collect())
                } else if has_token(node, SyntaxKind::L_BRACE) {
                    Parts::Named {
                        fields: inferred
                            .fields()
                            .filter(|f| self.admits(f.syntax()))
                            .collect(),
                        rest: !children::<ast::RestPat>(node).is_empty(),
                    }
                } else {
                    Parts::Unit
                };
                let target = inferred
                    .name()
                    .and_then(|n| name_ref(self.file, &n))
                    .and_then(|(name, at)| self.inferred_variant(name, at, Some(ty)))
                    .map(|(def, variant)| Named::Variant(def, variant, Written::default()));
                self.named_pattern(target, parts, span, ty, mutable, bindings)
            }
            P::TuplePat(tuple) => {
                self.tuple_pattern(tuple.elements().collect(), span, ty, mutable, bindings)
            }
            P::SlicePat(slice) => {
                let elements = slice.elements().collect();
                self.array_pattern(elements, span, ty, mutable, bindings)
            }
            P::RestPat(_) => {
                self.unsupported(span, "rest patterns here");
                PatKind::Error
            }
        }
    }

    /// `[a, b]`, `[first, ..]` and `[.., last]` of a fixed array.
    fn array_pattern(
        &mut self,
        patterns: Vec<ast::Pat>,
        span: Span,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatKind {
        let Some(seq) = self.elements_of(ty) else {
            match self.table.resolve(ty) {
                Ty::Error | Ty::Never => {}
                Ty::Var(_) => self.report(
                    Code::E2009,
                    span,
                    "cannot tell what the array holds",
                    "An array pattern needs a known array type.",
                    "write the type of the value",
                ),
                Ty::Adt(def, _) if self.map.std_item("list", "List") == Some(def) => {
                    self.unsupported(span, "patterns of lists");
                }
                other => {
                    let name = self.name_of_ty(other);
                    self.report(
                        Code::E2049,
                        span,
                        format!("this pattern is an array, the value is a `{name}`"),
                        "A pattern has the type of the value it takes apart.",
                        format!("write a pattern of `{name}`"),
                    );
                }
            }
            self.unknown_parts(&Parts::Tuple(patterns), mutable, bindings);
            return PatKind::Error;
        };
        let element = seq.element();
        let length = match seq {
            Seq::Array(_, length) => Some(length),
            Seq::Slice(_) | Seq::MutSlice(_) => None,
        };
        let mut prefix = Vec::new();
        let mut suffix = Vec::new();
        let mut rest = false;
        let mut named = None;
        for pattern in &patterns {
            if let ast::Pat::RestPat(rest_pattern) = pattern {
                let span = self.span(pattern.syntax());
                if rest {
                    self.report(
                        Code::E2049,
                        span,
                        "a pattern has one `..`",
                        "`..` stands for all the elements not written.",
                        "remove one",
                    );
                } else if let Some((name, name_span)) = name_of(self.file, rest_pattern) {
                    // `..name` is a view of what the other patterns leave.
                    let ty = self.slice_of(element);
                    named = self
                        .binding(name, name_span, ty, mutable, bindings)
                        .map(|local| {
                            let kind = PatKind::Binding { local, sub: None };
                            self.pat_id(ty, span, kind)
                        });
                }
                rest = true;
                continue;
            }
            let pat = self.sub_pattern(pattern, element, mutable, bindings);
            if rest {
                suffix.push(pat);
            } else {
                prefix.push(pat);
            }
        }
        let written = (prefix.len() + suffix.len()) as u64;
        // A length that is a const parameter is told apart by the pattern.
        if let Some(Ty::Len(count, _)) = length
            && (written > count || !rest && written != count)
        {
            self.report(
                Code::E2049,
                span,
                format!("the pattern has {written} elements, the value has {count}"),
                "A pattern has one part for each element, or `..` for the others.",
                "add or remove elements, or use `..`",
            );
            return PatKind::Error;
        }
        PatKind::Array {
            prefix,
            rest,
            named,
            suffix,
        }
    }

    fn tuple_pattern(
        &mut self,
        patterns: Vec<ast::Pat>,
        span: Span,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatKind {
        let rest = patterns.iter().any(|p| matches!(p, ast::Pat::RestPat(_)));
        // With `..` the value says how long the tuple is.
        let arity = match self.table.resolve(ty) {
            Ty::Adt(def, args) if rest && self.map.is_tuple(def) => Some(args.as_slice().len()),
            _ if rest => None,
            _ => Some(patterns.len()),
        };
        let parts = Parts::Tuple(patterns);
        match arity.and_then(|arity| self.map.tuple_def(arity)) {
            Some(def) => self.variant(
                def,
                0,
                Written::default(),
                parts,
                span,
                ty,
                mutable,
                bindings,
            ),
            None => {
                self.report(
                    Code::E2009,
                    span,
                    "cannot tell how long the tuple is",
                    "`..` needs a known tuple type.",
                    "write the type of the value",
                );
                self.unknown_parts(&parts, mutable, bindings);
                PatKind::Error
            }
        }
    }

    /// The unit struct, unit variant or constant a bare name stands for.
    fn pattern_name(&mut self, name: Symbol) -> Option<Named> {
        let entity = if self.scope.iter().any(|(n, _)| *n == name) {
            self.entity_in_scope(name)?
        } else {
            let binding = self.map.lookup(self.module, name)?;
            let entity = binding.entity;
            if matches!(entity, Entity::Def(_) | Entity::Variant(..)) {
                self.used.extend(binding.import);
            }
            entity
        };
        let (def, variant) = match entity {
            Entity::Def(def) if self.kind_of(def) == Some(DefKind::Const) => {
                return Some(Named::Constant(def, Written::default()));
            }
            Entity::Def(def) if self.kind_of(def) == Some(DefKind::Struct) => (def, 0),
            Entity::Variant(def, variant) => (def, variant),
            _ => return None,
        };
        let adt = self.adt(def)?;
        (adt.variants[variant as usize].shape == Shape::Unit).then_some(Named::Variant(
            def,
            variant,
            Written::default(),
        ))
    }

    /// The struct, variant or constant a path names.
    fn pattern_path(&mut self, path: &ast::PathType) -> Option<Named> {
        let span = self.span(path.syntax());
        let mut entity: Option<Entity> = None;
        let mut written = Written::default();
        for segment in path.segments() {
            let given = self.written(segment.generic_args());
            let (name, name_span) = segment.name().and_then(|n| name_ref(self.file, &n))?;
            entity = Some(match entity {
                Some(owner) => {
                    let before = std::mem::take(&mut written);
                    let (member, after) = self.member_written(owner, before, name, name_span);
                    written = after;
                    member
                }
                None => match self.head_entity(name, name_span, name_span) {
                    Some(entity) => entity,
                    None => break,
                },
            });
            written.own = given;
            if name.as_str() == "Self"
                && written.own.is_empty()
                && let Some(Ty::Adt(_, args)) = self.generics.self_ty
            {
                written.own = args.as_slice().to_vec();
            }
            if entity == Some(Entity::Error) {
                return None;
            }
        }
        let entity = entity.map(|entity| self.through_alias(entity, &mut written, span));
        match entity {
            Some(Entity::Def(def)) if self.kind_of(def) == Some(DefKind::Struct) => {
                Some(Named::Variant(def, 0, written))
            }
            Some(Entity::Def(def)) if self.kind_of(def) == Some(DefKind::Const) => {
                Some(Named::Constant(def, written))
            }
            Some(Entity::Variant(def, variant)) => Some(Named::Variant(def, variant, written)),
            Some(Entity::Error | Entity::Unsupported) => None,
            _ => {
                self.not_a_shape(span);
                None
            }
        }
    }

    fn not_a_shape(&mut self, span: Span) {
        self.report(
            Code::E1002,
            span,
            "this is not a struct, variant or constant",
            "A path in a pattern names a struct, a variant or a constant.",
            "name one of those, or bind with a single name",
        );
    }

    fn named_pattern(
        &mut self,
        target: Option<Named>,
        parts: Parts,
        span: Span,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatKind {
        match (target, &parts) {
            (Some(Named::Variant(def, variant, written)), _) => {
                return self.variant(def, variant, written, parts, span, ty, mutable, bindings);
            }
            (Some(Named::Constant(def, written)), Parts::Unit) => {
                return self.constant_pattern(def, &written, span, ty);
            }
            (Some(Named::Constant(..)), _) => self.not_a_shape(span),
            (None, _) => {}
        }
        self.unknown_parts(&parts, mutable, bindings);
        PatKind::Error
    }

    /// The value of a constant used as a pattern, and the constant's type.
    fn pattern_value(
        &mut self,
        def: DefId,
        written: &Written,
        span: Span,
        expected: Ty,
    ) -> Option<(ConstValue, Ty)> {
        let data = self.map.def(def)?;
        if self.cx.lookup(data.ast).kind == SyntaxKind::STATIC_ITEM {
            self.report(
                Code::E2049,
                span,
                "a static is not a constant",
                "A pattern is fixed when the program is compiled.",
                "compare the value in a guard",
            );
            return None;
        }
        let name = data.name;
        let item = item_signature(self.cx, def);
        let signature = item.as_fn()?;
        let target = Target {
            name,
            at: span,
            written: written.clone(),
            span,
            expected: Some(expected),
        };
        let args = self.item_arguments(def, &item.generics, &target);
        self.select();
        let ty = self.normalize(signature.ret.substitute(&args), span);
        let args: Vec<Ty> = args.iter().map(|&arg| self.table.zonk(arg)).collect();
        if args
            .iter()
            .any(|&arg| has_param(arg) || Flags::of(arg).variable)
        {
            self.report(
                Code::E2049,
                span,
                "this constant depends on a type that is not known here",
                "A pattern is fixed when the function is checked.",
                "compare the value in a guard",
            );
            return None;
        }
        // What is wrong with the value is reported at the constant.
        let value = const_value(self.cx, (def, TyList::new(&args)));
        value.0.as_ref().ok().map(|value| (value.clone(), ty))
    }

    fn constant_pattern(&mut self, def: DefId, written: &Written, span: Span, ty: Ty) -> PatKind {
        let Some((value, found)) = self.pattern_value(def, written, span, ty) else {
            return PatKind::Error;
        };
        let kind = match &value {
            ConstValue::Int(bits) => match found {
                Ty::Int(int) => Some(exactly(integer_bound(int, *bits))),
                _ => None,
            },
            ConstValue::Char(c) => Some(exactly(Bound {
                negative: false,
                magnitude: u128::from(u32::from(*c)),
            })),
            ConstValue::Bool(value) => Some(PatKind::Bool(*value)),
            ConstValue::Str(text) => Some(PatKind::String(text.clone())),
            ConstValue::Float(_) => {
                self.float_pattern(span);
                return PatKind::Error;
            }
            ConstValue::Variant(variant, _) => match found {
                Ty::Adt(adt, _) if self.fieldless(adt) => Some(PatKind::Variant {
                    adt,
                    variant: *variant,
                    fields: Vec::new(),
                }),
                _ => None,
            },
            _ => None,
        };
        let Some(kind) = kind else {
            let name = self.name_of_ty(found);
            self.report(
                Code::E2049,
                span,
                format!("a constant of type `{name}` cannot be a pattern"),
                "A constant pattern is an integer, a `Char`, a `Bool`, a `String` or a variant of \
                 an enum without fields.",
                "compare the value in a guard",
            );
            return PatKind::Error;
        };
        self.fitted(ty, found, kind, span)
    }

    /// Whether no variant of an enum has fields.
    fn fieldless(&mut self, def: DefId) -> bool {
        self.kind_of(def) == Some(DefKind::Enum)
            && self
                .adt(def)
                .is_some_and(|adt| adt.variants.iter().all(|v| v.fields.is_empty()))
    }

    /// `kind`, if a value of type `found` fits one of type `ty`.
    fn fitted(&mut self, ty: Ty, found: Ty, kind: PatKind, span: Span) -> PatKind {
        // A string matches a borrowed string too.
        if found == Ty::String && self.table.resolve(ty) == Ty::StrSlice {
            return kind;
        }
        if self.pattern_type(ty, found, span) {
            kind
        } else {
            PatKind::Error
        }
    }

    /// Binds the names inside a pattern that was reported.
    fn unknown_parts(&mut self, parts: &Parts, mutable: bool, bindings: &mut Bindings) {
        match parts {
            Parts::Unit => {}
            Parts::Tuple(patterns) => {
                for pattern in patterns {
                    if !matches!(pattern, ast::Pat::RestPat(_)) {
                        self.sub_pattern(pattern, Ty::Error, mutable, bindings);
                    }
                }
            }
            Parts::Named { fields, .. } => {
                for field in fields {
                    self.field_value(field, Ty::Error, mutable, bindings);
                }
            }
        }
    }

    /// The pattern of one `name`, `var name` or `name: pattern`.
    fn field_value(
        &mut self,
        field: &ast::FieldPat,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatId {
        if let Some(pattern) = field.pat() {
            return self.sub_pattern(&pattern, ty, mutable, bindings);
        }
        let span = self.span(field.syntax());
        let var = field.var_token().is_some();
        let local = field
            .name()
            .and_then(|n| name_ref(self.file, &n))
            .and_then(|(name, at)| self.binding(name, at, ty, mutable || var, bindings));
        let kind = match local {
            Some(local) => PatKind::Binding { local, sub: None },
            None => PatKind::Error,
        };
        self.pat_id(ty, span, kind)
    }

    #[allow(clippy::too_many_arguments)]
    fn variant(
        &mut self,
        def: DefId,
        variant: u32,
        written: Written,
        parts: Parts,
        span: Span,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatKind {
        let is_variant = self.kind_of(def) == Some(DefKind::Enum);
        let args = self.adt_arguments(def, is_variant, &written, span);
        let found = Checker::adt_type(def, &args);
        if !self.pattern_type(ty, found, span) {
            self.unknown_parts(&parts, mutable, bindings);
            return PatKind::Error;
        }
        let args: Vec<Ty> = args.iter().map(|&arg| self.table.zonk(arg)).collect();
        let Some(declared) = self.variant_at(def, variant, &args, span) else {
            self.unknown_parts(&parts, mutable, bindings);
            return PatKind::Error;
        };
        let fields = match (&parts, declared.shape) {
            (Parts::Unit, Shape::Unit) => Some(Vec::new()),
            (Parts::Tuple(patterns), Shape::Tuple) => {
                self.tuple_parts(def, &declared, patterns, span, mutable, bindings)
            }
            (Parts::Named { fields, rest }, Shape::Named) => {
                Some(self.named_parts(def, &declared, fields, *rest, span, mutable, bindings))
            }
            _ => {
                let help = match declared.shape {
                    Shape::Unit => "write the bare name",
                    Shape::Tuple => "write `Name(..)`",
                    Shape::Named => "write `Name { .. }`",
                };
                self.report(
                    Code::E2049,
                    span,
                    "the pattern is not shaped like the declaration",
                    "A pattern is written the way the value is built.",
                    help,
                );
                self.unknown_parts(&parts, mutable, bindings);
                None
            }
        };
        match fields {
            Some(fields) => PatKind::Variant {
                adt: def,
                variant,
                fields,
            },
            None => PatKind::Error,
        }
    }

    fn tuple_parts(
        &mut self,
        def: DefId,
        declared: &VariantSig,
        patterns: &[ast::Pat],
        span: Span,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> Option<Vec<PatId>> {
        let count = declared.fields.len();
        let rest = patterns
            .iter()
            .position(|p| matches!(p, ast::Pat::RestPat(_)));
        let written = patterns.len() - usize::from(rest.is_some());
        let fits = match rest {
            Some(_) => written <= count,
            None => written == count,
        };
        if !fits {
            self.report(
                Code::E2049,
                span,
                format!("the pattern has {written} fields, the value has {count}"),
                "A pattern has one part for each field, or `..` for the others.",
                "add or remove parts",
            );
        }
        let before = rest.unwrap_or(patterns.len());
        let mut fields = vec![None; count];
        for (at, pattern) in patterns.iter().enumerate() {
            if let ast::Pat::RestPat(rest_pattern) = pattern {
                let span = self.span(pattern.syntax());
                if rest != Some(at) {
                    self.report(
                        Code::E2049,
                        span,
                        "a pattern has one `..`",
                        "`..` stands for all the fields not written.",
                        "remove one",
                    );
                } else if name_of(self.file, rest_pattern).is_some() {
                    self.unsupported(span, "named rest patterns");
                }
                continue;
            }
            // Parts after `..` count from the end.
            let index = if at < before {
                Some(at)
            } else {
                (count + at).checked_sub(patterns.len())
            };
            let index = index.filter(|&i| i < count && fields[i].is_none());
            let Some(index) = index else {
                self.sub_pattern(pattern, Ty::Error, mutable, bindings);
                continue;
            };
            let field = &declared.fields[index];
            if !matches!(pattern, ast::Pat::WildcardPat(_)) {
                let at = self.span(pattern.syntax());
                self.check_field_access(def, field.vis, field.name, at);
            }
            fields[index] = Some(self.sub_pattern(pattern, field.ty, mutable, bindings));
        }
        let fields = self.fill(declared, fields, span);
        fits.then_some(fields)
    }

    #[allow(clippy::too_many_arguments)]
    fn named_parts(
        &mut self,
        def: DefId,
        declared: &VariantSig,
        written: &[ast::FieldPat],
        rest: bool,
        span: Span,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> Vec<PatId> {
        let mut fields = vec![None; declared.fields.len()];
        for field in written {
            let Some((name, name_span)) = field.name().and_then(|n| name_ref(self.file, &n)) else {
                continue;
            };
            let Some(index) = declared.fields.iter().position(|f| f.name == name) else {
                let owner = self.name_of_def(def);
                self.report(
                    Code::E2013,
                    name_span,
                    format!("`{owner}` has no field `{name}`"),
                    "A pattern names fields that are declared.",
                    "check the spelling",
                );
                self.field_value(field, Ty::Error, mutable, bindings);
                continue;
            };
            let sig = &declared.fields[index];
            self.check_field_access(def, sig.vis, name, name_span);
            let pat = self.field_value(field, sig.ty, mutable, bindings);
            if fields[index].replace(pat).is_some() {
                self.report(
                    Code::E2011,
                    name_span,
                    format!("the field `{name}` is matched twice"),
                    "A pattern names each field once.",
                    "remove one of them",
                );
            }
        }
        let missing: Vec<&str> = declared
            .fields
            .iter()
            .zip(&fields)
            .filter(|(_, pat)| pat.is_none())
            .map(|(f, _)| f.name.as_str())
            .collect();
        if !rest && !missing.is_empty() {
            let list = missing.join("`, `");
            self.report(
                Code::E2049,
                span,
                format!("the pattern leaves out `{list}`"),
                "A pattern names every field or ends with `..`.",
                "name them or add `..`",
            );
        }
        self.fill(declared, fields, span)
    }

    /// Puts a wildcard where no pattern was written.
    fn fill(
        &mut self,
        declared: &VariantSig,
        fields: Vec<Option<PatId>>,
        span: Span,
    ) -> Vec<PatId> {
        fields
            .into_iter()
            .zip(&declared.fields)
            .map(|(pat, field)| pat.unwrap_or_else(|| self.pat_id(field.ty, span, PatKind::Wild)))
            .collect()
    }

    /// Requires a pattern of type `found` to fit a value of type `ty`.
    fn pattern_type(&mut self, ty: Ty, found: Ty, span: Span) -> bool {
        if matches!(self.table.resolve(ty), Ty::Error | Ty::Never) {
            return false;
        }
        if self.table.unify(ty, found) {
            return true;
        }
        let (expected, found) = (self.name_of_ty(ty), self.name_of_ty(found));
        self.report(
            Code::E2049,
            span,
            format!("this pattern is a `{found}`, the value is a `{expected}`"),
            "A pattern has the type of the value it takes apart.",
            format!("write a pattern of `{expected}`"),
        );
        false
    }

    fn binding(
        &mut self,
        name: Symbol,
        span: Span,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> Option<LocalId> {
        if bindings.bound.iter().any(|(n, _)| *n == name) {
            self.report(
                Code::E1003,
                span,
                format!("`{name}` is bound twice in one pattern"),
                "A pattern binds each name once.",
                "rename one of them",
            );
            return None;
        }
        let shared = bindings.shared.iter().find(|(n, _)| *n == name);
        let local = match shared {
            Some(&(_, local)) => {
                let first = self.body.local(local);
                let (first_ty, first_mutable) = (first.ty, first.mutable);
                if !self.table.unify(first_ty, ty) || first_mutable != mutable {
                    self.report(
                        Code::E2046,
                        span,
                        format!("`{name}` differs between the alternatives"),
                        "Every alternative binds a name with one type and the same `var`.",
                        "bind it the same way in each",
                    );
                }
                local
            }
            None => self.local(name, ty, mutable, span),
        };
        bindings.bound.push((name, local));
        Some(local)
    }

    fn or_pattern(
        &mut self,
        or: &ast::OrPat,
        ty: Ty,
        mutable: bool,
        bindings: &mut Bindings,
    ) -> PatKind {
        let start = bindings.bound.len();
        let outer = bindings.shared.len();
        let mut first: Option<Vec<(Symbol, LocalId)>> = None;
        let mut alternatives = Vec::new();
        for alternative in or.alternatives() {
            bindings.bound.truncate(start);
            alternatives.push(self.sub_pattern(&alternative, ty, mutable, bindings));
            let names = bindings.bound[start..].to_vec();
            match &first {
                None => {
                    bindings.shared.extend(&names);
                    first = Some(names);
                }
                Some(first) => {
                    let has =
                        |list: &[(Symbol, LocalId)], name| list.iter().any(|(n, _)| *n == name);
                    let differs = first
                        .iter()
                        .map(|&(name, _)| (name, has(&names, name)))
                        .chain(names.iter().map(|&(name, _)| (name, has(first, name))))
                        .find(|&(_, both)| !both);
                    if let Some((name, _)) = differs {
                        let span = self.span(alternative.syntax());
                        self.report(
                            Code::E2046,
                            span,
                            format!("`{name}` is not bound by every alternative"),
                            "Every alternative binds the same names.",
                            "bind it in each or in none",
                        );
                    }
                }
            }
        }
        bindings.shared.truncate(outer);
        bindings.bound.truncate(start);
        bindings.bound.extend(first.into_iter().flatten());
        PatKind::Or(alternatives)
    }

    fn literal_pattern(&mut self, literal: &ast::LiteralPat, span: Span, ty: Ty) -> PatKind {
        let negative = literal.minus_token().is_some();
        let Some(written) = literal.literal() else {
            return PatKind::Error;
        };
        let Some(token) = first_token(written.syntax()) else {
            return PatKind::Error;
        };
        let text = token.text();
        if negative && token.kind() != SyntaxKind::INT && token.kind() != SyntaxKind::FLOAT {
            self.report(
                Code::E2049,
                span,
                "only numbers take a minus sign",
                "A pattern is written the way the value is built.",
                "remove the `-`",
            );
            return PatKind::Error;
        }
        let (found, kind) = match token.kind() {
            SyntaxKind::INT | SyntaxKind::CHAR => {
                let Some((bound, found)) = self.bound(&written, negative) else {
                    return PatKind::Error;
                };
                let kind = PatKind::Range {
                    low: Some(bound),
                    high: Some(bound),
                    inclusive: true,
                };
                (found, kind)
            }
            SyntaxKind::STRING => {
                let value = literals::string_value(token.kind(), text, &mut Vec::new());
                (Ty::String, PatKind::String(Arc::from(value)))
            }
            SyntaxKind::RAW_STRING => match literals::raw_string_value(text) {
                Some(value) => (Ty::String, PatKind::String(Arc::from(value))),
                None => return PatKind::Error,
            },
            SyntaxKind::KW_TRUE => (Ty::Bool, PatKind::Bool(true)),
            SyntaxKind::KW_FALSE => (Ty::Bool, PatKind::Bool(false)),
            // `null` is the `None` of an optional.
            SyntaxKind::KW_NULL if self.as_option(ty).is_some() => {
                let Some((def, variant)) = self.none_variant(ty) else {
                    return PatKind::Error;
                };
                return PatKind::Variant {
                    adt: def,
                    variant,
                    fields: Vec::new(),
                };
            }
            SyntaxKind::KW_NULL => (Ty::Null, PatKind::Null),
            SyntaxKind::FLOAT => {
                self.float_pattern(span);
                return PatKind::Error;
            }
            _ => {
                self.unsupported(span, "byte strings");
                return PatKind::Error;
            }
        };
        self.fitted(ty, found, kind, span)
    }

    fn float_pattern(&mut self, span: Span) {
        self.report(
            Code::E2047,
            span,
            "a float cannot be a pattern",
            "Floats are compared in a guard.",
            "bind the value and compare it with `if`",
        );
    }

    /// An integer or character in a pattern, and its type.
    fn bound(&mut self, literal: &ast::Literal, negative: bool) -> Option<(Bound, Ty)> {
        let token = first_token(literal.syntax())?;
        let text = token.text();
        let span = token_span(self.file, &token);
        let (magnitude, ty) = match token.kind() {
            SyntaxKind::CHAR => (u128::from(u32::from(literals::char_value(text)?)), Ty::Char),
            SyntaxKind::INT => {
                let suffix = literals::split_suffix(token.kind(), text).1;
                let ty = match IntTy::ALL.iter().find(|i| suffix_of(**i) == suffix) {
                    Some(&int) => Ty::Int(int),
                    None if suffix.is_empty() => self.table.fresh(VarKind::Int),
                    None => {
                        self.report(
                            Code::E2410,
                            span,
                            format!("unknown literal suffix `{suffix}`"),
                            "A suffix names a built-in number type.",
                            "remove the suffix",
                        );
                        return None;
                    }
                };
                let Some(value) = literals::int_value(text) else {
                    self.report(
                        Code::E2002,
                        span,
                        "this number does not fit any integer type",
                        "A literal fits its type.",
                        "use a smaller number",
                    );
                    return None;
                };
                (value, ty)
            }
            SyntaxKind::FLOAT => {
                self.float_pattern(span);
                return None;
            }
            _ => {
                self.not_ordered(span);
                return None;
            }
        };
        Some((
            Bound {
                negative,
                magnitude,
            },
            ty,
        ))
    }

    /// A constant at the end of a range, and its type.
    fn constant_bound(&mut self, node: &SyntaxNode) -> Option<(Bound, Ty)> {
        let span = self.span(node);
        let path = ast::PathPat::cast(node.clone())
            .and_then(|pattern| pattern.path())
            .or_else(|| ast::PathType::cast(node.clone()))?;
        let (def, written) = match self.pattern_path(&path)? {
            Named::Constant(def, written) => (def, written),
            Named::Variant(..) => {
                self.not_ordered(span);
                return None;
            }
        };
        let expected = self.table.fresh(VarKind::Any);
        match self.pattern_value(def, &written, span, expected)? {
            (ConstValue::Int(bits), ty @ Ty::Int(int)) => Some((integer_bound(int, bits), ty)),
            (ConstValue::Char(c), ty) => {
                let bound = Bound {
                    negative: false,
                    magnitude: u128::from(u32::from(c)),
                };
                Some((bound, ty))
            }
            _ => {
                self.not_ordered(span);
                None
            }
        }
    }

    fn not_ordered(&mut self, span: Span) {
        self.report(
            Code::E2049,
            span,
            "a range runs between integers or characters",
            "Only integers and characters are ordered in patterns.",
            "use an integer or a character",
        );
    }

    fn range_pattern(&mut self, range: &ast::RangePat, span: Span, ty: Ty) -> PatKind {
        let inclusive = has_token(range.syntax(), SyntaxKind::DOT2_EQ);
        // The sign of an upper bound follows the dots.
        let end_negative = range
            .syntax()
            .children_with_tokens()
            .filter_map(SyntaxElement::into_token)
            .any(|t| t.kind() == SyntaxKind::MINUS);
        let mut ok = true;
        let mut read = |this: &mut Self, node: Option<SyntaxNode>, negative: bool| {
            let node = node?;
            let (literal, negative) = match ast::LiteralPat::cast(node.clone()) {
                Some(pattern) => (pattern.literal(), pattern.minus_token().is_some()),
                None => (ast::Literal::cast(node.clone()), negative),
            };
            let bound = match literal {
                Some(literal) => this.bound(&literal, negative),
                None => this.constant_bound(&node),
            };
            ok &= bound.is_some_and(|(_, found)| this.pattern_type(ty, found, span));
            bound.map(|(bound, _)| bound)
        };
        let low = read(self, range.start(), false);
        let high = read(self, range.end(), end_negative);
        if !ok {
            return PatKind::Error;
        }
        if let (Some(low), Some(high)) = (low, high)
            && (below(high, low) || !inclusive && !below(low, high))
        {
            self.report(
                Code::E2049,
                span,
                "this range is empty",
                "A range pattern matches at least one value.",
                "put the smaller bound first",
            );
        }
        PatKind::Range {
            low,
            high,
            inclusive,
        }
    }
}

/// The pattern of one integer or character.
fn exactly(bound: Bound) -> PatKind {
    PatKind::Range {
        low: Some(bound),
        high: Some(bound),
        inclusive: true,
    }
}

/// The sign and magnitude of an integer held as the bits of its type.
fn integer_bound(int: IntTy, bits: u128) -> Bound {
    let shift = 128 - int.bits();
    let value = (bits << shift) as i128 >> shift;
    if int.signed() && value < 0 {
        Bound {
            negative: true,
            magnitude: value.unsigned_abs(),
        }
    } else {
        Bound {
            negative: false,
            magnitude: bits,
        }
    }
}

/// The literal suffix of an integer type.
fn suffix_of(int: IntTy) -> &'static str {
    match int {
        IntTy::I8 => "i8",
        IntTy::I16 => "i16",
        IntTy::I32 => "i32",
        IntTy::I64 => "i64",
        IntTy::I128 => "i128",
        IntTy::ISize => "isize",
        IntTy::U8 => "u8",
        IntTy::U16 => "u16",
        IntTy::U32 => "u32",
        IntTy::U64 => "u64",
        IntTy::U128 => "u128",
        IntTy::USize => "usize",
    }
}
