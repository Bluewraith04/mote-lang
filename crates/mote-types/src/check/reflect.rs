//! The built-ins that reflect on types, and `Type` values as type arguments.

use mote_base::{Code, Span, intern};
use mote_syntax::SyntaxKind;
use mote_syntax::ast::{self, AstNode};

use super::{Checker, Entry, Site, comptime::has_param};
use crate::body::{Arm, ExprId, ExprKind, Intrinsic, PatKind};
use crate::collect::name_ref;
use crate::comptime::ConstValue;
use crate::generics::adt_instance;
use crate::sig::{AdtSig, VariantSig};
use crate::ty::{DefId, Ty, TyList};

/// A type a built-in was given.
struct Reflected {
    ty: Ty,
    def: DefId,
    adt: std::sync::Arc<AdtSig>,
}

impl Checker<'_, '_> {
    /// `@type_info<T>()`, `@fields<T>()` and `@variants<T>()`.
    pub(super) fn reflect_type(
        &mut self,
        name: &str,
        written: &ast::GenericArg,
        span: Span,
    ) -> ExprId {
        let of = self.queried(written, span);
        if of == Ty::Error {
            return self.poison(span);
        }
        let (which, result) = match name {
            "type_info" => (Intrinsic::TypeInfo, self.std_type("reflect", "TypeInfo")),
            "fields" => (Intrinsic::Fields, self.listed_of("FieldInfo")),
            _ => (Intrinsic::Variants, self.listed_of("VariantInfo")),
        };
        if !has_param(of) && which != Intrinsic::TypeInfo {
            let is_enum = match of {
                Ty::Adt(def, args) => adt_instance(self.cx, (def, args)).map(|a| a.is_enum),
                _ => None,
            };
            if is_enum != Some(which == Intrinsic::Variants) {
                let needed = if which == Intrinsic::Variants {
                    "an enum"
                } else {
                    "a struct or tuple"
                };
                self.wrong_kind(name, of, needed, span);
                return self.poison(span);
            }
        }
        self.intrinsic(which, vec![of], result, span)
    }

    fn listed_of(&self, element: &str) -> Ty {
        let Some(slice) = self.map.std_item("list", "Slice") else {
            mote_base::ice!("`std.list.Slice` is missing");
        };
        let element = self.std_type("reflect", element);
        Ty::Adt(slice, TyList::new(&[element]))
    }

    fn wrong_kind(&mut self, builtin: &str, of: Ty, needed: &str, span: Span) {
        let name = self.name_of_ty(of);
        self.report(
            Code::E6051,
            span,
            format!("`@{builtin}` needs {needed}, and `{name}` is not one"),
            "A reflection built-in is made for one kind of type.",
            "give it a type of that kind",
        );
    }

    fn unknown_member(&mut self, of: Ty, what: &str, name: &str, span: Span) {
        let owner = self.name_of_ty(of);
        self.report(
            Code::E6052,
            span,
            format!("`{owner}` has no {what} `{name}`"),
            "A reflection built-in names a member of the type.",
            format!("name a {what} of the type"),
        );
    }

    /// The value of a built-in's argument, its type known.
    fn reflected_value(&mut self, written: &ast::Expr) -> Option<(ExprId, Ty)> {
        let value = self.expr(written, None);
        self.select();
        let ty = self.table.default_of(self.ty_of(value));
        (ty != Ty::Error).then_some((value, ty))
    }

    /// `@field(value, name)`.
    pub(super) fn field_named(
        &mut self,
        value: &ast::Expr,
        name: &ast::Expr,
        span: Span,
    ) -> ExprId {
        let Some((base, of)) = self.reflected_value(value) else {
            return self.poison(span);
        };
        let at = self.span(name.syntax());
        let Some(wanted) = self.comptime_string(name) else {
            return self.poison(span);
        };
        let adt = match of {
            Ty::Adt(def, args) => adt_instance(self.cx, (def, args)),
            _ => None,
        };
        let Some(adt) = adt.filter(|a| !a.is_enum) else {
            self.wrong_kind("field", of, "a struct or tuple", span);
            return self.poison(span);
        };
        let symbol = intern(&wanted);
        if !adt.variants[0].fields.iter().any(|f| f.name == symbol) {
            self.unknown_member(of, "field", &wanted, at);
            return self.poison(span);
        }
        let indexed = wanted.bytes().all(|b| b.is_ascii_digit());
        self.field_of(base, symbol, at, indexed, span)
    }

    /// The enum of a value or type a variant built-in was given.
    fn reflected_enum(&mut self, builtin: &str, ty: Ty, span: Span) -> Option<Reflected> {
        if let Ty::Adt(def, args) = ty
            && let Some(adt) = adt_instance(self.cx, (def, args)).filter(|a| a.is_enum)
        {
            return Some(Reflected { ty, def, adt });
        }
        self.wrong_kind(builtin, ty, "an enum", span);
        None
    }

    /// The variant an argument names, by name or by position.
    fn variant_argument(&mut self, written: &ast::Expr, of: &Reflected) -> Option<u32> {
        let at = self.span(written.syntax());
        let (mut value, outer) = self.computed_argument(written, Ty::StrSlice);
        let ty = self.table.default_of(self.ty_of(value));
        if ty == Ty::String {
            value = self.coerce(value, Ty::StrSlice, Site::Borrow);
        } else if !matches!(ty, Ty::StrSlice | Ty::Int(_)) {
            if ty != Ty::Error {
                self.report(
                    Code::E6054,
                    at,
                    "a variant is named by a string or a position known at compile time",
                    "A built-in reads its names while compiling.",
                    "write the name of the variant",
                );
            }
            return None;
        }
        let found = match self.evaluate_now(value, outer, at)? {
            ConstValue::Str(name) => {
                let wanted = intern(&name);
                let found = of.adt.variants.iter().position(|v| v.name == wanted);
                if found.is_none() {
                    self.unknown_member(of.ty, "variant", &name, at);
                }
                found
            }
            ConstValue::Int(position) => {
                let found = usize::try_from(position)
                    .ok()
                    .filter(|&p| p < of.adt.variants.len());
                if found.is_none() {
                    self.unknown_member(of.ty, "variant", &position.to_string(), at);
                }
                found
            }
            _ => None,
        };
        found.map(|at| at as u32)
    }

    /// A pattern of the variant `at`, with `fields` for its payload.
    fn whole_variant(&mut self, of: &Reflected, at: u32, fields: Vec<u32>, span: Span) -> u32 {
        let kind = PatKind::Variant {
            adt: of.def,
            variant: at,
            fields,
        };
        self.pat_id(of.ty, span, kind)
    }

    fn ignored(&mut self, variant: &VariantSig, span: Span) -> Vec<u32> {
        let fields = variant.fields.iter();
        fields
            .map(|f| self.pat_id(f.ty, span, PatKind::Wild))
            .collect()
    }

    fn matched_arms(&mut self, scrutinee: ExprId, arms: Vec<Arm>, ty: Ty, span: Span) -> ExprId {
        let kind = ExprKind::Match {
            scrutinee,
            in_place: false,
            arms,
        };
        self.push(ty, span, kind)
    }

    /// `@variant_index(value)`.
    pub(super) fn variant_index(&mut self, value: &ast::Expr, span: Span) -> ExprId {
        let Some((scrutinee, ty)) = self.reflected_value(value) else {
            return self.poison(span);
        };
        let Some(of) = self.reflected_enum("variant_index", ty, span) else {
            return self.poison(span);
        };
        let mut arms = Vec::new();
        for (at, variant) in of.adt.variants.iter().enumerate() {
            let fields = self.ignored(variant, span);
            let pat = self.whole_variant(&of, at as u32, fields, span);
            let kind = ExprKind::Const(ConstValue::Int(at as u128));
            let body = self.push(Ty::INT, span, kind);
            arms.push(Arm {
                pat,
                guard: None,
                body,
            });
        }
        self.matched_arms(scrutinee, arms, Ty::INT, span)
    }

    /// `@variant_payload(value, variant)`: the payload as a tuple, `null` for a
    /// value of another variant.
    pub(super) fn variant_payload(
        &mut self,
        value: &ast::Expr,
        variant: &ast::Expr,
        span: Span,
    ) -> ExprId {
        let Some((scrutinee, ty)) = self.reflected_value(value) else {
            return self.poison(span);
        };
        let Some(of) = self.reflected_enum("variant_payload", ty, span) else {
            return self.poison(span);
        };
        let Some(at) = self.variant_argument(variant, &of) else {
            return self.poison(span);
        };
        let types: Vec<Ty> = of.adt.variants[at as usize]
            .fields
            .iter()
            .map(|f| f.ty)
            .collect();
        let tuple = match types.len() {
            0 => None,
            count => match self.map.tuple_def(count) {
                Some(def) => Some(def),
                None => {
                    self.unsupported(span, "a payload of this many fields as a tuple");
                    return self.poison(span);
                }
            },
        };
        let payload = tuple.map_or(Ty::Null, |def| Self::adt_type(def, &types));
        let result = self.option_of(payload);
        let (mut bound, mut read) = (Vec::new(), Vec::new());
        for (position, &ty) in types.iter().enumerate() {
            let local = self.local(intern("payload"), ty, false, span);
            bound.push(self.pat_id(ty, span, PatKind::Binding { local, sub: None }));
            let value = self.push(ty, span, ExprKind::Local(local));
            read.push((position as u32, value));
        }
        let inner = match tuple {
            Some(adt) => {
                let kind = ExprKind::Construct {
                    adt,
                    variant: 0,
                    fields: read,
                    base: None,
                };
                self.push(payload, span, kind)
            }
            None => self.unit(span),
        };
        let pat = self.whole_variant(&of, at, bound, span);
        let body = self.some(inner, result, span);
        let mut arms = vec![Arm {
            pat,
            guard: None,
            body,
        }];
        if of.adt.variants.len() > 1 {
            let pat = self.pat_id(of.ty, span, PatKind::Wild);
            let body = self.none(result, span);
            arms.push(Arm {
                pat,
                guard: None,
                body,
            });
        }
        self.matched_arms(scrutinee, arms, result, span)
    }

    /// Whether `id` is a variable or a part of one.
    fn is_held(&self, id: ExprId) -> bool {
        match self.body.exprs[id as usize].kind {
            ExprKind::Local(_) | ExprKind::Deref(_) => true,
            ExprKind::Field { base, .. }
            | ExprKind::Payload { base, .. }
            | ExprKind::Index { base, .. } => self.is_held(base),
            _ => false,
        }
    }

    /// `@variant_field(value, variant, index)`: a place in the payload.
    pub(super) fn variant_field(
        &mut self,
        value: &ast::Expr,
        variant: &ast::Expr,
        index: &ast::Expr,
        span: Span,
    ) -> ExprId {
        let Some((base, ty)) = self.reflected_value(value) else {
            return self.poison(span);
        };
        let Some(of) = self.reflected_enum("variant_field", ty, span) else {
            return self.poison(span);
        };
        if !self.is_held(base) {
            let at = self.span(value.syntax());
            self.report(
                Code::E6051,
                at,
                "`@variant_field` needs a value that a variable holds",
                "The field is a place in that value, which a temporary does not keep.",
                "bind the value to a `let` first",
            );
            return self.poison(span);
        }
        let Some(at) = self.variant_argument(variant, &of) else {
            return self.poison(span);
        };
        let written = self.span(index.syntax());
        let (value, outer) = self.computed_argument(index, Ty::INT);
        let value = self.coerce(value, Ty::INT, Site::Plain);
        let Some(ConstValue::Int(position)) = self.evaluate_now(value, outer, written) else {
            return self.poison(span);
        };
        let fields = &of.adt.variants[at as usize].fields;
        let found = usize::try_from(position).ok().filter(|&p| p < fields.len());
        let Some(field) = found else {
            self.unknown_member(of.ty, "payload field", &position.to_string(), written);
            return self.poison(span);
        };
        let result = fields[field].ty;
        let kind = ExprKind::Payload {
            base,
            variant: at,
            field: field as u32,
        };
        self.push(result, span, kind)
    }

    /// `@construct<T>(f => expr)` and `@construct<T>(variant, f => expr)`: a
    /// literal with `expr` checked once for each field.
    pub(super) fn construct_each(
        &mut self,
        written: &ast::GenericArg,
        variant: Option<&ast::Expr>,
        binding: &ast::NamedArg,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let ty = self.queried(written, span);
        let ty = self.replaced(ty);
        if ty == Ty::Error {
            return self.poison(span);
        }
        if has_param(ty) && self.instance.is_none() {
            self.body.dependent = true;
            return self.poison(span);
        }
        self.hint(ty, expected);
        let found = match ty {
            Ty::Adt(def, args) => adt_instance(self.cx, (def, args)).map(|adt| (def, adt)),
            _ => None,
        };
        let Some((def, adt)) = found else {
            self.wrong_kind("construct", ty, "a struct, class, tuple or enum", span);
            return self.poison(span);
        };
        let at = match (adt.is_enum, variant) {
            (false, None) => 0,
            (true, Some(variant)) => {
                let of = Reflected { ty, def, adt };
                let Some(at) = self.variant_argument(variant, &of) else {
                    return self.poison(span);
                };
                return self.constructed(of, at, binding, span);
            }
            (is_enum, _) => {
                let message = if is_enum {
                    "`@construct` of an enum names a variant"
                } else {
                    "`@construct` of a struct takes no variant"
                };
                self.construct_arguments(message, span);
                return self.poison(span);
            }
        };
        self.constructed(Reflected { ty, def, adt }, at, binding, span)
    }

    /// E6053.
    pub(super) fn construct_arguments(&mut self, message: &str, span: Span) {
        self.report(
            Code::E6053,
            span,
            message.to_string(),
            "`@construct` takes a variant, for an enum, and then `name => value`.",
            "write `@construct<T>(f => value)` or `@construct<T>(variant, f => value)`",
        );
    }

    /// The literal of the variant `at`, with one copy of the bound value for
    /// each field.
    fn constructed(
        &mut self,
        of: Reflected,
        at: u32,
        binding: &ast::NamedArg,
        span: Span,
    ) -> ExprId {
        let declared = of.adt.variants[at as usize].clone();
        self.check_literal_visibility(of.def, &declared, span);
        let name = binding.name().and_then(|n| name_ref(self.file, &n));
        let (Some((name, _)), Some(written)) = (name, binding.value()) else {
            return self.poison(span);
        };
        let Some(infos) = self.field_infos(&of, at, span) else {
            return self.poison(span);
        };
        // A hidden field has no `FieldInfo`, and was reported above.
        if infos.len() != declared.fields.len() {
            return self.poison(span);
        }
        let info = self.std_type("reflect", "FieldInfo");
        let scope = self.scope.len();
        let mut fields = Vec::new();
        for (position, (value, field)) in infos.into_iter().zip(&declared.fields).enumerate() {
            self.cx.check_cancelled();
            self.constants.push((value, info));
            self.scope
                .push((name, Entry::Constant(self.constants.len() - 1)));
            let reported = self.diags.len();
            let value = self.expr(&written, Some(field.ty));
            let value = self.coerce(value, field.ty, Site::Plain);
            self.scope.truncate(scope);
            fields.push((position as u32, value));
            // The other copies would report the same errors.
            if self.diags.len() > reported {
                break;
            }
        }
        let kind = ExprKind::Construct {
            adt: of.def,
            variant: at,
            fields,
            base: None,
        };
        self.push(of.ty, span, kind)
    }

    /// The `FieldInfo` of each visible field of a variant.
    fn field_infos(&mut self, of: &Reflected, at: u32, span: Span) -> Option<Vec<ConstValue>> {
        let (which, element) = if of.adt.is_enum {
            (Intrinsic::Variants, "VariantInfo")
        } else {
            (Intrinsic::Fields, "FieldInfo")
        };
        let outer = self.body.locals.len() as u32;
        let first = self.body.exprs.len() as ExprId;
        let result = self.listed_of(element);
        let list = self.intrinsic(which, vec![of.ty], result, span);
        self.body
            .staged
            .push((first, self.body.exprs.len() as ExprId));
        let ConstValue::List(mut found) = self.evaluate_now(list, outer, span)? else {
            return None;
        };
        if !of.adt.is_enum {
            return Some(found);
        }
        // `VariantInfo.fields` is its fourth field.
        match found.swap_remove(at as usize) {
            ConstValue::Struct(mut parts) => match parts.swap_remove(3) {
                ConstValue::List(fields) => Some(fields),
                _ => None,
            },
            _ => None,
        }
    }

    /// The type a `{ .. }` argument holds as a `Type` value; `None` for a const
    /// argument.
    pub(super) fn type_argument_value(&mut self, written: &ast::GenericArg) -> Option<Ty> {
        if written.ty().is_some() {
            return None;
        }
        let block = written.value()?.block()?;
        let nodes = || block.syntax().descendants();
        let bound = nodes().filter_map(ast::PathExpr::cast).any(|path| {
            let name = path.segment().and_then(|s| s.name());
            let name = name.and_then(|n| crate::collect::name_ref(self.file, &n));
            name.is_some_and(|(name, _)| {
                let found = self.scope.iter().rfind(|(n, _)| *n == name);
                matches!(found, Some((_, Entry::Constant(_))))
            })
        });
        if !bound && !nodes().any(|n| n.kind() == SyntaxKind::BUILTIN_CALL) {
            return None;
        }
        let expr = ast::Expr::Block(block);
        let span = self.span(expr.syntax());
        let wanted = self.std_type("reflect", "Type");
        let (value, outer) = self.computed_argument(&expr, wanted);
        let found = self.table.default_of(self.ty_of(value));
        if found == wanted {
            return Some(match self.evaluate_now(value, outer, span) {
                Some(ConstValue::Type(ty)) => ty,
                _ => Ty::Error,
            });
        }
        if !bound {
            return None;
        }
        if found != Ty::Error {
            self.report(
                Code::E6030,
                span,
                "a type argument in braces is a `Type`",
                "`{ .. }` in place of a type gives a `Type` known at compile time.",
                "write an expression of type `Type`",
            );
        }
        Some(Ty::Error)
    }
}
