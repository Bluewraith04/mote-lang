//! The built-ins written `@name<Types>(args)`.

use std::sync::Arc;

use mote_base::{Arch, Code, Span, intern};
use mote_syntax::SyntaxKind;
use mote_syntax::ast::{self, AstNode};

use super::{Checker, Site, comptime::has_param};
use crate::body::{ExprId, ExprKind, Intrinsic};
use crate::collect::name_ref;
use crate::comptime::{ConstValue, embedded_file};
use crate::config::build_config;
use crate::generics::adt_instance;
use crate::lower::TypeScope;
use crate::ty::{IntTy, Ty, TyList};
use crate::when::cpu_name;

impl Checker<'_, '_> {
    pub(super) fn builtin_call(
        &mut self,
        call: &ast::BuiltinCall,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let Some((name, _)) = call.name().and_then(|n| name_ref(self.file, &n)) else {
            return self.poison(span);
        };
        let name = name.as_str();
        let (mut args, mut named) = (Vec::new(), false);
        if let Some(list) = call.args() {
            args.extend(list.args());
            named = list.named().next().is_some();
        }
        let types: Vec<ast::GenericArg> = call
            .generic_args()
            .map(|list| list.args().collect())
            .unwrap_or_default();
        if name == "construct" {
            let bound: Vec<ast::NamedArg> = call
                .args()
                .map(|list| list.named().collect())
                .unwrap_or_default();
            let arrow = |a: &ast::NamedArg| {
                let mut tokens = a.syntax().children_with_tokens();
                tokens.any(|e| e.kind() == SyntaxKind::FAT_ARROW)
            };
            let [binding] = bound.as_slice() else {
                self.construct_arguments("`@construct` takes one `name => value`", span);
                return self.poison(span);
            };
            if types.len() != 1 || args.len() > 1 || !arrow(binding) {
                self.construct_arguments("wrong arguments to `@construct`", span);
                return self.poison(span);
            }
            return self.construct_each(&types[0], args.first(), binding, span, expected);
        }
        let (type_count, value_count) = match name {
            "size_of" | "align_of" | "has_padding" | "has_indirections" | "type_name" => (1, 0),
            "type_info" | "fields" | "variants" => (1, 0),
            "field" => (0, 2),
            "variant_payload" => (0, 2),
            "variant_index" => (0, 1),
            "variant_field" => (0, 3),
            "offset_of" => (1, 1),
            "implements" => (2, 0),
            "compile_error" | "compile_warn" | "feature" | "embed_file" | "embed_str" => (0, 1),
            "compile_assert" => (0, 2),
            "target" | "location" | "in_comptime" => (0, 0),
            "package" => {
                self.unsupported(span, "`@package`, which reads a package manifest");
                return self.poison(span);
            }
            "caller_location" => {
                self.unsupported(span, "`@caller_location`");
                return self.poison(span);
            }
            _ => {
                self.report(
                    Code::E1001,
                    span,
                    format!("cannot find the built-in `@{name}`"),
                    "A built-in is one of a fixed set.",
                    "remove the `@`",
                );
                return self.poison(span);
            }
        };
        if types.len() != type_count || args.len() != value_count || named {
            self.report(
                Code::E2021,
                span,
                format!("`@{name}` takes {type_count} type arguments and {value_count} values"),
                "A built-in takes the arguments it is declared with.",
                "write the arguments of the built-in",
            );
            return self.poison(span);
        }
        match name {
            "size_of" => self.query(Intrinsic::SizeOf, &types, Ty::Int(IntTy::USize), span),
            "align_of" => self.query(Intrinsic::AlignOf, &types, Ty::Int(IntTy::USize), span),
            "has_padding" => self.query(Intrinsic::HasPadding, &types, Ty::Bool, span),
            "has_indirections" => self.query(Intrinsic::HasIndirections, &types, Ty::Bool, span),
            "type_name" => self.query(Intrinsic::TypeName, &types, Ty::StrSlice, span),
            "offset_of" => self.offset_of(&types[0], &args[0], span),
            "type_info" | "fields" | "variants" => self.reflect_type(name, &types[0], span),
            "field" => self.field_named(&args[0], &args[1], span),
            "variant_payload" => self.variant_payload(&args[0], &args[1], span),
            "variant_index" => self.variant_index(&args[0], span),
            "variant_field" => self.variant_field(&args[0], &args[1], &args[2], span),
            "implements" => self.implements_query(&types, span),
            "compile_error" => {
                if let Some(message) = self.comptime_string(&args[0]) {
                    self.report(
                        Code::E6060,
                        span,
                        message.to_string(),
                        "`@compile_error` stops the build where it is reached.",
                        "compile a configuration that does not reach it",
                    );
                }
                self.push(Ty::Never, span, ExprKind::Error)
            }
            "compile_warn" => {
                if let Some(message) = self.comptime_string(&args[0]) {
                    self.warn(
                        Code::W6001,
                        span,
                        message.to_string(),
                        "`@compile_warn` warns where it is reached.",
                        "compile a configuration that does not reach it",
                    );
                }
                self.unit(span)
            }
            "compile_assert" => self.compile_assert(&args[0], &args[1], span),
            "feature" => {
                if let Some(feature) = self.comptime_string(&args[0]) {
                    // No package declares a feature.
                    self.report(
                        Code::E6070,
                        span,
                        format!("`{feature}` is not a feature of this package"),
                        "A feature is declared in the manifest of its package.",
                        "remove the condition",
                    );
                }
                self.poison(span)
            }
            "target" => self.target_info(span),
            "location" => self.intrinsic(Intrinsic::Location, Vec::new(), self.location_ty(), span),
            "in_comptime" => self.intrinsic(Intrinsic::InComptime, Vec::new(), Ty::Bool, span),
            "embed_file" | "embed_str" => self.embed(name == "embed_str", &args[0], span),
            _ => mote_base::ice!("a built-in without a meaning: {name} {expected:?}"),
        }
    }

    pub(super) fn unit(&mut self, span: Span) -> ExprId {
        let kind = ExprKind::Block {
            stmts: Vec::new(),
            tail: None,
        };
        self.push(Ty::Null, span, kind)
    }

    pub(super) fn intrinsic(
        &mut self,
        which: Intrinsic,
        types: Vec<Ty>,
        ty: Ty,
        span: Span,
    ) -> ExprId {
        let types = TyList::new(&types);
        self.push(ty, span, ExprKind::Intrinsic { which, types })
    }

    /// The type argument of a query. Outside what an instance selects it
    /// names no parameter.
    pub(super) fn queried(&mut self, written: &ast::GenericArg, span: Span) -> Ty {
        let ty = match written.ty() {
            None if let Some(ty) = self.type_argument_value(written) => ty,
            Some(written) => self.lower_type(&written),
            None => Ty::Error,
        };
        if has_param(ty) && self.instance.is_none() && self.conditions == 0 {
            self.report(
                Code::E6050,
                span,
                "a type parameter has no layout or members in the generic body",
                "A query of a type parameter is made in a `comptime if` or a `comptime for`.",
                "move the query into a `comptime if`",
            );
            return Ty::Error;
        }
        ty
    }

    fn query(&mut self, which: Intrinsic, types: &[ast::GenericArg], ty: Ty, span: Span) -> ExprId {
        let of = self.queried(&types[0], span);
        if of == Ty::Error {
            return self.poison(span);
        }
        self.intrinsic(which, vec![of], ty, span)
    }

    fn offset_of(&mut self, of: &ast::GenericArg, field: &ast::Expr, span: Span) -> ExprId {
        let of = self.queried(of, span);
        let Some(field) = self.comptime_string(field) else {
            return self.poison(span);
        };
        let adt = match of {
            Ty::Adt(def, args) => adt_instance(self.cx, (def, args)),
            Ty::Error => return self.poison(span),
            _ => None,
        };
        let Some(adt) = adt.filter(|adt| !adt.is_enum) else {
            let name = self.name_of_ty(of);
            self.report(
                Code::E6051,
                span,
                format!("`{name}` has no fields"),
                "`@offset_of` names a field of a struct or a tuple.",
                "name a struct",
            );
            return self.poison(span);
        };
        let wanted = intern(&field);
        let fields = &adt.variants[0].fields;
        let Some(at) = fields.iter().position(|f| f.name == wanted) else {
            let name = self.name_of_ty(of);
            self.report(
                Code::E6052,
                span,
                format!("`{name}` has no field `{field}`"),
                "`@offset_of` names a field of the type.",
                "name a field of the type",
            );
            return self.poison(span);
        };
        self.intrinsic(
            Intrinsic::OffsetOf(at as u32),
            vec![of],
            Ty::Int(IntTy::USize),
            span,
        )
    }

    fn implements_query(&mut self, types: &[ast::GenericArg], span: Span) -> ExprId {
        let of = self.queried(&types[0], span);
        let Some(ast::Type::PathType(written)) = types[1].ty() else {
            self.unsupported(span, "a trait written this way");
            return self.poison(span);
        };
        let found = TypeScope {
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
        .trait_ref(of, &written);
        let Some(found) = found.filter(|_| of != Ty::Error) else {
            return self.poison(span);
        };
        let args = found.args.as_slice().to_vec();
        self.intrinsic(Intrinsic::Implements(found.trait_), args, Ty::Bool, span)
    }

    /// The string a compile time argument stands for.
    pub(super) fn comptime_string(&mut self, written: &ast::Expr) -> Option<Arc<str>> {
        let at = self.span(written.syntax());
        let (mut value, outer) = self.computed_argument(written, Ty::StrSlice);
        if self.table.default_of(self.ty_of(value)) == Ty::String {
            value = self.coerce(value, Ty::StrSlice, Site::Borrow);
        }
        if self.ty_of(value) != Ty::StrSlice {
            if self.ty_of(value) != Ty::Error {
                self.report(
                    Code::E6054,
                    at,
                    "a string known at compile time is required",
                    "A built-in reads its names and messages while compiling.",
                    "write a string literal or a compile time `StrSlice`",
                );
            }
            return None;
        }
        match self.evaluate_now(value, outer, at)? {
            ConstValue::Str(text) => Some(text),
            _ => None,
        }
    }

    /// An argument that compile time runs, and the locals before it.
    pub(super) fn computed_argument(&mut self, written: &ast::Expr, ty: Ty) -> (ExprId, u32) {
        let outer = self.body.locals.len() as u32;
        let first = self.body.exprs.len() as ExprId;
        self.stage();
        let value = self.expr(written, Some(ty));
        self.stages.pop();
        self.body
            .staged
            .push((first, self.body.exprs.len() as ExprId));
        (value, outer)
    }

    fn compile_assert(&mut self, condition: &ast::Expr, message: &ast::Expr, span: Span) -> ExprId {
        let first = self.body.exprs.len();
        let at = self.span(condition.syntax());
        self.conditions += 1;
        let (value, outer) = self.computed_argument(condition, Ty::Bool);
        let value = self.coerce(value, Ty::Bool, Site::Plain);
        self.conditions -= 1;
        if self.left_to_instances(first) {
            return self.unit(span);
        }
        let holds = self.evaluate_now(value, outer, at);
        let message = self.comptime_string(message);
        if let (Some(ConstValue::Bool(false)), Some(message)) = (holds, message) {
            self.report(
                Code::E6061,
                span,
                message.to_string(),
                "`@compile_assert` stops the build when its condition is false.",
                "compile a configuration for which the condition holds",
            );
        }
        self.unit(span)
    }

    /// The struct or enum of `std` called `name`.
    pub(super) fn std_type(&self, module: &str, name: &str) -> Ty {
        match self.map.std_item(module, name) {
            Some(def) => Ty::adt(def),
            None => mote_base::ice!("`std.{module}.{name}` is missing"),
        }
    }

    fn location_ty(&self) -> Ty {
        self.std_type("location", "Location")
    }

    fn target_info(&mut self, span: Span) -> ExprId {
        let target = build_config(self.cx).target;
        let spec = target.spec();
        let text = |t: &str| ConstValue::Str(Arc::from(t));
        let unit = |variant: u32| ConstValue::Variant(variant, Vec::new());
        let features = spec.features().join(" ");
        let value = ConstValue::Struct(vec![
            unit(spec.os as u32),
            unit(spec.arch as u32),
            unit(spec.abi as u32),
            ConstValue::Int(u128::from(spec.pointer_width)),
            // Every supported target is little endian.
            unit(0),
            text(cpu_name(target)),
            ConstValue::Struct(vec![text(&features)]),
        ]);
        debug_assert!(spec.arch != Arch::Wasm32 || spec.pointer_width == 32);
        let ty = self.std_type("target", "TargetInfo");
        self.push(ty, span, ExprKind::Const(value))
    }

    fn embed(&mut self, as_text: bool, path: &ast::Expr, span: Span) -> ExprId {
        // The driver reads the files that are named before anything is checked.
        if !matches!(path, ast::Expr::Literal(_)) {
            let at = self.span(path.syntax());
            self.report(
                Code::E6054,
                at,
                "an embedded file is named by a string literal",
                "The files of a build are known before it is checked.",
                "write the path as a string",
            );
            return self.poison(span);
        }
        let Some(path) = self.comptime_string(path) else {
            return self.poison(span);
        };
        let inside = !path.starts_with('/')
            && !path.contains(['\\', ':'])
            && path.split('/').all(|part| part != "..");
        let found = inside.then(|| embedded_file(self.cx, &path)).flatten();
        let Some(bytes) = found else {
            self.report(
                Code::E6071,
                span,
                format!("`{path}` is not a file of this package"),
                "An embedded file is named by a path from the package root, \
                 written with `/`.",
                "name a file inside the package",
            );
            return self.poison(span);
        };
        if bytes.len() as u64 > self.cx.limits().comptime_memory {
            self.report(
                Code::E6006,
                span,
                format!("`{path}` is larger than an embedded file may be"),
                "An embedded file is bounded by the compile time memory limit.",
                "embed a smaller file",
            );
            return self.poison(span);
        }
        if as_text {
            let Ok(text) = std::str::from_utf8(&bytes) else {
                self.report(
                    Code::E6072,
                    span,
                    format!("`{path}` is not valid UTF-8"),
                    "`@embed_str` reads text.",
                    "use `@embed_file`",
                );
                return self.poison(span);
            };
            let value = ConstValue::Str(Arc::from(text));
            return self.push(Ty::StrSlice, span, ExprKind::Const(value));
        }
        let values = bytes.iter().map(|&b| ConstValue::Int(b.into())).collect();
        let Some(slice) = self.map.std_item("list", "Slice") else {
            mote_base::ice!("`std.list.Slice` is missing");
        };
        let ty = Ty::Adt(slice, TyList::new(&[Ty::Int(IntTy::U8)]));
        self.push(ty, span, ExprKind::Const(ConstValue::List(values)))
    }
}
