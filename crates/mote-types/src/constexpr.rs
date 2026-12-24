//! Constant expressions written where a type is: array lengths and the
//! arguments of const parameters.

use std::sync::Arc;

use mote_base::{Code, Diag, Severity, Span};
use mote_syntax::ast::{self, AstNode};
use mote_syntax::{SyntaxKind, literals};

use crate::body::BinaryOp;
use crate::check::check_constant;
use crate::check::ops::{binary_op, operator};
use crate::comptime::{ConstValue, Request, const_value, declared_at, evaluate, replay};
use crate::constcode::{ConstCode, bits};
use crate::defs::Entity;
use crate::generics::GenericParam;
use crate::lower::TypeScope;
use crate::report::{error, first_token, node_span, unsupported};
use crate::sig::item_signature;
use crate::traits::segment_name;
use crate::ty::DefKind;
use crate::ty::{ConstOp, ConstType, DefId, IntTy, Ty, TyList};
use crate::typecheck::instantiate;

/// Whether a generic argument is a constant and not a type.
pub(crate) fn is_constant(params: &[GenericParam], arg: Ty) -> bool {
    match arg {
        Ty::Len(..) | Ty::Expr(..) | Ty::Code(..) => true,
        Ty::Param(at) => params
            .get(at as usize)
            .is_some_and(|p| p.constant.is_some()),
        _ => false,
    }
}

/// The argument as its parameter takes it, or why the parameter does not.
/// `scope` holds the parameters the argument may name.
pub(crate) fn fit(
    wanted: &GenericParam,
    scope: &[GenericParam],
    arg: Ty,
    span: Span,
) -> Result<Ty, Box<Diag>> {
    if arg == Ty::Error || matches!(arg, Ty::Var(_)) {
        return Ok(arg);
    }
    if is_constant(scope, arg) != wanted.constant.is_some() {
        let (kind, help) = match wanted.constant {
            Some(_) => ("a type is given for a const parameter", "write a constant"),
            None => ("a value is given for a type parameter", "write a type"),
        };
        return Err(Box::new(error(
            Code::E3005,
            span,
            kind,
            "A const parameter takes a constant and a type parameter takes a type.",
            help,
        )));
    }
    let Some(ty) = wanted.constant.filter(|&t| t != Ty::Error) else {
        return Ok(arg);
    };
    let given = match arg {
        // A literal takes the type of the parameter.
        Ty::Len(value, ConstType::Literal { negated }) => {
            let Ty::Int(int) = ty else {
                return Err(Box::new(mistyped(ty, Ty::INT, span)));
            };
            let magnitude = if negated { value.wrapping_neg() } else { value };
            if !int.holds(u128::from(magnitude), negated) {
                return Err(Box::new(error(
                    Code::E2054,
                    span,
                    "this is not a value the constant can have",
                    "A constant argument is within its type and within 64 bits.",
                    "write a value the parameter's type holds",
                )));
            }
            let mask = u64::MAX >> (64 - int.bits().min(64));
            return Ok(Ty::Len(value & mask, ConstType::Int(int)));
        }
        Ty::Len(_, of) => of.ty(),
        Ty::Param(at) => scope.get(at as usize).and_then(|p| p.constant),
        Ty::Expr(op, _) => Some(Ty::Int(op.int)),
        Ty::Code(code, _) => Some(code.ty()),
        _ => None,
    };
    match given {
        Some(given) if given != ty && given != Ty::Error => {
            Err(Box::new(mistyped(ty, given, span)))
        }
        _ => Ok(arg),
    }
}

fn mistyped(wanted: Ty, given: Ty, span: Span) -> Diag {
    let name = |ty: Ty| ty.builtin_name().unwrap_or("?");
    error(
        Code::E2001,
        span,
        format!(
            "mismatched types: expected `{}`, found `{}`",
            name(wanted),
            name(given)
        ),
        "A constant argument has the type its parameter declares.",
        "write a constant of that type",
    )
}

/// Whether an expression is made of integer literals alone.
fn only_literals(expr: &ast::Expr) -> bool {
    expr.syntax()
        .descendants()
        .filter_map(ast::Expr::cast)
        .all(|e| {
            matches!(
                e,
                ast::Expr::Literal(_)
                    | ast::Expr::BinaryExpr(_)
                    | ast::Expr::ParenExpr(_)
                    | ast::Expr::PrefixExpr(_)
                    | ast::Expr::Block(_)
            )
        })
}

impl TypeScope<'_, '_> {
    /// The constant a written expression stands for, with its type. `wanted`
    /// is the type of a literal that nothing else decides.
    pub(crate) fn constant_expr(&mut self, expr: &ast::Expr, wanted: Option<Ty>) -> (Ty, Ty) {
        let span = node_span(self.file, expr.syntax());
        let found = match expr {
            ast::Expr::Literal(literal) => self.constant_literal(literal, wanted, false),
            ast::Expr::PrefixExpr(prefix) => {
                let negated = first_token(prefix.syntax()).is_some_and(|t| t.text() == "-");
                match prefix.operand() {
                    Some(ast::Expr::Literal(literal)) if negated => {
                        self.constant_literal(&literal, wanted, true)
                    }
                    _ => None,
                }
            }
            ast::Expr::ParenExpr(paren) => paren
                .inner()
                .map(|inner| self.constant_expr(&inner, wanted)),
            ast::Expr::Block(block) => {
                let mut statements = block.statements();
                match (statements.next(), statements.next()) {
                    (Some(ast::Stmt::ExprStmt(only)), None) => {
                        only.expr().map(|e| self.constant_expr(&e, wanted))
                    }
                    _ => None,
                }
            }
            ast::Expr::PathExpr(path) => self.constant_path(path),
            ast::Expr::BinaryExpr(binary) => self.constant_binary(binary, wanted),
            _ => None,
        };
        found.unwrap_or_else(|| self.constant_code(expr, wanted, span))
    }

    /// An expression that has to be run: now if it names no parameter, else
    /// once per instance.
    fn constant_code(&mut self, expr: &ast::Expr, wanted: Option<Ty>, span: Span) -> (Ty, Ty) {
        let failed = (Ty::Error, Ty::Error);
        let Some(owner) = self.owner.or_else(|| self.map.array_def()) else {
            self.diags
                .push(unsupported(span, "this constant expression in a type"));
            return failed;
        };
        let at = (owner, self.module, self.file);
        let checked = check_constant(
            self.cx,
            self.map,
            at,
            self.params,
            self.self_ty,
            expr,
            wanted,
        );
        self.used.extend(&checked.imports);
        let wrong = checked
            .diags
            .iter()
            .any(|d| d.code().info().severity == Severity::Error);
        self.diags.extend(checked.diags);
        if wrong || !checked.placed.is_empty() {
            replay(self.cx, &checked.placed);
            return failed;
        }
        let body = checked.body;
        let ty = body.expr(body.root).ty;
        if ty == Ty::Error {
            return failed;
        }
        if !matches!(ty, Ty::Int(_) | Ty::Bool | Ty::Char) {
            self.not_a_constant_argument(span);
            return (Ty::Error, ty);
        }
        let generic = expr
            .syntax()
            .descendants()
            .flat_map(|n| n.children_with_tokens())
            .filter_map(|e| e.into_token())
            .any(|t| t.text() == "Self" || self.params.iter().any(|p| p.name.as_str() == t.text()));
        if generic {
            let args: Vec<Ty> = (0..self.params.len() as u32).map(Ty::Param).collect();
            let code = ConstCode::new(owner, body, &expr.syntax().text().to_string());
            return (Ty::Code(code, TyList::new(&args)), ty);
        }
        // A tree cut out of its file counts from where its declaration starts.
        let detached = expr
            .syntax()
            .ancestors()
            .last()
            .is_some_and(|top| top.kind() != SyntaxKind::SOURCE_FILE);
        let offset = match declared_at(self.cx, owner) {
            Some(start) if detached => start.lo(),
            _ => 0,
        };
        let body = instantiate(self.cx, self.map, &body, &[]);
        let request = Request {
            def: owner,
            args: TyList::EMPTY,
            body: Arc::new(body),
            base: Span::new(self.file, offset, offset),
        };
        match evaluate(self.cx, &request).map(bits) {
            Ok(Some(value)) => {
                let of = ConstType::of(ty).unwrap_or(ConstType::LENGTH);
                (Ty::Len(value, of), ty)
            }
            Ok(None) => {
                self.not_a_constant_argument(span);
                (Ty::Error, ty)
            }
            Err(diags) => {
                replay(self.cx, &diags);
                (Ty::Error, ty)
            }
        }
    }

    fn not_a_constant_argument(&mut self, span: Span) {
        self.diags.push(error(
            Code::E2053,
            span,
            "this cannot be a constant argument",
            "A constant argument is an integer, a `Bool` or a `Char`.",
            "write an expression of one of those types",
        ));
    }

    fn constant_literal(
        &mut self,
        literal: &ast::Literal,
        wanted: Option<Ty>,
        negated: bool,
    ) -> Option<(Ty, Ty)> {
        let token = first_token(literal.syntax())?;
        let span = node_span(self.file, literal.syntax());
        match token.kind() {
            SyntaxKind::INT => {
                let ty = match wanted {
                    Some(ty @ Ty::Int(_)) => ty,
                    Some(_) => Ty::INT,
                    None if negated => Ty::INT,
                    None => Ty::Int(IntTy::USize),
                };
                let Ty::Int(int) = ty else { return None };
                let value = literals::int_value(token.text())
                    .filter(|&v| int.holds(v, negated) && v <= u128::from(u64::MAX));
                let Some(value) = value else {
                    self.diags.push(error(
                        Code::E2054,
                        span,
                        "this is not a value the constant can have",
                        "A constant argument is within its type and within 64 bits.",
                        "write a smaller value",
                    ));
                    return Some((Ty::Error, ty));
                };
                let bits = value as u64;
                let bits = if negated { bits.wrapping_neg() } else { bits };
                let mask = u64::MAX >> (64 - int.bits().min(64));
                let of = match wanted {
                    None => ConstType::Literal { negated },
                    Some(_) => ConstType::Int(int),
                };
                Some((Ty::Len(bits & mask, of), ty))
            }
            SyntaxKind::KW_TRUE if !negated => Some((Ty::Len(1, ConstType::Bool), Ty::Bool)),
            SyntaxKind::KW_FALSE if !negated => Some((Ty::Len(0, ConstType::Bool), Ty::Bool)),
            SyntaxKind::CHAR if !negated => {
                let text = literals::char_value(token.text())?;
                Some((
                    Ty::Len(u64::from(u32::from(text)), ConstType::Char),
                    Ty::Char,
                ))
            }
            _ => None,
        }
    }

    /// A const parameter or a named constant.
    fn constant_path(&mut self, path: &ast::PathExpr) -> Option<(Ty, Ty)> {
        let segment = path.segment()?;
        let name = segment_name(self.file, &segment)?;
        let span = node_span(self.file, path.syntax());
        if let Some(at) = self.params.iter().position(|p| p.name == name) {
            let ty = self.params[at].constant?;
            return Some((Ty::Param(at as u32), ty));
        }
        let binding = self.map.resolve(self.module, &[name], &mut |_| {}).ok()?;
        let Entity::Def(def) = binding.entity else {
            return None;
        };
        if self.map.def(def)?.kind != DefKind::Const {
            return None;
        }
        self.used.extend(binding.import);
        Some(self.constant_value(def, span))
    }

    /// A named constant as a constant argument, with its type.
    pub(crate) fn constant_value(&mut self, def: DefId, span: Span) -> (Ty, Ty) {
        let ty = item_signature(self.cx, def)
            .as_fn()
            .map_or(Ty::Error, |signature| signature.ret);
        let value = const_value(self.cx, (def, TyList::EMPTY));
        let value = match &value.0 {
            Ok(ConstValue::Int(v)) => u64::try_from(*v).ok(),
            Ok(ConstValue::Bool(b)) => Some(u64::from(*b)),
            Ok(ConstValue::Char(c)) => Some(u64::from(u32::from(*c))),
            // The constant reports what is wrong with it.
            Err(_) => return (Ty::Error, ty),
            _ => None,
        };
        let Some(value) = value else {
            self.diags.push(error(
                Code::E2053,
                span,
                "this constant cannot be a constant argument",
                "A constant argument is an integer, a `Bool` or a `Char`.",
                "name a constant of one of those types",
            ));
            return (Ty::Error, ty);
        };
        (
            Ty::Len(value, ConstType::of(ty).unwrap_or(ConstType::LENGTH)),
            ty,
        )
    }

    fn constant_binary(
        &mut self,
        binary: &ast::BinaryExpr,
        wanted: Option<Ty>,
    ) -> Option<(Ty, Ty)> {
        let op = operator(binary.syntax()).and_then(|t| binary_op(t.text()))?;
        if !matches!(
            op,
            BinaryOp::Add
                | BinaryOp::Subtract
                | BinaryOp::Multiply
                | BinaryOp::Divide
                | BinaryOp::Remainder
        ) {
            return None;
        }
        let (lhs, rhs) = (binary.lhs()?, binary.rhs()?);
        // Literals that nothing types are computed as `Int`, and stay literals.
        if wanted.is_none() && only_literals(&lhs) && only_literals(&rhs) {
            let (found, ty) = self.constant_binary(binary, Some(Ty::INT))?;
            let found = match found {
                Ty::Len(value, _) => {
                    let negated = (value as i64) < 0;
                    Ty::Len(value, ConstType::Literal { negated })
                }
                other => other,
            };
            return Some((found, ty));
        }
        // A literal takes the type of the other operand.
        let literal_first = matches!(lhs, ast::Expr::Literal(_));
        let (first, second) = if literal_first {
            (&rhs, &lhs)
        } else {
            (&lhs, &rhs)
        };
        let (a, ty) = self.constant_expr(first, wanted);
        let (b, other) = self.constant_expr(second, Some(ty));
        if a == Ty::Error || b == Ty::Error {
            return Some((Ty::Error, ty));
        }
        let Ty::Int(int) = ty else { return None };
        if other != ty {
            return None;
        }
        let args = if literal_first { [b, a] } else { [a, b] };
        let op = ConstOp { op, int };
        let found = Ty::constant(op, TyList::new(&args));
        if matches!(found, Ty::Expr(..)) && args.iter().all(|a| matches!(a, Ty::Len(..))) {
            self.diags.push(error(
                Code::E2054,
                node_span(self.file, binary.syntax()),
                "this expression has no value of its type",
                "A constant expression neither overflows nor divides by zero.",
                "change the operands",
            ));
            return Some((Ty::Error, Ty::Int(int)));
        }
        Some((found, ty))
    }
}
