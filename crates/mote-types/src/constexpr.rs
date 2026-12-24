//! Constant expressions written where a type is: array lengths and the
//! arguments of const parameters.

use mote_base::{Code, Span};
use mote_syntax::ast::{self, AstNode};
use mote_syntax::{SyntaxKind, literals};

use crate::body::BinaryOp;
use crate::check::ops::{binary_op, operator};
use crate::comptime::{ConstValue, const_value};
use crate::defs::Entity;
use crate::generics::GenericParam;
use crate::lower::TypeScope;
use crate::report::{error, first_token, node_span, unsupported};
use crate::sig::item_signature;
use crate::traits::segment_name;
use crate::ty::DefKind;
use crate::ty::{ConstOp, DefId, Ty, TyList};

/// Whether a generic argument is a constant and not a type.
pub(crate) fn is_constant(params: &[GenericParam], arg: Ty) -> bool {
    match arg {
        Ty::Len(_) | Ty::Expr(..) => true,
        Ty::Param(at) => params
            .get(at as usize)
            .is_some_and(|p| p.constant.is_some()),
        _ => false,
    }
}

/// Reports an argument of the wrong kind for its parameter, and says whether
/// it is of the right one.
pub(crate) fn same_kind(
    wanted: &GenericParam,
    scope: &[GenericParam],
    arg: Ty,
    span: Span,
) -> Option<mote_base::Diag> {
    let given = is_constant(scope, arg);
    if arg == Ty::Error || matches!(arg, Ty::Var(_)) || given == wanted.constant.is_some() {
        return None;
    }
    let (kind, help) = match wanted.constant {
        Some(_) => ("a type is given for a const parameter", "write a constant"),
        None => ("a value is given for a type parameter", "write a type"),
    };
    Some(error(
        Code::E3005,
        span,
        kind,
        "A const parameter takes a constant and a type parameter takes a type.",
        help,
    ))
}

impl TypeScope<'_, '_> {
    /// The constant a written expression stands for, with its type. `wanted`
    /// is the type of a literal that nothing else decides.
    pub(crate) fn constant_expr(&mut self, expr: &ast::Expr, wanted: Ty) -> (Ty, Ty) {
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
        found.unwrap_or_else(|| {
            self.diags
                .push(unsupported(span, "this constant expression in a type"));
            (Ty::Error, Ty::Error)
        })
    }

    fn constant_literal(
        &mut self,
        literal: &ast::Literal,
        wanted: Ty,
        negated: bool,
    ) -> Option<(Ty, Ty)> {
        let token = first_token(literal.syntax())?;
        let span = node_span(self.file, literal.syntax());
        match token.kind() {
            SyntaxKind::INT => {
                let ty = if matches!(wanted, Ty::Int(_)) {
                    wanted
                } else {
                    Ty::INT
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
                Some((Ty::Len(bits & mask), ty))
            }
            SyntaxKind::KW_TRUE if !negated => Some((Ty::Len(1), Ty::Bool)),
            SyntaxKind::KW_FALSE if !negated => Some((Ty::Len(0), Ty::Bool)),
            SyntaxKind::CHAR if !negated => {
                let text = literals::char_value(token.text())?;
                Some((Ty::Len(u64::from(u32::from(text))), Ty::Char))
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
        (Ty::Len(value), ty)
    }

    fn constant_binary(&mut self, binary: &ast::BinaryExpr, wanted: Ty) -> Option<(Ty, Ty)> {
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
        // A literal takes the type of the other operand.
        let literal_first = matches!(lhs, ast::Expr::Literal(_));
        let (first, second) = if literal_first {
            (&rhs, &lhs)
        } else {
            (&lhs, &rhs)
        };
        let (a, ty) = self.constant_expr(first, wanted);
        let (b, other) = self.constant_expr(second, ty);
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
        if matches!(found, Ty::Expr(..)) && args.iter().all(|a| matches!(a, Ty::Len(_))) {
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
