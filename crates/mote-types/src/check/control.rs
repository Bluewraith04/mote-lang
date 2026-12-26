//! Blocks, statements, branches and loops.

use mote_base::{Code, Span, Symbol, intern};
use mote_db::syntax::body_items;
use mote_syntax::ast::{self, AstNode, HasLoopBody};
use mote_syntax::{SyntaxElement, SyntaxKind};

use super::{BlockImport, Checker, Entry, Join, LoopInfo, LoopKind, Site};
use crate::body::{Arm, Callee, Condition, ExprId, ExprKind, PatId, Stmt, WithBinding};
use crate::collect::{alias_of, name_ref};
use crate::defs::Entity;
use crate::lang::Lang;
use crate::report::{attributes, node_span, token_span};
use crate::solve::holds;
use crate::traits::Predicate;
use crate::ty::{DefKind, Ty, TyList};

/// Whether no `;` follows the last statement of a block.
fn ends_in_value(block: &ast::Block) -> bool {
    let mut value = false;
    for element in block.syntax().children_with_tokens() {
        match element {
            SyntaxElement::Node(node) => value = node.kind() == SyntaxKind::EXPR_STMT,
            SyntaxElement::Token(token) if token.kind() == SyntaxKind::SEMI => value = false,
            SyntaxElement::Token(_) => {}
        }
    }
    value
}

/// Imports collected from one block import item.
struct Leaf {
    path: Vec<(Symbol, Span)>,
    name: Symbol,
    span: Span,
}

impl Checker<'_, '_> {
    /// The statements of a block. The value is the type of the last one, which
    /// `hint` guides; the caller coerces the block.
    pub(super) fn block(&mut self, block: &ast::Block, hint: Option<Ty>) -> ExprId {
        let span = self.span(block.syntax());
        self.diags.extend(attributes(self.file, block));
        let scope = self.scope.len();
        let imports = self.block_imports.len();
        let module = self.module;
        self.block_items(block);

        let written: Vec<ast::Stmt> = block
            .statements()
            .filter(|s| matches!(s, ast::Stmt::LetStmt(_) | ast::Stmt::ExprStmt(_)))
            .collect();
        let count = written.len();
        let mut kept_last = false;
        let mut statements = Vec::new();
        for (at, statement) in written.into_iter().enumerate() {
            if self.admits(statement.syntax()) {
                kept_last = at + 1 == count;
                statements.push(statement);
            }
        }
        let tail_at = (kept_last && ends_in_value(block))
            .then(|| statements.len().checked_sub(1))
            .flatten();
        let mut stmts = Vec::new();
        let mut tail = None;
        let mut diverged = false;
        let mut warned = false;
        for (at, statement) in statements.iter().enumerate() {
            if diverged && !warned {
                warned = true;
                let span = self.span(statement.syntax());
                self.warn(
                    Code::W2002,
                    span,
                    "this is never reached",
                    "Nothing runs after an expression that never ends.",
                    "remove it",
                );
            }
            match statement {
                ast::Stmt::LetStmt(statement) => {
                    let (stmt, never) = self.let_statement(statement);
                    diverged |= never;
                    stmts.extend(stmt);
                }
                ast::Stmt::ExprStmt(statement) => {
                    let Some(expr) = statement.expr() else {
                        continue;
                    };
                    let is_tail = tail_at == Some(at);
                    let id = self.expr(&expr, hint.filter(|_| is_tail));
                    diverged |= self.ty_of(id) == Ty::Never;
                    if is_tail {
                        tail = Some(id);
                    } else {
                        if self.as_result(self.ty_of(id)).is_some() {
                            let span = self.body.expr(id).span;
                            self.report(
                                Code::E5102,
                                span,
                                "this `Result` is discarded",
                                "An error passes silently only when that is written.",
                                "handle it with `?` or `match`, or write `let _ = ..`",
                            );
                        }
                        stmts.push(Stmt::Expr(id));
                    }
                }
                _ => {}
            }
            // The rest of a copy that `break` or `continue` left is no part
            // of the program.
            if self.copy_left() {
                break;
            }
        }

        for import in self.block_imports.drain(imports..) {
            if !import.used {
                self.diags.push(crate::report::warning(
                    Code::W1002,
                    import.span,
                    format!("the import `{}` is not used", import.name),
                    "An import is there to be used.",
                    "remove it",
                ));
            }
        }
        self.scope.truncate(scope);
        self.module = module;
        let ty = match tail {
            _ if diverged => Ty::Never,
            Some(tail) => self.ty_of(tail),
            None => Ty::Null,
        };
        self.push(ty, span, ExprKind::Block { stmts, tail })
    }

    /// The namespace of a block that declares items.
    fn block_module(&self, block: &ast::Block) -> Option<usize> {
        let first = block.statements().find(|s| {
            !matches!(
                s,
                ast::Stmt::LetStmt(_)
                    | ast::Stmt::ExprStmt(_)
                    | ast::Stmt::EmptyStmt(_)
                    | ast::Stmt::ImportItem(_)
            )
        })?;
        let root = block.syntax().ancestors().last()?;
        let items = body_items(self.cx, self.map.def(self.def)?.ast, &root);
        let (_, entry) = items.iter().find(|(n, _)| n == first.syntax())?;
        self.map.blocks.get(&entry.id).copied()
    }

    /// Items written in a block: items and imports are seen by the whole
    /// block.
    fn block_items(&mut self, block: &ast::Block) {
        if let Some(module) = self.block_module(block) {
            self.module = module;
            let names = &self.map.modules[module].names;
            #[allow(clippy::disallowed_methods)] // Each name is pushed once.
            let declared = names.iter().map(|(&n, &b)| (n, Entry::Declared(b)));
            self.scope.extend(declared);
            return;
        }
        for statement in block.statements() {
            let node = statement.syntax().clone();
            match statement {
                ast::Stmt::LetStmt(_) | ast::Stmt::ExprStmt(_) | ast::Stmt::EmptyStmt(_) => {}
                ast::Stmt::ImportItem(import) => {
                    if !self.admits(import.syntax()) {
                        continue;
                    }
                    if let Some(tree) = import.tree() {
                        let mut leaves = Vec::new();
                        self.leaves(&tree, &mut Vec::new(), &mut leaves);
                        for leaf in leaves {
                            self.block_import(leaf);
                        }
                    }
                }
                _ => {
                    let span = node_span(self.file, &node);
                    self.unsupported(span, "items inside blocks");
                    // The name stays usable so that its uses are quiet.
                    if let Some(name) = node.children().find_map(ast::Name::cast)
                        && let Some(token) = name.ident()
                    {
                        let entry = Entry::Entity(Entity::Unsupported, None);
                        self.scope.push((intern(token.text()), entry));
                    }
                }
            }
        }
    }

    fn leaves(
        &mut self,
        tree: &ast::ImportTree,
        prefix: &mut Vec<(Symbol, Span)>,
        leaves: &mut Vec<Leaf>,
    ) {
        let start = prefix.len();
        if let Some(path) = tree.path() {
            let file = self.file;
            prefix.extend(path.segments().filter_map(|s| name_ref(file, &s)));
        }
        match tree.list() {
            Some(list) => {
                for inner in list.trees() {
                    mote_base::stack_guard(|| self.leaves(&inner, prefix, leaves));
                }
            }
            None => {
                if let Some(&last) = prefix.last() {
                    let (name, span) = alias_of(self.file, tree).unwrap_or(last);
                    leaves.push(Leaf {
                        path: prefix.clone(),
                        name,
                        span,
                    });
                }
            }
        }
        prefix.truncate(start);
    }

    fn block_import(&mut self, leaf: Leaf) {
        let entity = self.import_target(&leaf.path);
        let is_trait =
            |e| matches!(e, Entity::Def(def) if self.kind_of(def) == Some(DefKind::Trait));
        let entity = if leaf.name.as_str() == "_"
            && !is_trait(entity)
            && !matches!(entity, Entity::Error | Entity::Unsupported)
        {
            self.report(
                Code::E1002,
                leaf.span,
                "only a trait is imported as `_`",
                "`as _` brings the methods of a trait into scope without its name.",
                "give the import a name",
            );
            Entity::Error
        } else {
            entity
        };
        let index = self.block_imports.len();
        self.block_imports.push(BlockImport {
            name: leaf.name,
            span: leaf.span,
            // A failed import was reported.
            used: matches!(entity, Entity::Error | Entity::Unsupported),
        });
        self.scope
            .push((leaf.name, Entry::Entity(entity, Some(index))));
    }

    fn import_target(&mut self, path: &[(Symbol, Span)]) -> Entity {
        let Some(&(first, first_span)) = path.first() else {
            return Entity::Error;
        };
        let mut entity = match first.as_str() {
            "std" => Entity::Module(self.map.modules[self.map.std_root].def),
            "pkg" => Entity::Module(self.map.modules[0].def),
            "self" => Entity::Module(self.map.modules[self.map.written_in(self.module)].def),
            "super" => match self.map.modules[self.map.written_in(self.module)].parent {
                Some(parent) => Entity::Module(self.map.modules[parent].def),
                None => {
                    self.report(
                        Code::E1014,
                        first_span,
                        "the root module has no `super`",
                        "`super` names the parent module.",
                        "write `pkg` or `self`",
                    );
                    return Entity::Error;
                }
            },
            _ => {
                self.report(
                    Code::E1020,
                    first_span,
                    format!("an import cannot start with `{first}`"),
                    "An import path starts with `pkg`, `super`, `self` or a package name.",
                    "write `self.` or `pkg.` in front",
                );
                return Entity::Error;
            }
        };
        for &(name, span) in &path[1..] {
            entity = self.member_of(entity, name, span);
            if matches!(entity, Entity::Error | Entity::Unsupported) {
                return entity;
            }
        }
        if matches!(entity, Entity::Variant(..)) {
            let span = path.last().map_or(first_span, |p| p.1);
            self.report(
                Code::E1021,
                span,
                "an import cannot name a variant",
                "Variants are reached through their enum.",
                "import the enum and write `Enum.Variant`",
            );
            return Entity::Error;
        }
        entity
    }

    /// Returns the statement and whether it never finishes.
    fn let_statement(&mut self, statement: &ast::LetStmt) -> (Option<Stmt>, bool) {
        let span = self.span(statement.syntax());
        let annotation = statement.ty().map(|written| self.lower_type(&written));
        let init = statement.init().map(|value| {
            let id = self.expr(&value, annotation);
            match annotation {
                Some(ty) => self.coerce(id, ty, Site::Borrow),
                None => id,
            }
        });
        let init_never = init.is_some_and(|id| self.ty_of(id) == Ty::Never);
        // A binding takes the declared type, then that of the value.
        let ty = match (annotation, init) {
            (Some(ty), _) => ty,
            (None, Some(id)) if !init_never => self.ty_of(id),
            (None, _) => self.table.fresh(crate::infer::VarKind::Any),
        };
        self.branches += 1;
        let otherwise = statement.else_branch().map(|block| {
            let id = self.block(&block, None);
            if !matches!(self.ty_of(id), Ty::Never | Ty::Error) {
                let span = self.body.expr(id).span;
                self.report(
                    Code::E2044,
                    span,
                    "the `else` block of a `let` can finish",
                    "The block leaves with `return`, `break`, `continue` or a call that never ends.",
                    "leave the function or loop here",
                );
            }
            id
        });
        self.branches -= 1;
        let Some(pattern) = statement.pat() else {
            return (None, init_never);
        };
        let mutable = statement.var_token().is_some();
        let (pat, bindings) = self.pattern(&pattern, ty, mutable);
        if init.is_none() {
            let plain = matches!(&pattern, ast::Pat::IdentPat(_)) && bindings.len() == 1;
            if !plain {
                self.report(
                    Code::E2043,
                    span,
                    "a `let` without a value takes a single name",
                    "A pattern takes a value apart, so there has to be one.",
                    "give a value",
                );
            } else if annotation.is_none() {
                self.report(
                    Code::E2009,
                    span,
                    "a `let` without a value needs a type",
                    "Only a value or a written type gives a binding its type.",
                    "write the type",
                );
            }
            for &(_, local) in &bindings {
                self.body.locals[local as usize].deferred = true;
            }
        }
        self.bind(bindings);
        let stmt = Stmt::Let {
            pat,
            init,
            otherwise,
        };
        (Some(stmt), init_never)
    }

    pub(super) fn bind(&mut self, bindings: Vec<(Symbol, crate::body::LocalId)>) {
        for (name, local) in bindings {
            self.scope.push((name, Entry::Local(local)));
        }
    }

    /// Checks the conditions of `if` and `while`; bindings stay in scope.
    fn conditions(
        &mut self,
        chain: Option<ast::CondChain>,
        single: Option<ast::Expr>,
    ) -> Vec<Condition> {
        let atoms: Vec<ast::Expr> = match chain {
            Some(chain) => chain
                .syntax()
                .children()
                .filter_map(ast::Expr::cast)
                .collect(),
            None => single.into_iter().collect(),
        };
        let mut conditions = Vec::new();
        for atom in atoms {
            match atom {
                ast::Expr::LetCond(condition) => {
                    let value = condition.value().map(|v| self.expr(&v, None));
                    let (Some(value), Some(pattern)) = (value, condition.pat()) else {
                        continue;
                    };
                    let in_place = condition.var_token().is_some();
                    if in_place {
                        self.in_place(value, "`var` in a condition");
                    }
                    let ty = self.ty_of(value);
                    let (pat, bindings) = self.pattern(&pattern, ty, false);
                    self.bind(bindings);
                    conditions.push(Condition::Let {
                        pat,
                        value,
                        in_place,
                    });
                }
                other => {
                    let id = self.expr(&other, Some(Ty::Bool));
                    let id =
                        self.coerce_as(id, Ty::Bool, Site::Plain, Code::E2008, "not a condition");
                    conditions.push(Condition::Test(id));
                }
            }
        }
        conditions
    }

    pub(super) fn if_expr(
        &mut self,
        expr: &ast::IfExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let scope = self.scope.len();
        let conditions = self.conditions(expr.cond_chain(), expr.condition());
        let has_else = expr.else_if().is_some() || expr.else_block().is_some();
        let mut join = Join::new(expected.filter(|_| has_else));
        let Some(then) = expr.then_branch() else {
            self.scope.truncate(scope);
            return self.poison(span);
        };
        let first = self.body.exprs.len() as ExprId;
        let then = if has_else {
            let hint = join.expected;
            let id = self.block(&then, hint);
            self.join(&mut join, id, Code::E2056)
        } else {
            let id = self.block(&then, None);
            let ty = self.ty_of(id);
            if ty != Ty::Never && !self.table.unify(Ty::Null, ty) {
                let at = self.value_span(id);
                let name = self.name_of_ty(ty);
                self.report(
                    Code::E2057,
                    at,
                    format!("an `if` without `else` has a value of type `{name}`"),
                    "An `if` without `else` is `Null`.",
                    "add `;` after the last expression, or write an `else`",
                );
            }
            id
        };
        self.scope.truncate(scope);
        let second = self.body.exprs.len() as ExprId;
        let otherwise = if let Some(next) = expr.else_if() {
            let next = ast::Expr::IfExpr(next);
            Some(self.branch(&mut join, &next, Code::E2056))
        } else if let Some(block) = expr.else_block() {
            let hint = join.expected.or(join.found);
            let id = self.block(&block, hint);
            Some(self.join(&mut join, id, Code::E2056))
        } else {
            None
        };
        let ty = if has_else { join.result() } else { Ty::Null };
        // Mono leaves out what only the interpreter runs.
        if let Some(positive) = self.body.mode_test(&conditions) {
            let last = self.body.exprs.len() as ExprId;
            self.body.staged.push(match positive {
                true => (first, second),
                false => (second, last),
            });
        }
        let kind = ExprKind::If {
            conditions,
            then,
            otherwise,
        };
        self.push(ty, span, kind)
    }

    pub(super) fn match_expr(
        &mut self,
        expr: &ast::MatchExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let Some(scrutinee) = expr.scrutinee() else {
            return self.poison(span);
        };
        let scrutinee = self.expr(&scrutinee, None);
        // `match var x` binds into `x` itself.
        let in_place = expr
            .syntax()
            .children_with_tokens()
            .any(|e| e.kind() == SyntaxKind::KW_VAR);
        if in_place {
            self.in_place(scrutinee, "`match var`");
        }
        let ty = self.ty_of(scrutinee);
        let mut join = Join::new(expected);
        let mut arms = Vec::new();
        for arm in expr.arms() {
            if !self.admits(arm.syntax()) {
                continue;
            }
            let scope = self.scope.len();
            let Some(pattern) = arm.pat() else {
                continue;
            };
            let (pat, bindings) = self.pattern(&pattern, ty, false);
            self.bind(bindings);
            let guard = arm.guard().and_then(|g| g.condition()).map(|g| {
                let id = self.expr(&g, Some(Ty::Bool));
                self.coerce_as(id, Ty::Bool, Site::Plain, Code::E2008, "not a condition")
            });
            let body = match arm.expr() {
                Some(body) => self.branch(&mut join, &body, Code::E2055),
                None => self.poison(span),
            };
            self.scope.truncate(scope);
            arms.push(Arm { pat, guard, body });
        }
        // Without arms nothing is ever produced.
        let ty = join.result();
        let kind = ExprKind::Match {
            scrutinee,
            in_place,
            arms,
        };
        self.push(ty, span, kind)
    }

    /// Checks that `value` can be matched in place by the form `written`.
    fn in_place(&mut self, value: ExprId, written: &str) {
        if self.place(value) != super::ops::Place::Mutable {
            let at = self.body.expr(value).span;
            self.report(
                Code::E2033,
                at,
                format!("{written} needs a value that can change"),
                "`var` goes on a `var` binding, a `var` parameter or a field of one.",
                "declare the variable with `var`",
            );
        }
    }

    /// Checks a loop body with the loop open to `break` and `continue`.
    fn loop_body<L: HasLoopBody>(
        &mut self,
        expr: &L,
        kind: LoopKind,
        expected: Option<Ty>,
    ) -> (LoopInfo, Option<ExprId>) {
        let label = expr
            .label()
            .and_then(|l| l.name())
            .and_then(|n| n.ident())
            .map(|t| intern(t.text()));
        let id = self.next_loop;
        self.next_loop += 1;
        self.loops.push(LoopInfo {
            id,
            label,
            kind,
            join: Join::new(expected),
        });
        self.branches += 1;
        let body = expr.loop_body().map(|block| {
            let body = self.block(&block, None);
            let ty = self.ty_of(body);
            if ty != Ty::Never && !self.table.unify(Ty::Null, ty) {
                self.coerce(body, Ty::Null, Site::Plain);
            }
            body
        });
        self.branches -= 1;
        let info = self.loops.pop().unwrap_or(LoopInfo {
            id,
            label,
            kind,
            join: Join::new(expected),
        });
        (info, body)
    }

    pub(super) fn loop_expr(
        &mut self,
        expr: &ast::LoopExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let (info, body) = self.loop_body(expr, LoopKind::Loop, expected);
        let Some(body) = body else {
            return self.poison(span);
        };
        // `break` sets `reached`; a loop without one never ends.
        let ty = info.join.result();
        self.push(ty, span, ExprKind::Loop { id: info.id, body })
    }

    pub(super) fn while_expr(&mut self, expr: &ast::WhileExpr, span: Span) -> ExprId {
        let scope = self.scope.len();
        let conditions = self.conditions(expr.cond_chain(), expr.condition());
        let (info, body) = self.loop_body(expr, LoopKind::While, None);
        self.scope.truncate(scope);
        let Some(body) = body else {
            return self.poison(span);
        };
        let kind = ExprKind::While {
            id: info.id,
            conditions,
            body,
        };
        self.push(Ty::Null, span, kind)
    }

    pub(super) fn for_expr(&mut self, expr: &ast::ForExpr, span: Span) -> ExprId {
        let mut source = expr.iterable();
        while let Some(ast::Expr::ParenExpr(paren)) = &source {
            source = paren.inner();
        }
        let scope = self.scope.len();
        let mut range = None;
        let mut walk = None;
        let mut item = Ty::Error;
        match source {
            Some(ast::Expr::RangeExpr(written)) => match (written.start(), written.end()) {
                (Some(start), Some(end)) => {
                    let start = self.expr(&start, None);
                    let start_ty = self.ty_of(start);
                    let end = self.expr(&end, Some(start_ty));
                    let end = self.coerce(end, start_ty, Site::Plain);
                    item = self.ty_of(start);
                    let integer = matches!(item, Ty::Int(_))
                        || self.table.kind(item) == Some(crate::infer::VarKind::Int);
                    if !integer && !matches!(item, Ty::Error | Ty::Never) {
                        let at = self.body.expr(start).span;
                        self.unsupported(at, "ranges of types other than integers");
                        item = Ty::Error;
                    }
                    let inclusive = written
                        .syntax()
                        .children_with_tokens()
                        .any(|e| e.kind() == SyntaxKind::DOT2_EQ);
                    range = Some((start, end, inclusive));
                }
                _ => {
                    let at = self.span(written.syntax());
                    let id = self.range_value(&written, at, None);
                    walk = self.walk(id);
                    if let Some(walk) = &walk {
                        item = self.item_of(walk);
                    }
                }
            },
            Some(other) => {
                let id = self.expr(&other, None);
                walk = self.walk(id);
                if let Some(walk) = &walk {
                    item = self.item_of(walk);
                }
            }
            None => {}
        }
        let var = expr
            .syntax()
            .children_with_tokens()
            .filter_map(SyntaxElement::into_token)
            .find(|t| t.kind() == SyntaxKind::KW_VAR);
        let aliased = self.aliased;
        let walking = std::mem::replace(&mut self.walking, true);
        let pat: Option<PatId> = expr.pat().map(|pattern| {
            let (pat, bindings) = self.pattern(&pattern, item, var.is_some());
            self.bind(bindings);
            pat
        });
        self.walking = walking;
        // A `var` of one name is part of the pattern.
        let written = var.clone().or_else(|| {
            expr.pat()?.syntax().descendants().find_map(|node| {
                node.children_with_tokens()
                    .filter_map(SyntaxElement::into_token)
                    .find(|t| t.kind() == SyntaxKind::KW_VAR)
            })
        });
        if let Some(token) = written
            && aliased == self.aliased
            && !matches!(item, Ty::Error | Ty::Never)
        {
            let at = token_span(self.file, &token);
            self.report(
                Code::E2461,
                at,
                "`for var` changes what it walks, and these items are copies",
                "A `var` binding of a loop names the place of a `MutRef`.",
                "write `for x in ..`, or walk `iter_mut()`",
            );
        }
        let (info, body) = self.loop_body(expr, LoopKind::For, None);
        self.scope.truncate(scope);
        if let (Some(walk), Some(body), Some(pat)) = (&walk, body, pat) {
            let some = self.some_of(walk, pat, span);
            let kind = ExprKind::ForEach {
                id: info.id,
                iter: walk.iter,
                init: walk.init,
                next: walk.next,
                some,
                pat,
                body,
            };
            return self.push(Ty::Null, span, kind);
        }
        let (Some((start, end, inclusive)), Some(body), Some(pat)) = (range, body, pat) else {
            return self.poison(span);
        };
        let kind = ExprKind::For {
            id: info.id,
            pat,
            start,
            end,
            inclusive,
            body,
        };
        self.push(Ty::Null, span, kind)
    }

    /// The loop that `break` or `continue` leaves, as an index into `loops`.
    fn target(&mut self, label: Option<ast::Label>, span: Span, word: &str) -> Option<usize> {
        if self.loops.is_empty() {
            self.report(
                Code::E2059,
                span,
                format!("`{word}` outside a loop"),
                "`break` and `continue` act on a loop around them.",
                "remove it, or use `return`",
            );
            return None;
        }
        let Some((name, at)) = label.and_then(|l| {
            let name = l.target()?;
            name_ref(self.file, &name)
        }) else {
            return Some(self.loops.len() - 1);
        };
        let found = self.loops.iter().rposition(|l| l.label == Some(name));
        if found.is_none() {
            self.report(
                Code::E2060,
                at,
                format!("there is no loop labeled `{name}` here"),
                "A label names a loop around the statement; a lone name after `break` is a label.",
                format!("check the spelling, or write `{word} ({name})` to give a value"),
            );
        }
        found
    }

    pub(super) fn break_expr(&mut self, expr: &ast::BreakExpr, span: Span) -> ExprId {
        let target = self.target(expr.label(), span, "break");
        let hint = target.and_then(|at| {
            let join = self.loops[at].join;
            join.expected.or(join.found)
        });
        let written = expr.value();
        let mut value = written.map(|v| self.expr(&v, hint));
        if let Some(at) = target
            && self.leaves_stage(Some(at), span, "break")
        {
            return self.poison(span);
        }
        if let Some(at) = target {
            self.jump(at, true, span);
        }
        let Some(at) = target else {
            return self.push(Ty::Never, span, ExprKind::Error);
        };
        if let Some(id) = value
            && self.loops[at].kind != LoopKind::Loop
        {
            let at = self.body.expr(id).span;
            self.report(
                Code::E2058,
                at,
                "only `loop` gives a value with `break`",
                "`while` and `for` are `Null`.",
                "remove the value",
            );
            value = None;
        }
        let mut join = self.loops[at].join;
        match value {
            Some(id) => value = Some(self.join(&mut join, id, Code::E2001)),
            None if self.loops[at].kind == LoopKind::Loop => {
                let null = self.push(
                    Ty::Null,
                    span,
                    ExprKind::Literal(crate::body::Literal::Null),
                );
                self.join(&mut join, null, Code::E2001);
            }
            None => {}
        }
        join.reached = true;
        self.loops[at].join = join;
        let target = self.loops[at].id;
        self.push(Ty::Never, span, ExprKind::Break { target, value })
    }

    pub(super) fn continue_expr(&mut self, expr: &ast::ContinueExpr, span: Span) -> ExprId {
        match self.target(expr.label(), span, "continue") {
            Some(at) if self.leaves_stage(Some(at), span, "continue") => self.poison(span),
            Some(at) => {
                self.jump(at, false, span);
                let target = self.loops[at].id;
                self.push(Ty::Never, span, ExprKind::Continue { target })
            }
            None => self.push(Ty::Never, span, ExprKind::Error),
        }
    }

    pub(super) fn return_expr(&mut self, expr: &ast::ReturnExpr, span: Span) -> ExprId {
        if self.leaves_stage(None, span, "return") {
            return self.poison(span);
        }
        let ret = self.ret;
        let value = match expr.value() {
            Some(value) => {
                let id = self.expr(&value, Some(ret));
                Some(self.coerce(id, ret, Site::Plain))
            }
            None => {
                if !self.table.unify(ret, Ty::Null) {
                    let name = self.name_of_ty(ret);
                    self.report(
                        Code::E2001,
                        span,
                        format!("mismatched types: expected `{name}`, found `Null`"),
                        "A function returns a value of its return type.",
                        "return a value",
                    );
                }
                None
            }
        };
        self.push(Ty::Never, span, ExprKind::Return(value))
    }

    /// The imports a pattern or a block brought in, by name.
    pub(super) fn entity_in_scope(&mut self, name: Symbol) -> Option<Entity> {
        let found = self.scope.iter().rev().find(|(n, _)| *n == name)?.1;
        match found {
            Entry::Local(_) | Entry::Constant(_) => None,
            Entry::Declared(binding) => {
                self.used.extend(binding.import);
                Some(binding.entity)
            }
            Entry::Entity(entity, import) => {
                if let Some(import) = import {
                    self.block_imports[import].used = true;
                }
                Some(entity)
            }
        }
    }
}

impl Checker<'_, '_> {
    pub(super) fn with_expr(
        &mut self,
        expr: &ast::WithExpr,
        span: Span,
        expected: Option<Ty>,
    ) -> ExprId {
        let scope = self.scope.len();
        let close = self
            .map
            .lang_item(Lang::Close)
            .and_then(|def| self.map.def(def))
            .and_then(|data| data.methods.first().map(|&(_, method)| method));
        let written = expr.syntax().children();
        let mut bindings = Vec::new();
        for node in written.filter(|n| n.kind() == SyntaxKind::WITH_BINDING) {
            let name = node.children().find_map(ast::Name::cast);
            let name = name.and_then(|n| Some((n.ident()?, self.span(n.syntax()))));
            let value = node.children().find_map(ast::Expr::cast);
            let (Some((name, at)), Some(value), Some(close)) = (name, value, close) else {
                continue;
            };
            let name = intern(name.text());
            let init = self.expr(&value, None);
            let ty = self.ty_of(init);
            self.select();
            let ty = self.table.zonk(ty);
            let closes = self.closes(ty, init);
            let local = self.local(name, ty, false, at);
            self.body.locals[local as usize].scoped = true;
            self.scope.push((name, Entry::Local(local)));
            if !closes {
                continue;
            }
            let receiver = self.push(ty, at, ExprKind::Local(local));
            let call = ExprKind::Call {
                callee: Callee::Function(close, TyList::new(&[ty])),
                receiver: Some(receiver),
                args: Vec::new(),
            };
            let close = self.push(Ty::Null, at, call);
            bindings.push(WithBinding { local, init, close });
        }
        let body = expr.syntax().children().find_map(ast::Block::cast);
        let body = body.map(|block| self.block(&block, expected));
        self.scope.truncate(scope);
        let Some(body) = body else {
            return self.poison(span);
        };
        let ty = self.ty_of(body);
        self.push(ty, span, ExprKind::With { bindings, body })
    }

    /// Whether `id` names the binding of a `with`.
    pub(super) fn bound_by_with(&self, id: ExprId) -> bool {
        matches!(self.body.expr(id).kind, ExprKind::Local(local) if self.body.local(local).scoped)
    }
}

impl Checker<'_, '_> {
    /// E3084: whether the value of a `with` binding has a `close`.
    fn closes(&mut self, ty: Ty, init: ExprId) -> bool {
        let Some(close) = self.map.lang_item(Lang::Close) else {
            return false;
        };
        if ty == Ty::Error || holds(self.cx, &self.env, &Predicate::new(close, &[ty])) {
            return ty != Ty::Error;
        }
        let span = self.body.expr(init).span;
        let name = self.name_of_ty(ty);
        self.report(
            Code::E3084,
            span,
            format!("`{name}` cannot be bound by `with`"),
            "`with` closes what it binds, so the type implements `Close`.",
            "implement `Close` for the type or bind it with `let`",
        );
        false
    }
}
