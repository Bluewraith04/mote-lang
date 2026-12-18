//! Blocks, statements and map literals, which all open with a brace.

use mote_base::Code;

use super::{Done, Lines, Parser};
use crate::kind::SyntaxKind::{self, *};

/// How far a statement starting with `var` is searched for `=` or `:`.
const VAR_SCAN: usize = 64;

/// What a statement turned out to be.
enum Stmt {
    Other,
    Expr(SyntaxKind),
    /// The first expression of braces, followed by `:`.
    Key(Done),
}

impl Parser<'_> {
    /// A block where the grammar allows nothing else.
    pub(crate) fn block(&mut self) {
        if !self.at(L_BRACE) {
            self.expected(Code::E0100, "`{`");
            return;
        }
        self.nested(|p| {
            let m = p.start();
            let errors = p.error_count();
            p.open(R_BRACE, Lines::Matter);
            let outer = std::mem::take(&mut p.no_struct);
            p.statements(errors, true);
            p.no_struct = outer;
            p.close();
            p.done(m, BLOCK);
        });
    }

    pub(crate) fn fragment_statements(&mut self) {
        let errors = self.error_count();
        self.statements(errors, true);
    }

    /// Braces in expression position: a block or a map.
    pub(crate) fn braces(&mut self) -> Done {
        let m = self.start();
        if self.nth(1) == COLON {
            self.open(R_BRACE, Lines::Ignored);
            self.bump();
            self.close();
            return self.done(m, MAP_EXPR);
        }
        let errors = self.error_count();
        self.open(R_BRACE, Lines::Matter);
        let outer = std::mem::take(&mut self.no_struct);
        let kind = match self.statements(errors, false) {
            Some(key) => {
                self.ignore_lines();
                self.map_entries(key);
                MAP_EXPR
            }
            None => BLOCK,
        };
        self.no_struct = outer;
        self.close();
        self.done(m, kind)
    }

    /// The rest of a map whose first key is parsed.
    fn map_entries(&mut self, first: Done) {
        let entry = self.precede(first);
        self.bump();
        self.expr();
        self.done(entry, MAP_ENTRY);
        while self.eat(COMMA) && !self.at(R_BRACE) && !self.eof() {
            let entry = self.start();
            self.expr();
            self.expect(COLON);
            self.expr();
            self.done(entry, MAP_ENTRY);
        }
    }

    /// Statements up to the closing brace. Returns the first map key if the
    /// braces are a map.
    fn statements(&mut self, errors: usize, required: bool) -> Option<Done> {
        let mut first = true;
        let mut after_expr = false;
        while !self.eof() && !self.at(R_BRACE) && !self.at_outer_closer() && !self.resync(errors) {
            if self.eat(SEMI) {
                after_expr = false;
                continue;
            }
            if self.current().is_closer() {
                self.error_bump(Code::E0104, "`}`");
                continue;
            }
            let before = self.progress();
            let dangling = after_expr && self.newline() && self.at(MINUS);
            let at = self.span();
            let statement = self.statement(first);
            match statement {
                Stmt::Key(key) if !required => return Some(key),
                Stmt::Key(key) => {
                    let colon = self.span();
                    self.report(Code::E0131, colon, None);
                    let entry = self.precede(key);
                    self.bump();
                    self.expr();
                    self.done(entry, MAP_ENTRY);
                }
                Stmt::Expr(kind) if dangling && kind == PREFIX_EXPR => {
                    self.report(Code::W0040, at, None);
                }
                _ => {}
            }
            after_expr = matches!(statement, Stmt::Expr(_));
            first = false;
            if self.progress() == before {
                self.error_bump(Code::E0112, "a statement");
            } else if !matches!(self.current(), SEMI | R_BRACE | EOF | COMMA) && !self.newline() {
                if self.starts_expr() {
                    self.error(Code::E0200);
                } else {
                    self.expected(Code::E0103, "a new line or `;`");
                }
            } else if self.at(COMMA) {
                self.error_bump(Code::E0100, "a new line or `;`");
            }
        }
        None
    }

    fn statement(&mut self, first: bool) -> Stmt {
        if self.at(AT) {
            return self.attributed();
        }
        if self.starts_local_item() {
            self.item();
            return Stmt::Other;
        }
        let m = self.start();
        match self.current() {
            KW_LET => self.let_statement(),
            KW_VAR if self.declares() => self.let_statement(),
            _ => {
                let Some(expr) = self.statement_expr() else {
                    self.abandon(m);
                    return Stmt::Other;
                };
                if first && self.at(COLON) && !self.newline() {
                    self.abandon(m);
                    return Stmt::Key(expr);
                }
                self.done(m, EXPR_STMT);
                return Stmt::Expr(expr.kind);
            }
        }
        self.done(m, LET_STMT);
        Stmt::Other
    }

    /// `@name` starts an attribute when a statement keyword or item follows.
    fn attributed(&mut self) -> Stmt {
        let mark = self.checkpoint();
        let m = self.start();
        self.attrs();
        let statement = matches!(
            self.current(),
            KW_LET
                | KW_VAR
                | KW_IF
                | KW_MATCH
                | KW_FOR
                | KW_WHILE
                | KW_LOOP
                | KW_WITH
                | KW_SCOPE
                | KW_SPAWN
                | KW_UNSAFE
                | KW_COMPTIME
        );
        if self.starts_local_item() {
            self.rollback(mark);
            self.item();
            return Stmt::Other;
        }
        if matches!(self.current(), KW_LET | KW_VAR) {
            self.let_statement();
            self.done(m, LET_STMT);
        } else if statement {
            self.statement_expr();
            self.done(m, EXPR_STMT);
        } else if !self.newline() && self.starts_operand() {
            self.error(Code::E0261);
            self.statement_expr();
            self.done(m, EXPR_STMT);
        } else {
            self.rollback(mark);
            let m = self.start();
            self.statement_expr();
            self.done(m, EXPR_STMT);
        }
        Stmt::Other
    }

    /// An expression that cannot also continue a built-in call.
    fn starts_operand(&self) -> bool {
        let continues = matches!(
            self.current(),
            MINUS | DOT | L_PAREN | L_BRACKET | DOT2 | PIPE
        );
        self.starts_expr() && !continues
    }

    fn starts_local_item(&self) -> bool {
        match self.current() {
            KW_FN | KW_STRUCT | KW_CLASS | KW_ENUM | KW_TRAIT | KW_EXTEND | KW_CONST
            | KW_STATIC | KW_TYPE | KW_IMPORT | KW_INCLUDE | KW_PUB | KW_EXTERN | KW_NOSUSPEND => {
                true
            }
            KW_UNSAFE => self.nth(1) != L_BRACE,
            _ => false,
        }
    }

    fn statement_expr(&mut self) -> Option<Done> {
        self.marker_allowed();
        self.expr()
    }

    /// Whether `var` declares: a top level `=` or `:` comes before the end.
    fn declares(&self) -> bool {
        let start = self.position();
        let mut depth = 0i32;
        for index in start + 1..start + VAR_SCAN {
            if depth == 0 && index > start + 1 && self.breaks(index) {
                return false;
            }
            match self.kind_at(index) {
                L_PAREN | L_BRACKET | L_BRACE => depth += 1,
                R_PAREN | R_BRACKET | R_BRACE if depth == 0 => return false,
                R_PAREN | R_BRACKET | R_BRACE => depth -= 1,
                EQ | COLON if depth == 0 => return true,
                SEMI if depth == 0 => return false,
                EOF => return false,
                _ => {}
            }
        }
        false
    }

    fn let_statement(&mut self) {
        self.bump();
        self.pattern();
        if self.at(DOT) && !self.newline() {
            let at = self.span();
            let label = "assignment needs no marker".to_string();
            self.report(Code::E0111, at, Some(label));
            self.bump();
            self.name_ref();
        }
        if self.eat(COLON) {
            self.ty();
        }
        if self.eat(EQ) {
            self.expr();
        }
        if self.eat(KW_ELSE) {
            self.block();
        }
    }
}
