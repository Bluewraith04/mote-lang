//! Files, items and their members.

use mote_base::Code;

use super::{Done, Lines, Marker, Parser};
use crate::kind::SyntaxKind::{self, *};
use crate::messages::diag;

/// Where a function or member is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    File,
    Trait,
    Conformance,
    Inherent,
    Include,
}

impl Parser<'_> {
    pub(crate) fn file(&mut self) {
        while self.at(AT2) {
            self.file_attr();
            self.end_of_entry();
        }
        self.items();
    }

    pub(crate) fn items(&mut self) {
        while !self.eof() {
            if self.eat(SEMI) {
                continue;
            }
            let before = self.progress();
            if self.at(AT2) {
                self.error(Code::E0250);
                self.file_attr();
            } else {
                self.item();
            }
            if self.progress() == before {
                self.skip_to_item();
            } else {
                self.end_of_entry();
            }
        }
    }

    fn skip_to_item(&mut self) {
        self.expected(Code::E0101, "an item");
        let m = self.start();
        self.bump();
        while !self.eof() && !(self.newline() && self.at_item_keyword()) {
            self.bump();
        }
        self.done(m, ERROR);
    }

    /// Items and file attributes end at a line break or `;`.
    fn end_of_entry(&mut self) {
        if !self.eat(SEMI) && !self.eof() && !self.newline() {
            self.expected(Code::E0103, "a new line");
        }
    }

    fn file_attr(&mut self) {
        let m = self.start();
        self.bump();
        self.name_ref();
        if self.at(L_PAREN) {
            self.attr_args();
        }
        self.done(m, FILE_ATTR);
    }

    pub(crate) fn attrs(&mut self) {
        while self.at(AT) {
            let m = self.start();
            self.bump();
            if self.at(L_PAREN) && !self.newline() {
                self.user_args();
            } else {
                self.name_ref();
                if self.at(L_PAREN) && !self.newline() {
                    self.attr_args();
                }
            }
            self.done(m, ATTR);
        }
    }

    /// `[ .. ]` of literals. A list inside one is read here and rejected by
    /// the checker.
    fn attr_list(&mut self) {
        self.separated(R_BRACKET, |p| {
            if p.at(L_BRACKET) {
                p.attr_list();
                true
            } else {
                p.literal().is_some()
            }
        });
    }

    /// The `key` and `key = value` entries of `@(..)`.
    fn user_args(&mut self) {
        self.separated(R_PAREN, |p| {
            if !p.current().is_word() {
                return false;
            }
            let m = p.start();
            p.attr_path(false);
            if p.eat(EQ) {
                if p.at(L_BRACKET) {
                    p.attr_list();
                } else if p.literal().is_none() {
                    p.expected(Code::E0100, "a literal or a list");
                }
            }
            p.done(m, ATTR_ARG);
            true
        });
    }

    fn attr_args(&mut self) {
        self.separated(R_PAREN, |p| {
            let m = p.start();
            match p.current() {
                AT => p.attrs(),
                L_BRACKET => p.attr_list(),
                k if k.is_literal() => {
                    p.literal();
                }
                k if k.is_word() => {
                    if p.nth(1) == EQ {
                        p.name_ref();
                        p.bump();
                        if p.at(L_BRACKET) {
                            p.attr_list();
                        } else {
                            p.literal();
                        }
                    } else {
                        p.attr_path(true);
                    }
                }
                _ => {
                    p.abandon(m);
                    return false;
                }
            }
            p.done(m, ATTR_ARG);
            true
        });
    }

    /// A dotted path or a hyphenated lint name.
    fn attr_path(&mut self, hyphens: bool) {
        let m = self.start();
        self.bump_as(IDENT);
        while (self.at(DOT) || hyphens && self.at(MINUS)) && self.nth(1).is_word() {
            self.bump();
            self.bump_as(IDENT);
        }
        self.done(m, NAME_REF);
    }

    pub(crate) fn name(&mut self) {
        if self.at(IDENT) {
            let m = self.start();
            self.bump();
            self.done(m, NAME);
        } else {
            self.expected(Code::E0100, "a name");
        }
    }

    /// A position where a keyword is also a name.
    pub(crate) fn name_ref(&mut self) {
        if self.current().is_word() {
            let m = self.start();
            self.bump_as(IDENT);
            self.done(m, NAME_REF);
        } else {
            self.expected(Code::E0100, "a name");
        }
    }

    fn visibility(&mut self) -> bool {
        if !self.at(KW_PUB) {
            return false;
        }
        let m = self.start();
        self.bump();
        if self.at(L_PAREN) {
            self.bump();
            if self.current_text() == "pkg" {
                self.bump();
            } else {
                self.expected(Code::E0100, "`pkg`");
            }
            self.expect(R_PAREN);
        }
        self.done(m, VISIBILITY);
        true
    }

    /// One item with its attributes, or nothing if none starts here.
    pub(crate) fn item(&mut self) -> Option<Done> {
        let m = self.start();
        let start = self.position();
        self.attrs();
        self.visibility();
        let kind = match self.item_body() {
            Some(kind) => kind,
            None => {
                if self.position() == start {
                    self.abandon(m);
                    return None;
                }
                self.expected(Code::E0101, "an item");
                ERROR
            }
        };
        Some(self.done(m, kind))
    }

    /// The item after its attributes and visibility, if one starts here.
    fn item_body(&mut self) -> Option<SyntaxKind> {
        Some(match self.current() {
            KW_FN | KW_NOSUSPEND | KW_EXTERN => self.function(Owner::File),
            KW_UNSAFE => match self.nth(1) {
                KW_TRAIT => self.trait_body(),
                KW_EXTEND => self.extend_body(),
                _ => self.function(Owner::File),
            },
            KW_TRAIT => self.trait_body(),
            KW_EXTEND => self.extend_body(),
            KW_STRUCT => self.struct_body(),
            KW_CLASS => self.class_body(),
            KW_ENUM => self.enum_body(),
            KW_CONST => {
                self.constant(true);
                CONST_ITEM
            }
            KW_STATIC => {
                self.bump();
                self.eat(KW_VAR);
                self.constant_rest(true);
                STATIC_ITEM
            }
            KW_TYPE => self.type_alias(),
            KW_IMPORT => {
                self.bump();
                self.import_tree();
                IMPORT_ITEM
            }
            KW_INCLUDE => self.include_body(),
            _ => return None,
        })
    }

    fn type_alias(&mut self) -> SyntaxKind {
        self.bump();
        self.name();
        self.generics();
        self.expect(EQ);
        self.ty();
        TYPE_ITEM
    }

    /// Qualifiers, signature and body of a function. In an include block a
    /// function without a body is a foreign member.
    fn function(&mut self, owner: Owner) -> SyntaxKind {
        let mut seen = Vec::new();
        // `nosuspend` belongs to function types; here it is dropped.
        while matches!(self.current(), KW_EXTERN | KW_UNSAFE | KW_NOSUSPEND) {
            let kind = self.current();
            if kind == KW_NOSUSPEND {
                let at = self.span();
                let label = "`nosuspend` is written only on function types";
                let error =
                    diag(Code::E0100, at, Some(label.into())).suggest_machine(at, "remove it", "");
                self.push_error(at.lo(), error);
                self.skip_one();
                continue;
            }
            if seen.contains(&kind) {
                self.error(Code::E0253);
            }
            if kind == KW_EXTERN && owner == Owner::Include {
                self.report(
                    Code::E0101,
                    self.span(),
                    Some("`extern` is not written in an include block".into()),
                );
            }
            seen.push(kind);
            self.bump();
            if kind == KW_EXTERN {
                self.expect(STRING);
            }
        }
        if !self.expect(KW_FN) {
            return ERROR;
        }
        if self.current().is_word() {
            let m = self.start();
            self.bump_as(IDENT);
            self.done(m, NAME);
        } else {
            self.expected(Code::E0100, "a name");
        }
        self.generics();
        if self.at(L_PAREN) {
            self.params();
        } else {
            self.expected(Code::E0100, "`(`");
        }
        if self.at(ARROW) {
            let m = self.start();
            self.bump();
            self.ty();
            self.done(m, RET_TYPE);
        }
        self.where_clause();
        if self.at(L_BRACE) {
            self.block();
        } else if owner == Owner::Include {
            return INCLUDE_MEMBER;
        } else if owner != Owner::Trait {
            if self.newline() || self.eof() || self.at(R_BRACE) || self.at(SEMI) {
                self.error(Code::E0255);
            } else {
                self.expected(Code::E0100, "a body");
            }
        }
        FN_ITEM
    }

    fn params(&mut self) {
        let m = self.start();
        let mut first = true;
        self.separated(R_PAREN, |p| {
            let param = p.start();
            p.attrs();
            if matches!(p.current(), KW_VAR | KW_MOVE) {
                p.bump();
            }
            let kind = match p.current() {
                KW_SELF => {
                    if !first {
                        p.error(Code::E0254);
                    }
                    p.bump();
                    if p.eat(COLON) {
                        p.ty();
                    }
                    SELF_PARAM
                }
                IDENT => {
                    p.name();
                    p.expect(COLON);
                    p.ty();
                    if p.at(EQ) {
                        let default = p.start();
                        p.bump();
                        p.expr();
                        p.done(default, PARAM_DEFAULT);
                    }
                    PARAM
                }
                _ => {
                    p.abandon(param);
                    return false;
                }
            };
            p.done(param, kind);
            first = false;
            true
        });
        self.done(m, PARAM_LIST);
    }

    pub(crate) fn generics(&mut self) {
        if !self.at(LT) {
            return;
        }
        let m = self.start();
        self.open(GT, Lines::Ignored);
        while !self.eof() && !self.current_text().starts_with('>') {
            let param = self.start();
            if self.eat(KW_CONST) {
                self.name();
                self.expect(COLON);
                self.ty();
                if self.eat(EQ) {
                    self.const_arg();
                }
                self.done(param, CONST_GENERIC_PARAM);
            } else if self.at(IDENT) {
                self.name();
                if self.eat(COLON) {
                    self.bounds();
                }
                if self.eat(EQ) {
                    self.ty();
                }
                self.done(param, GENERIC_PARAM);
            } else {
                self.abandon(param);
                break;
            }
            if !self.eat(COMMA) {
                break;
            }
        }
        self.close();
        self.done(m, GENERIC_PARAM_LIST);
    }

    pub(crate) fn where_clause(&mut self) {
        if !self.at(KW_WHERE) {
            return;
        }
        let m = self.start();
        self.bump();
        loop {
            if self.at(L_BRACE) && self.braces_are_a_constraint() {
                let pred = self.start();
                self.const_arg();
                self.done(pred, WHERE_PRED);
            } else if matches!(
                self.current(),
                IDENT | KW_SELF_TYPE | KW_SUPER | KW_SELF | L_PAREN | L_BRACKET | KW_FN | KW_DYN
            ) {
                let pred = self.start();
                self.ty();
                self.expect(COLON);
                self.bounds();
                self.done(pred, WHERE_PRED);
            } else {
                break;
            }
            if !self.eat(COMMA) {
                break;
            }
        }
        self.done(m, WHERE_CLAUSE);
    }

    /// Whether the braces here hold a condition on const parameters, which
    /// more of the clause or the body follows.
    fn braces_are_a_constraint(&self) -> bool {
        let mut depth = 0usize;
        for at in 0.. {
            match self.nth(at) {
                L_BRACE => depth += 1,
                R_BRACE => depth -= 1,
                EOF => break,
                _ => {}
            }
            if depth == 0 {
                return matches!(self.nth(at + 1), L_BRACE | COMMA);
            }
        }
        false
    }

    /// The braces of a block or member list.
    pub(crate) fn braces_of(&mut self, kind: SyntaxKind, conformance: bool) {
        match kind {
            FIELD_LIST => self.body(kind, |p| p.field(false)),
            CLASS_FIELD_LIST => self.body(kind, |p| p.field(true)),
            VARIANT_LIST => self.body(kind, Parser::variant),
            TRAIT_MEMBER_LIST => self.body(kind, |p| p.member(Owner::Trait)),
            EXTEND_MEMBER_LIST => {
                let owner = if conformance {
                    Owner::Conformance
                } else {
                    Owner::Inherent
                };
                self.body(kind, |p| p.member(owner));
            }
            _ => self.block(),
        }
    }

    /// A braced list of members, one per line or separated.
    fn body(&mut self, kind: SyntaxKind, mut member: impl FnMut(&mut Self) -> bool) {
        if !self.at(L_BRACE) {
            self.expected(Code::E0100, "`{`");
            return;
        }
        let m = self.start();
        let errors = self.error_count();
        self.open(R_BRACE, Lines::Matter);
        while !self.eof() && !self.at(R_BRACE) && !self.at_outer_closer() && !self.resync(errors) {
            if self.eat(COMMA) || self.eat(SEMI) {
                continue;
            }
            let before = self.progress();
            let parsed = member(self);
            if !parsed || self.progress() == before {
                self.error_bump(Code::E0100, "a member");
            } else if !matches!(self.current(), COMMA | SEMI | R_BRACE | EOF) && !self.newline() {
                self.expected(Code::E0103, "`,` or a new line");
            }
        }
        self.close();
        self.done(m, kind);
    }

    fn struct_body(&mut self) -> SyntaxKind {
        self.bump();
        self.name();
        self.generics();
        self.where_clause();
        if self.at(L_BRACE) {
            self.body(FIELD_LIST, |p| p.field(false));
        } else if self.at(L_PAREN) && !self.newline() {
            let m = self.start();
            self.separated(R_PAREN, |p| {
                let field = p.start();
                p.attrs();
                p.visibility();
                p.ty();
                p.done(field, TUPLE_FIELD);
                true
            });
            self.done(m, TUPLE_FIELD_LIST);
        }
        STRUCT_ITEM
    }

    fn field(&mut self, class: bool) -> bool {
        if !matches!(self.current(), AT | KW_PUB | KW_VAR | IDENT) {
            return false;
        }
        let m = self.start();
        self.attrs();
        self.visibility();
        if class {
            self.eat(KW_VAR);
        }
        self.name();
        self.expect(COLON);
        self.ty();
        if self.eat(EQ) {
            self.expr();
        }
        self.done(m, if class { CLASS_FIELD } else { FIELD });
        true
    }

    fn class_body(&mut self) -> SyntaxKind {
        self.bump();
        self.name();
        self.generics();
        self.where_clause();
        if self.eat(COLON) {
            self.bounds();
        }
        self.body(CLASS_FIELD_LIST, |p| p.field(true));
        CLASS_ITEM
    }

    fn enum_body(&mut self) -> SyntaxKind {
        self.bump();
        self.name();
        self.generics();
        self.where_clause();
        self.body(VARIANT_LIST, Parser::variant);
        ENUM_ITEM
    }

    fn variant(&mut self) -> bool {
        if !matches!(self.current(), AT | IDENT) {
            return false;
        }
        let m = self.start();
        self.attrs();
        if self.at(IDENT) {
            let first = self.current_text().trim_start_matches('`').chars().next();
            if !first.is_some_and(char::is_uppercase) {
                self.error(Code::E0263);
            }
        }
        self.name();
        if self.at(L_PAREN) && !self.newline() {
            let fields = self.start();
            self.separated(R_PAREN, |p| {
                p.ty();
                true
            });
            self.done(fields, VARIANT_FIELDS);
        } else if self.at(L_BRACE) {
            let fields = self.start();
            self.separated(R_BRACE, |p| {
                if !p.at(IDENT) {
                    return false;
                }
                let field = p.start();
                p.name();
                p.expect(COLON);
                p.ty();
                p.done(field, FIELD);
                true
            });
            self.done(fields, VARIANT_FIELDS);
        } else if self.at(EQ) {
            let value = self.start();
            self.bump();
            self.expr();
            self.done(value, VARIANT_DISCR);
        }
        self.done(m, VARIANT);
        true
    }

    /// `const` or `static` with its type and value.
    fn constant(&mut self, needs_value: bool) {
        self.bump();
        self.constant_rest(needs_value);
    }

    fn constant_rest(&mut self, needs_value: bool) {
        self.name();
        self.expect(COLON);
        self.ty();
        if self.eat(EQ) {
            self.expr();
        } else if needs_value {
            self.expected(Code::E0100, "`=` and a value");
        }
    }

    fn trait_body(&mut self) -> SyntaxKind {
        self.eat(KW_UNSAFE);
        self.bump();
        self.name();
        self.generics();
        if self.eat(COLON) {
            self.bounds();
        }
        self.where_clause();
        self.body(TRAIT_MEMBER_LIST, |p| p.member(Owner::Trait));
        TRAIT_ITEM
    }

    fn extend_body(&mut self) -> SyntaxKind {
        self.eat(KW_UNSAFE);
        self.bump();
        self.generics();
        self.ty();
        let owner = if self.eat(COLON) {
            self.path_type();
            Owner::Conformance
        } else {
            Owner::Inherent
        };
        self.where_clause();
        self.body(EXTEND_MEMBER_LIST, |p| p.member(owner));
        EXTEND_ITEM
    }

    fn member(&mut self, owner: Owner) -> bool {
        if !matches!(
            self.current(),
            AT | KW_PUB | KW_FN | KW_NOSUSPEND | KW_UNSAFE | KW_EXTERN | KW_TYPE | KW_CONST
        ) {
            return false;
        }
        let m = self.start();
        self.attrs();
        if self.at(KW_PUB) && owner == Owner::Trait {
            self.error(Code::E0252);
        }
        self.visibility();
        let kind = match self.current() {
            KW_TYPE => {
                self.bump();
                self.name();
                if owner == Owner::Trait {
                    if self.eat(COLON) {
                        self.bounds();
                    }
                    if self.eat(EQ) {
                        self.ty();
                    }
                } else {
                    self.expect(EQ);
                    self.ty();
                }
                ASSOC_TYPE
            }
            KW_CONST => {
                self.constant(owner != Owner::Trait);
                ASSOC_CONST
            }
            _ => self.function(owner),
        };
        self.done(m, kind);
        true
    }

    fn import_tree(&mut self) {
        let m = self.start();
        let path = self.start();
        let mut keyword = None;
        loop {
            if self.current().is_word() {
                keyword = (self.current().is_keyword()
                    && !matches!(self.current(), KW_SUPER | KW_SELF))
                .then(|| self.span());
                self.name_ref();
            } else {
                self.expected(Code::E0100, "a name");
                break;
            }
            if self.at(DOT) && self.nth(1) != L_BRACE && self.nth(1) != STAR {
                self.bump();
            } else {
                break;
            }
        }
        self.done(path, IMPORT_PATH);
        if self.at(DOT) && self.nth(1) == STAR {
            self.bump();
            self.error_bump(Code::E0120, "a name or `{`");
        } else if self.at(DOT) && self.nth(1) == L_BRACE {
            self.bump();
            let list = self.start();
            self.separated(R_BRACE, |p| {
                if !p.current().is_word() && !p.at(STAR) {
                    return false;
                }
                if p.at(STAR) {
                    p.error_bump(Code::E0120, "a name");
                } else {
                    p.import_tree();
                }
                true
            });
            self.done(list, IMPORT_LIST);
        } else if self.eat(KW_AS) {
            if !self.eat(UNDERSCORE) {
                self.name();
            }
        } else if let Some(at) = keyword {
            self.report(Code::E0021, at, None);
        }
        self.done(m, IMPORT_TREE);
    }

    fn include_body(&mut self) -> SyntaxKind {
        self.bump();
        let mode = matches!(
            self.current_text(),
            "dynamic" | "static" | "system" | "host"
        );
        if mode {
            self.bump();
        } else {
            self.expected(Code::E0100, "`dynamic`, `static`, `system` or `host`");
        }
        self.expect(STRING);
        self.expect(KW_AS);
        self.name();
        let m = self.at(L_BRACE);
        if !m {
            self.expected(Code::E0100, "`{`");
            return INCLUDE_ITEM;
        }
        self.open(R_BRACE, Lines::Matter);
        let errors = self.error_count();
        while !self.eof() && !self.at(R_BRACE) && !self.resync(errors) {
            if self.eat(SEMI) {
                continue;
            }
            let before = self.progress();
            let member = self.start();
            self.attrs();
            self.visibility();
            match self.current() {
                KW_STATIC => {
                    self.bump();
                    self.eat(KW_VAR);
                    self.name();
                    self.expect(COLON);
                    self.ty();
                    self.done(member, INCLUDE_MEMBER);
                }
                KW_UNSAFE if matches!(self.nth(1), KW_TRAIT | KW_EXTEND) => {
                    self.not_a_member(member);
                }
                KW_FN | KW_UNSAFE | KW_NOSUSPEND | KW_EXTERN => {
                    let kind = self.function(Owner::Include);
                    self.done(member, kind);
                }
                KW_CONST => {
                    self.constant(true);
                    self.done(member, CONST_ITEM);
                }
                KW_TYPE => {
                    let kind = self.type_alias();
                    self.done(member, kind);
                }
                KW_STRUCT | KW_CLASS | KW_ENUM | KW_TRAIT | KW_EXTEND | KW_IMPORT | KW_INCLUDE => {
                    self.not_a_member(member);
                }
                _ => self.abandon(member),
            }
            if self.progress() == before {
                self.error_bump(Code::E0100, "a member");
            }
        }
        self.close();
        INCLUDE_ITEM
    }

    /// Reports an item that an include block does not hold and parses it.
    fn not_a_member(&mut self, member: Marker) {
        let at = self.span();
        let label = "an include block holds functions, statics, constants and type aliases";
        self.report(Code::E0101, at, Some(label.into()));
        self.item_body();
        self.done(member, ERROR);
    }

    /// A comma separated list from the current opener to `closer`.
    pub(crate) fn separated(&mut self, closer: SyntaxKind, entry: impl FnMut(&mut Self) -> bool) {
        let errors = self.error_count();
        self.open(closer, Lines::Ignored);
        self.entries(closer, errors, entry);
        self.close();
    }

    /// The entries of an open list.
    pub(crate) fn entries(
        &mut self,
        closer: SyntaxKind,
        errors: usize,
        mut entry: impl FnMut(&mut Self) -> bool,
    ) {
        while !self.eof() && !self.at(closer) && !self.at_outer_closer() && !self.resync(errors) {
            let before = self.progress();
            let parsed = entry(self);
            if !parsed || self.progress() == before {
                if self.at(L_BRACE) || self.at(ARROW) || self.at(FAT_ARROW) {
                    break;
                }
                self.error_bump(Code::E0100, "a list entry");
                continue;
            }
            if self.eat(COMMA) {
                continue;
            }
            if self.at(closer)
                || self.current().is_closer()
                || matches!(self.current(), EOF | L_BRACE | ARROW | FAT_ARROW | EQ)
                || self.at_item_keyword()
            {
                break;
            }
            self.expected(Code::E0103, "`,`");
            self.missing();
        }
    }
}
