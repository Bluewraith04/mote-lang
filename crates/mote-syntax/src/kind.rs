//! Kinds of tokens and tree nodes.

macro_rules! kinds {
    ($($name:ident)*) => {
        /// Kind of a token or node.
        #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        #[repr(u16)]
        pub enum SyntaxKind { $($name),* }

        impl SyntaxKind {
            pub const ALL: &[SyntaxKind] = &[$(SyntaxKind::$name),*];
        }
    };
}

kinds! {
    // Trivia.
    WHITESPACE NEWLINE LINE_COMMENT BLOCK_COMMENT DOC_COMMENT INNER_DOC_COMMENT
    BOM SHEBANG BACKSLASH_CONT STRAY_CR
    // Literals and names.
    INT FLOAT CHAR STRING BYTE_STRING RAW_STRING FSTRING_START FSTRING_TEXT
    FORMAT_SPEC FSTRING_END IDENT UNDERSCORE
    // Keywords.
    KW_AS KW_BREAK KW_CLASS KW_COMPTIME KW_CONST KW_CONTINUE KW_DYN KW_ELSE
    KW_ENUM KW_EXTEND KW_EXTERN KW_FALSE KW_FN KW_FOR KW_IF KW_IMPORT KW_IN
    KW_INCLUDE KW_LET KW_LOOP KW_MATCH KW_NOSUSPEND KW_NULL KW_MOVE KW_PUB
    KW_RETURN KW_SCOPE KW_SELF KW_SELF_TYPE KW_SPAWN KW_STATIC KW_STRUCT
    KW_SUPER KW_TRAIT KW_TRUE KW_TYPE KW_UNSAFE KW_VAR KW_WHERE KW_WHILE KW_WITH
    // Punctuation.
    PLUS MINUS STAR SLASH PERCENT AMP PIPE CARET TILDE BANG SHL SHR AMP2 PIPE2
    EQ2 NEQ LT LE GT GE EQ PLUS_EQ MINUS_EQ STAR_EQ SLASH_EQ PERCENT_EQ AMP_EQ
    PIPE_EQ CARET_EQ SHL_EQ SHR_EQ QUESTION2 QUESTION2_EQ QUESTION QUESTION_DOT
    DOT2 DOT2_EQ DOT COMMA SEMI COLON ARROW FAT_ARROW AT AT2 HASH L_PAREN
    R_PAREN L_BRACKET R_BRACKET L_BRACE R_BRACE
    UNKNOWN MISSING EOF
    // Nodes.
    SOURCE_FILE ATTR FILE_ATTR ATTR_ARG VISIBILITY NAME NAME_REF PARAM_DEFAULT
    NAMED_ARG MAP_EXPR MAP_ENTRY QUAL_PATH_TYPE COND_CHAIN FSPEC_INTERP
    FN_ITEM PARAM_LIST PARAM SELF_PARAM RET_TYPE
    STRUCT_ITEM FIELD_LIST FIELD TUPLE_FIELD_LIST TUPLE_FIELD
    CLASS_ITEM CLASS_FIELD_LIST CLASS_FIELD
    ENUM_ITEM VARIANT_LIST VARIANT VARIANT_FIELDS VARIANT_DISCR
    TRAIT_ITEM TRAIT_MEMBER_LIST ASSOC_TYPE ASSOC_CONST
    EXTEND_ITEM EXTEND_MEMBER_LIST CONST_ITEM STATIC_ITEM TYPE_ITEM
    IMPORT_ITEM IMPORT_TREE IMPORT_PATH IMPORT_LIST INCLUDE_ITEM INCLUDE_MEMBER
    GENERIC_PARAM_LIST GENERIC_PARAM CONST_GENERIC_PARAM WHERE_CLAUSE
    WHERE_PRED BOUND_LIST BOUND CALLABLE_BOUND
    PATH_TYPE PATH_SEGMENT GENERIC_ARG_LIST GENERIC_ARG ASSOC_BINDING
    CONST_ARG TUPLE_TYPE ARRAY_TYPE FN_TYPE DYN_TYPE OPTION_TYPE INFER_TYPE
    PAREN_TYPE
    BLOCK LET_STMT EXPR_STMT EMPTY_STMT
    LITERAL PATH_EXPR TUPLE_EXPR ARRAY_EXPR REPEAT_EXPR PAREN_EXPR STRUCT_LIT
    STRUCT_LIT_FIELD STRUCT_LIT_BASE CLOSURE CLOSURE_PARAM IF_EXPR LET_COND
    MATCH_EXPR MATCH_ARM MATCH_GUARD LOOP_EXPR WHILE_EXPR FOR_EXPR WITH_EXPR
    WITH_BINDING SCOPE_EXPR SPAWN_EXPR COMPTIME_EXPR UNSAFE_EXPR RETURN_EXPR
    BREAK_EXPR CONTINUE_EXPR LABEL BUILTIN_CALL CALL_EXPR ARG_LIST METHOD_CALL
    FIELD_EXPR INDEX_EXPR TRY_EXPR UNWRAP_EXPR OPT_CHAIN_EXPR BINARY_EXPR
    PREFIX_EXPR CAST_EXPR RANGE_EXPR ASSIGN_EXPR MARKED_EXPR
    FSTRING_EXPR FSTRING_PART FSTRING_INTERP
    IDENT_PAT WILDCARD_PAT LITERAL_PAT RANGE_PAT PATH_PAT TUPLE_STRUCT_PAT
    STRUCT_PAT FIELD_PAT TUPLE_PAT SLICE_PAT REST_PAT OR_PAT BIND_AT_PAT
    INFERRED_VARIANT_PAT
    ERROR
}

use SyntaxKind::*;

macro_rules! keywords {
    ($($text:literal $kind:ident)*) => {
        const KEYWORDS: &[(&str, SyntaxKind)] = &[$(($text, $kind)),*];

        fn keyword_of(text: &str) -> Option<SyntaxKind> {
            match text {
                $($text => Some($kind),)*
                _ => None,
            }
        }
    };
}

keywords! {
    "as" KW_AS
    "break" KW_BREAK
    "class" KW_CLASS
    "comptime" KW_COMPTIME
    "const" KW_CONST
    "continue" KW_CONTINUE
    "dyn" KW_DYN
    "else" KW_ELSE
    "enum" KW_ENUM
    "extend" KW_EXTEND
    "extern" KW_EXTERN
    "false" KW_FALSE
    "fn" KW_FN
    "for" KW_FOR
    "if" KW_IF
    "import" KW_IMPORT
    "in" KW_IN
    "include" KW_INCLUDE
    "let" KW_LET
    "loop" KW_LOOP
    "match" KW_MATCH
    "nosuspend" KW_NOSUSPEND
    "null" KW_NULL
    "move" KW_MOVE
    "pub" KW_PUB
    "return" KW_RETURN
    "scope" KW_SCOPE
    "self" KW_SELF
    "Self" KW_SELF_TYPE
    "spawn" KW_SPAWN
    "static" KW_STATIC
    "struct" KW_STRUCT
    "super" KW_SUPER
    "trait" KW_TRAIT
    "true" KW_TRUE
    "type" KW_TYPE
    "unsafe" KW_UNSAFE
    "var" KW_VAR
    "where" KW_WHERE
    "while" KW_WHILE
    "with" KW_WITH
}

impl SyntaxKind {
    /// The keyword spelled `text`.
    pub fn keyword(text: &str) -> Option<SyntaxKind> {
        keyword_of(text)
    }

    pub fn is_keyword(self) -> bool {
        (KW_AS..=KW_WITH).contains(&self)
    }

    /// A name, or a keyword where only a name can stand.
    pub fn is_word(self) -> bool {
        self == IDENT || self.is_keyword()
    }

    pub fn is_trivia(self) -> bool {
        self <= STRAY_CR
    }

    pub fn is_literal(self) -> bool {
        matches!(
            self,
            INT | FLOAT | CHAR | STRING | BYTE_STRING | RAW_STRING | KW_TRUE | KW_FALSE | KW_NULL
        )
    }

    pub fn is_closer(self) -> bool {
        matches!(self, R_PAREN | R_BRACKET | R_BRACE)
    }

    pub fn is_assign(self) -> bool {
        (EQ..=SHR_EQ).contains(&self) || self == QUESTION2_EQ
    }

    /// The text of a punctuation or keyword kind, for messages.
    pub fn text(self) -> &'static str {
        const PUNCT: &[(SyntaxKind, &str)] = &[
            (L_PAREN, "("),
            (R_PAREN, ")"),
            (L_BRACKET, "["),
            (R_BRACKET, "]"),
            (L_BRACE, "{"),
            (R_BRACE, "}"),
            (COMMA, ","),
            (COLON, ":"),
            (SEMI, ";"),
            (EQ, "="),
            (GT, ">"),
            (LT, "<"),
            (FAT_ARROW, "=>"),
            (ARROW, "->"),
            (PIPE, "|"),
            (DOT, "."),
        ];
        PUNCT
            .iter()
            .find(|p| p.0 == self)
            .map(|p| p.1)
            .or_else(|| KEYWORDS.iter().find(|k| k.1 == self).map(|k| k.0))
            .unwrap_or("token")
    }
}
