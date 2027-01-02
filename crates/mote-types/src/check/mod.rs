//! Checks one function: the context, coercions and the final pass over types.

mod array;
mod builtin;
mod call;
mod closure;
mod comptime;
mod control;
mod dropped;
mod dyns;
mod expr;
mod generic;
mod index;
mod iterate;
mod method;
mod obligations;
pub(crate) mod ops;
mod optional;
mod pat;
mod reflect;
mod slice;
pub(crate) mod unsafety;
mod weak;

use std::sync::Arc;

use mote_base::FxHashSet;
use mote_base::{Code, Diag, FileId, Span, Symbol, intern};
use mote_db::Cx;
use mote_syntax::SyntaxNode;
use mote_syntax::ast::{self, AstNode};

use crate::body::{
    BinaryOp, Callee, Expr, ExprId, ExprKind, Literal, LocalId, LoopId, PatId, PatKind, TypedBody,
};
use crate::collect::name_of;
use crate::comptime::ConstValue;
use crate::defs::{Binding, DefMap, Entity};
use crate::generics::{GenericParam, Generics, generics_of};
use crate::infer::{InferTable, VarKind};
use crate::report::{error, node_span, warning};
use crate::sig::{Convention, FnSig, item_signature};
use crate::traits::{Predicate, elaborate, predicates_of};
use crate::ty::{DefId, Ty, TyList};
use crate::{borrow, callable, exhaustive, flow};

/// The deepest type arguments a message writes out.
const NAMED_DEPTH: u32 = 6;

/// What a name in a body's scopes stands for.
#[derive(Clone, Copy)]
enum Entry {
    Local(LocalId),
    /// A binding of a `comptime for`; the index is into `Checker::constants`.
    Constant(usize),
    /// A block import or item; the index is into `Checker::block_imports`.
    Entity(Entity, Option<usize>),
    /// A name of a block that declares items.
    Declared(Binding),
}

struct BlockImport {
    name: Symbol,
    span: Span,
    used: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopKind {
    Loop,
    While,
    /// A `comptime for`; `branches` is the run time branches around it.
    Unroll {
        branches: u32,
    },
    For,
}

/// The type shared by the branches of an `if`, `match` or `loop`.
#[derive(Clone, Copy)]
struct Join {
    expected: Option<Ty>,
    found: Option<Ty>,
    /// Whether a branch can finish.
    reached: bool,
}

impl Join {
    fn new(expected: Option<Ty>) -> Join {
        Join {
            expected,
            found: None,
            reached: false,
        }
    }

    fn result(self) -> Ty {
        match self.expected.or(self.found) {
            Some(ty) if self.reached => ty,
            _ => Ty::Never,
        }
    }
}

struct LoopInfo {
    id: LoopId,
    label: Option<Symbol>,
    kind: LoopKind,
    join: Join,
}

/// Where a value meets a type it must have.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Site {
    /// An argument or an annotated `let`, where a `String` may be borrowed.
    Borrow,
    Plain,
}

/// What a resolved type holds that a body cannot keep.
#[derive(Default)]
struct Flags {
    variable: bool,
}

impl Flags {
    fn of(ty: Ty) -> Flags {
        let mut flags = Flags::default();
        flags.visit(ty, &mut FxHashSet::default());
        flags
    }

    fn visit(&mut self, ty: Ty, seen: &mut FxHashSet<TyList>) {
        match ty {
            Ty::Var(_) => self.variable = true,
            Ty::Adt(_, args) if seen.insert(args) => {
                for &arg in args.as_slice() {
                    mote_base::stack_guard(|| self.visit(arg, seen));
                }
            }
            _ => {}
        }
    }
}

pub(crate) struct Checker<'a, 'db> {
    /// Errors found by evaluating, with spans in their files.
    placed: Vec<mote_base::Diagnostic>,
    /// The values of the `comptime for` bindings in scope.
    constants: Vec<(ConstValue, Ty)>,
    /// The run time branches around the expression being checked.
    branches: u32,
    /// The `break` and `continue` found in copies of `comptime for` bodies,
    /// and whether each is a `break`.
    jumped: Vec<(LoopId, bool)>,
    /// The type arguments of the instance being checked.
    instance: Option<TyList>,
    /// The code being checked is that of one instance.
    replacing: bool,
    /// The `comptime if` conditions and `comptime for` sequences around.
    conditions: u32,
    /// The copies of `comptime for` bodies made so far.
    unrolled: u64,
    /// The `comptime` expressions being checked, outermost first.
    stages: Vec<comptime::Stage>,
    cx: &'a Cx<'db>,
    map: &'a DefMap,
    module: usize,
    file: FileId,
    /// The definition whose body this is.
    def: DefId,
    generics: Arc<Generics>,
    body: TypedBody,
    table: InferTable,
    diags: Vec<Diag>,
    used: Vec<u32>,
    scope: Vec<(Symbol, Entry)>,
    block_imports: Vec<BlockImport>,
    ret: Ty,
    loops: Vec<LoopInfo>,
    next_loop: LoopId,
    depth: u32,
    /// Whether the nesting limit was reported.
    too_deep: bool,
    /// Whether the next expression names a place, so that it is not read.
    raw: bool,
    /// Integer literals under a minus sign.
    negated: FxHashSet<ExprId>,
    /// The bounds in scope, with their supertraits.
    env: Vec<Predicate>,
    /// The bounds still to be shown.
    pending: Vec<obligations::Obligation>,
    /// The nodes of the postfix chain with a `?.` being checked.
    spine: Vec<SyntaxNode>,
    /// The locals that something changes, in the order the changes are met.
    changed: Vec<LocalId>,
    /// The functions without type arguments used as values, with the closure
    /// of each.
    named: Vec<(Callee, ExprId)>,
    /// Its `?.` met so far.
    links: Vec<optional::Link>,
    /// Set while the pattern of a `for` is checked.
    walking: bool,
    /// How many bindings name the place of a `MutRef`.
    aliased: usize,
    /// For each `unsafe` block around, whether it holds an unsafe operation.
    unsafe_blocks: Vec<bool>,
}

/// The body of a function and what it took to check it.
pub(crate) struct Checked {
    pub body: TypedBody,
    pub diags: Vec<Diag>,
    pub imports: Vec<u32>,
    pub placed: Vec<mote_base::Diagnostic>,
}

/// Checks a body; `instance` holds the type arguments of the instance whose
/// dependent branches are checked.
pub(crate) fn check_function(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    root: SyntaxNode,
    instance: Option<TyList>,
) -> Checked {
    let data = map.def(def);
    let signature = item_signature(cx, def);
    let predicates = predicates_of(cx, def);
    let env = elaborate(cx, &predicates.list);
    let mut checker = Checker {
        instance,
        ..Checker::new(
            cx,
            map,
            def,
            data.map_or(0, |d| d.module),
            data.map_or(FileId::from_u32(0), |d| cx.lookup(d.ast).file),
            generics_of(cx, def),
        )
    };
    checker.env = env;
    checker.used.clone_from(&predicates.imports);
    // A `@derivable` body is written for each type that derives it, so what
    // depends on `Self` is left to the instances, as inside `comptime if`.
    if instance.is_none() && crate::derive::marked_derivable(&root) {
        checker.conditions = 1;
    }
    if let Some(signature) = signature.as_fn() {
        if let Some(function) = ast::FnItem::cast(root.clone()) {
            checker.function(&function, signature);
            if checker.table.overflowed {
                checker.too_many_variables(&function);
            }
        } else if let Some(constant) = Constant::cast(root) {
            checker.constant(&constant, signature);
        }
    }
    checker.finish()
}

/// The node of a field, its name and its default.
type DeclaredDefault = (SyntaxNode, Option<(Symbol, Span)>, Option<ast::Expr>);

/// Checks the field defaults of a struct. Each is an expression of its own that
/// sees the names of the module; [`TypedBody::defaults`] has it at the position
/// of its field.
pub(crate) fn check_field_defaults(
    cx: &Cx<'_>,
    map: &DefMap,
    def: DefId,
    root: SyntaxNode,
) -> Checked {
    let data = map.def(def);
    let signature = item_signature(cx, def);
    let predicates = predicates_of(cx, def);
    let mut checker = Checker::new(
        cx,
        map,
        def,
        data.map_or(0, |d| d.module),
        data.map_or(FileId::from_u32(0), |d| cx.lookup(d.ast).file),
        generics_of(cx, def),
    );
    checker.env = elaborate(cx, &predicates.list);
    let declared = signature.as_adt().and_then(|adt| adt.variants.first());
    let Some(declared) = declared else {
        return checker.finish();
    };
    let file = checker.file;
    let fields: Vec<DeclaredDefault> = match ast::ClassItem::cast(root.clone()) {
        Some(class) => class.fields().map_or_else(Vec::new, |list| {
            let fields = list.fields();
            fields
                .map(|f| (f.syntax().clone(), name_of(file, &f), f.default()))
                .collect()
        }),
        None => ast::StructItem::cast(root)
            .and_then(|item| item.fields())
            .map_or_else(Vec::new, |list| {
                let fields = list.fields();
                fields
                    .map(|f| (f.syntax().clone(), name_of(file, &f), f.default()))
                    .collect()
            }),
    };
    for (field, name, value) in fields {
        let Some(value) = value else {
            continue;
        };
        if !checker.admits(&field) {
            continue;
        }
        let Some((name, _)) = name else {
            continue;
        };
        let Some(at) = declared.fields.iter().position(|f| f.name == name) else {
            continue;
        };
        let span = checker.span(value.syntax());
        let ty = checker.normalize(declared.fields[at].ty, span);
        let id = checker.expr(&value, Some(ty));
        let id = checker.coerce(id, ty, Site::Plain);
        checker.body.root = id;
        checker.body.defaults.push((at as u32, id));
    }
    checker.finish()
}

/// Checks an expression written where a type is. It sees `params` and the
/// names of the module.
pub(crate) fn check_constant(
    cx: &Cx<'_>,
    map: &DefMap,
    (def, module, file): (DefId, usize, FileId),
    params: &[GenericParam],
    self_ty: Option<Ty>,
    expr: &ast::Expr,
    wanted: Option<Ty>,
) -> Checked {
    let generics = Arc::new(Generics {
        params: params.to_vec(),
        inherited: 0,
        outer: 0,
        outer_at: 0,
        self_ty,
        imports: Vec::new(),
    });
    let mut checker = Checker::new(cx, map, def, module, file, generics);
    let id = checker.expr(expr, wanted);
    checker.body.root = match wanted {
        Some(wanted) => checker.coerce(id, wanted, Site::Plain),
        None => id,
    };
    checker.finish()
}

impl<'a, 'db> Checker<'a, 'db> {
    fn new(
        cx: &'a Cx<'db>,
        map: &'a DefMap,
        def: DefId,
        module: usize,
        file: FileId,
        generics: Arc<Generics>,
    ) -> Checker<'a, 'db> {
        Checker {
            cx,
            map,
            module,
            file,
            def,
            generics,
            body: TypedBody::default(),
            table: InferTable::new(cx.limits().inference_vars),
            diags: Vec::new(),
            used: Vec::new(),
            scope: Vec::new(),
            block_imports: Vec::new(),
            ret: Ty::Error,
            loops: Vec::new(),
            next_loop: 0,
            depth: 0,
            too_deep: false,
            raw: false,
            negated: FxHashSet::default(),
            env: Vec::new(),
            pending: Vec::new(),
            spine: Vec::new(),
            links: Vec::new(),
            walking: false,
            aliased: 0,
            unsafe_blocks: Vec::new(),
            changed: Vec::new(),
            named: Vec::new(),
            stages: Vec::new(),
            placed: Vec::new(),
            constants: Vec::new(),
            branches: 0,
            jumped: Vec::new(),
            unrolled: 0,
            instance: None,
            replacing: false,
            conditions: 0,
        }
    }
}

use mote_syntax::ast::HasBody;
use mote_syntax::ast::HasName;

impl Checker<'_, '_> {
    fn too_many_variables(&mut self, function: &ast::FnItem) {
        let span = function
            .name()
            .map_or_else(|| self.span(function.syntax()), |n| self.span(n.syntax()));
        self.report(
            Code::E2552,
            span,
            "this body has too many types to infer",
            "A body has a limit of type variables.",
            "split the function or write more types",
        );
    }

    /// Checks the value of an associated constant, a body without parameters.
    fn constant(&mut self, constant: &Constant, signature: &FnSig) {
        if let Some(token) = constant.var_token() {
            self.report(
                Code::E2081,
                crate::report::token_span(self.file, &token),
                "a static cannot be mutable",
                "Shared mutable state is an atomic in a static.",
                "remove `var`",
            );
        }
        let Some(value) = constant.value() else {
            return;
        };
        let span = self.span(value.syntax());
        self.ret = self.normalize(signature.ret, span);
        let ret = self.ret;
        if !crate::comptime::is_static_type(self.cx, ret) {
            let span = constant
                .ty()
                .map_or(span, |written| self.span(written.syntax()));
            let name = self.name_of_ty(ret);
            self.report(
                Code::E2080,
                span,
                format!("a constant cannot have the type `{name}`"),
                "A constant has a type whose values can be put in the program.",
                "use an array, or compute the value at run time",
            );
        }
        let id = self.expr(&value, Some(ret));
        self.body.root = self.coerce(id, ret, Site::Plain);
    }

    fn function(&mut self, function: &ast::FnItem, signature: &FnSig) {
        let span = self.span(function.syntax());
        self.ret = self.normalize(signature.ret, span);
        let list = function.params();
        let written: Vec<ast::Param> = list.iter().flat_map(|l| l.params()).collect();

        // Defaults see the items of the module, not the parameters.
        for (at, (param, sig)) in written.iter().zip(&signature.params).enumerate() {
            let Some(value) = param.default().and_then(|d| d.value()) else {
                continue;
            };
            let ty = self.normalize(sig.ty, span);
            let id = self.expr(&value, Some(ty));
            let id = self.coerce(id, ty, Site::Borrow);
            self.body.defaults.push((at as u32, id));
        }

        if let Some((convention, ty)) = signature.receiver
            && let Some(own) = list.as_ref().and_then(|l| l.self_param())
        {
            let span = self.span(own.syntax());
            let mutable = convention != crate::sig::Convention::Read;
            let ty = self.normalize(ty, span);
            let local = self.local(intern("self"), ty, mutable, span);
            self.body.params.push(local);
            self.scope.push((intern("self"), Entry::Local(local)));
        }
        for (param, sig) in written.iter().zip(&signature.params) {
            let span = param
                .name()
                .map_or_else(|| self.span(param.syntax()), |n| self.span(n.syntax()));
            let mutable = sig.convention != crate::sig::Convention::Read;
            let ty = self.normalize(sig.ty, span);
            let local = self.local(sig.name, ty, mutable, span);
            self.body.params.push(local);
            self.scope.push((sig.name, Entry::Local(local)));
        }

        self.const_constraints(function);
        let Some(block) = function.body() else {
            return;
        };
        let ret = self.ret;
        let root = self.block(&block, Some(ret));
        self.body.root = root;
        let found = self.table.resolve(self.body.expr(root).ty);
        let has_tail = matches!(
            self.body.expr(root).kind,
            ExprKind::Block { tail: Some(_), .. }
        );
        if has_tail {
            self.body.root = self.coerce(root, ret, Site::Plain);
        } else if !matches!(found, Ty::Never | Ty::Error) && !self.table.unify(ret, found) {
            let span = function
                .ret_type()
                .map_or_else(|| self.span(block.syntax()), |r| self.span(r.syntax()));
            let name = self.name_of_ty(ret);
            self.report(
                Code::E2062,
                span,
                format!("the body falls off the end without a `{name}`"),
                "A function with a return type ends in a value of it or never ends.",
                "end with an expression or a `return`",
            );
        }
    }

    /// Whether `@when` keeps a node, reporting what is wrong with its attributes.
    fn admits(&mut self, node: &SyntaxNode) -> bool {
        let (keep, diags) =
            crate::when::admit(crate::config::build_config(self.cx), self.file, node);
        self.diags.extend(diags);
        keep
    }

    fn span(&self, node: &SyntaxNode) -> Span {
        node_span(self.file, node)
    }

    fn report(
        &mut self,
        code: Code,
        span: Span,
        message: impl Into<String>,
        rule: &str,
        help: impl Into<String>,
    ) {
        self.diags.push(error(code, span, message, rule, help));
    }

    fn warn(
        &mut self,
        code: Code,
        span: Span,
        message: impl Into<String>,
        rule: &str,
        help: impl Into<String>,
    ) {
        self.diags.push(warning(code, span, message, rule, help));
    }

    fn unsupported(&mut self, span: Span, what: &str) {
        self.diags.push(crate::report::unsupported(span, what));
    }

    fn local(&mut self, name: Symbol, ty: Ty, mutable: bool, span: Span) -> LocalId {
        self.body.locals.push(crate::body::Local {
            name,
            ty,
            mutable,
            deferred: false,
            scoped: false,
            span,
        });
        self.body.locals.len() as u32 - 1
    }

    fn push(&mut self, ty: Ty, span: Span, kind: ExprKind) -> ExprId {
        self.body.exprs.push(Expr { ty, span, kind });
        self.body.exprs.len() as u32 - 1
    }

    fn poison(&mut self, span: Span) -> ExprId {
        self.push(Ty::Error, span, ExprKind::Error)
    }

    fn ty_of(&self, id: ExprId) -> Ty {
        self.table.resolve(self.body.expr(id).ty)
    }

    fn name_of_ty(&self, ty: Ty) -> String {
        self.name_within(ty, NAMED_DEPTH)
    }

    /// [`Self::name_of_ty`], with `..` for arguments nested deeper than `depth`.
    fn name_within(&self, ty: Ty, depth: u32) -> String {
        match self.table.resolve(ty) {
            Ty::Null => "Null".into(),
            Ty::Never => "Never".into(),
            Ty::Bool => "Bool".into(),
            Ty::Char => "Char".into(),
            Ty::Int(int) => int.name().into(),
            Ty::Float(crate::ty::FloatTy::F32) => "Float32".into(),
            Ty::Float(crate::ty::FloatTy::F64) => "Float".into(),
            Ty::String => "String".into(),
            Ty::StrSlice => "StrSlice".into(),
            ty @ Ty::Adt(def, args) => {
                if let Some((element, length)) = self.as_array(ty) {
                    let element = self.name_within(element, depth.saturating_sub(1));
                    return format!("[{element}; {}]", self.name_within(length, depth));
                }
                if let Some(inner) = self.as_option(ty) {
                    return match depth.checked_sub(1) {
                        Some(depth) => format!("{}?", self.name_within(inner, depth)),
                        None => "..?".into(),
                    };
                }
                if self.map.is_tuple(def) {
                    let Some(depth) = depth.checked_sub(1) else {
                        return "(..)".into();
                    };
                    let names: Vec<String> = args
                        .as_slice()
                        .iter()
                        .map(|&t| self.name_within(t, depth))
                        .collect();
                    let comma = if names.len() == 1 { "," } else { "" };
                    return format!("({}{comma})", names.join(", "));
                }
                let mut name = self.name_of_def(def).to_string();
                if !args.is_empty() {
                    let inside = match depth.checked_sub(1) {
                        Some(depth) => {
                            let names: Vec<String> = args
                                .as_slice()
                                .iter()
                                .map(|&t| self.name_within(t, depth))
                                .collect();
                            names.join(", ")
                        }
                        None => "..".into(),
                    };
                    name = format!("{name}<{inside}>");
                }
                name
            }
            Ty::Param(at) => self
                .generics
                .params
                .get(at as usize)
                .map_or_else(|| "?".into(), |p| p.name.to_string()),
            var @ Ty::Var(_) => match self.table.kind(var) {
                Some(VarKind::Int) => "{integer}".into(),
                Some(VarKind::Float) => "{float}".into(),
                _ => "_".into(),
            },
            Ty::Proj(assoc, args) => {
                let self_ty = args.as_slice().first().copied().unwrap_or(Ty::Error);
                let of = self.name_within(self_ty, depth.saturating_sub(1));
                format!("{of}.{}", self.name_of_def(assoc))
            }
            Ty::Len(length, _) => length.to_string(),
            Ty::Code(code, _) => code.written(),
            Ty::Expr(op, args) => {
                let operands: Vec<String> = args
                    .as_slice()
                    .iter()
                    .map(|&t| self.name_of_ty(t))
                    .collect();
                let symbol = match op.op {
                    BinaryOp::Add => " + ",
                    BinaryOp::Subtract => " - ",
                    BinaryOp::Multiply => " * ",
                    BinaryOp::Divide => " / ",
                    _ => " % ",
                };
                format!("{{{}}}", operands.join(symbol))
            }
            ty @ (Ty::Fn(..) | Ty::Closure(..)) => {
                let Some(callable) = callable::callable(ty) else {
                    return "{unknown}".into();
                };
                let inner = depth.saturating_sub(1);
                let params: Vec<String> = callable
                    .parameters()
                    .map(|(convention, ty)| {
                        let marker = match convention {
                            Convention::Var => "var ",
                            Convention::Move => "move ",
                            Convention::Read => "",
                        };
                        format!("{marker}{}", self.name_within(ty, inner))
                    })
                    .collect();
                let ret = match self.table.resolve(callable.ret) {
                    Ty::Null => String::new(),
                    ret => format!(" -> {}", self.name_within(ret, inner)),
                };
                let prefix = match ty {
                    Ty::Closure(..) => "closure ",
                    _ if callable.shape & callable::UNSAFE != 0 => "unsafe ",
                    _ => "",
                };
                format!("{prefix}fn({}){ret}", params.join(", "))
            }
            ty @ Ty::Dyn(..) => crate::generics::type_name(self.map, ty),
            Ty::Error => "{unknown}".into(),
        }
    }

    fn name_of_def(&self, def: DefId) -> Symbol {
        self.map.def(def).map_or_else(|| intern("?"), |d| d.name)
    }

    /// Requires the value `id` to have the type `expected`.
    fn coerce(&mut self, id: ExprId, expected: Ty, site: Site) -> ExprId {
        self.coerce_as(id, expected, site, Code::E2001, "mismatched types")
    }

    fn coerce_as(
        &mut self,
        id: ExprId,
        expected: Ty,
        site: Site,
        code: Code,
        message: &str,
    ) -> ExprId {
        let found = self.ty_of(id);
        let expected = self.table.resolve(expected);
        if found == Ty::Never {
            return id;
        }
        if let Some(converted) = self.weak_coercion(id, expected) {
            return converted;
        }
        if let Some(view) = self.coerce_borrow(id, expected, site) {
            return view;
        }
        if let Some(wrapped) = self.wrap(id, expected, site, code, message) {
            return wrapped;
        }
        if let Some(function) = self.closure_as_function(id, expected) {
            return function;
        }
        if self.widens_dyn(found, expected) {
            let span = self.body.expr(id).span;
            return self.push(expected, span, ExprKind::Dyn(id));
        }
        if !self.safe_as_unsafe(found, expected) && !self.table.unify(expected, found) {
            self.mismatch(id, expected, found, code, message);
        }
        id
    }

    /// The expression that gives the value of `id`: a block is not what is
    /// wrong, the expression it ends in is.
    fn value_of(&self, mut id: ExprId) -> ExprId {
        while let ExprKind::Block {
            tail: Some(tail), ..
        } = self.body.expr(id).kind
        {
            id = tail;
        }
        id
    }

    fn value_span(&self, id: ExprId) -> Span {
        self.body.expr(self.value_of(id)).span
    }

    fn mismatch(&mut self, id: ExprId, expected: Ty, found: Ty, code: Code, message: &str) {
        let id = self.value_of(id);
        let span = self.body.expr(id).span;
        let integer = self.table.kind(found) == Some(VarKind::Int)
            || matches!(self.body.expr(id).kind, ExprKind::Literal(Literal::Int(_)));
        let float = matches!(self.table.resolve(expected), Ty::Float(_))
            || self.table.kind(expected) == Some(VarKind::Float);
        if float && integer {
            let mut diag = error(
                Code::E2007,
                span,
                "an integer literal cannot be a float",
                "An integer literal never takes a float type.",
                "write the number with a decimal point",
            );
            if let ExprKind::Literal(Literal::Int(value)) = self.body.expr(id).kind {
                diag = diag.suggest_machine(span, "write a float", format!("{value}.0"));
            }
            self.diags.push(diag);
            return;
        }
        let (expected, found) = (self.name_of_ty(expected), self.name_of_ty(found));
        self.report(
            code,
            span,
            format!("{message}: expected `{expected}`, found `{found}`"),
            "There are no implicit conversions between types.",
            format!("give a `{expected}` here, converting with `as` if needed"),
        );
    }

    /// Adds a branch to a join.
    fn branch(&mut self, join: &mut Join, value: &ast::Expr, code: Code) -> ExprId {
        let hint = join.expected.or(join.found);
        let id = self.expr(value, hint);
        self.join(join, id, code)
    }

    fn join(&mut self, join: &mut Join, id: ExprId, code: Code) -> ExprId {
        let found = self.ty_of(id);
        if found != Ty::Never {
            join.reached = true;
        }
        if let Some(expected) = join.expected {
            return self.coerce(id, expected, Site::Plain);
        }
        if found == Ty::Never {
            return id;
        }
        match join.found {
            None => join.found = Some(found),
            Some(first) => {
                return self.coerce_as(id, first, Site::Plain, code, "branches differ");
            }
        }
        id
    }

    fn finish(mut self) -> Checked {
        self.settle_obligations();
        self.write_back();
        self.check_weak();
        self.check_dyn();
        self.check_identity();
        self.check_arena_values();
        self.check_literals();
        let mut body = std::mem::take(&mut self.body);
        let clean = !self
            .diags
            .iter()
            .any(|d| d.code().info().severity == mote_base::Severity::Error);
        exhaustive::check(self.cx, self.map, &body, &mut self.diags);
        if clean && (self.instance.is_some() || !body.dependent) {
            flow::check(&body, &mut self.diags);
            crate::classify::classify(self.cx, self.map, self.def, &mut body);
            let params = &self.generics.params;
            let owned = borrow::check(self.cx, self.map, self.def, params, &body, &mut self.diags);
            self.check_kept_self(&body, &owned);
        }
        body.params.shrink_to_fit();
        self.used.sort_unstable();
        self.used.dedup();
        Checked {
            body,
            diags: self.diags,
            imports: self.used,
            placed: self.placed,
        }
    }

    /// Replaces every variable by its type.
    fn write_back(&mut self) {
        let mut unknown: Option<Span> = None;
        let mut settle = |table: &InferTable, ty: &mut Ty, span: Span| {
            let mut found = table.default_of(*ty);
            let flags = Flags::of(found);
            if flags.variable {
                if unknown.is_none_or(|first| span.lo() < first.lo()) {
                    unknown = Some(span);
                }
                found = Ty::Error;
            }
            *ty = found;
        };
        for local in &mut self.body.locals {
            settle(&self.table, &mut local.ty, local.span);
        }
        for pat in &mut self.body.pats {
            settle(&self.table, &mut pat.ty, pat.span);
        }
        for expr in &mut self.body.exprs {
            settle(&self.table, &mut expr.ty, expr.span);
            if let ExprKind::Call {
                callee: Callee::Function(_, args),
                ..
            } = &mut expr.kind
            {
                let types: Vec<Ty> = args
                    .as_slice()
                    .iter()
                    .map(|&t| {
                        let mut ty = t;
                        settle(&self.table, &mut ty, expr.span);
                        ty
                    })
                    .collect();
                *args = TyList::new(&types);
            }
        }
        // Another error usually explains an unknown type.
        if let Some(span) = unknown
            && self.diags.is_empty()
        {
            self.report(
                Code::E2009,
                span,
                "cannot infer the type",
                "Local types are inferred from their use in the function.",
                "write the type",
            );
        }
    }

    fn check_literals(&mut self) {
        let mut found: Vec<(Code, Span, String)> = Vec::new();
        let mut casts: Vec<(Code, Span, String)> = Vec::new();
        for (id, expr) in self.body.exprs.iter().enumerate() {
            match (&expr.kind, expr.ty) {
                (ExprKind::Literal(Literal::Int(value)), Ty::Int(int))
                    if !int.holds(*value, self.negated.contains(&(id as u32))) =>
                {
                    let sign = if self.negated.contains(&(id as u32)) {
                        "-"
                    } else {
                        ""
                    };
                    let name = int.name();
                    found.push((
                        Code::E2002,
                        expr.span,
                        format!("`{sign}{value}` does not fit `{name}`"),
                    ));
                }
                (ExprKind::Cast(operand), target) => {
                    let operand = self.body.expr(*operand);
                    if operand.ty == target && target != Ty::Error {
                        casts.push((Code::W2003, expr.span, "this cast changes nothing".into()));
                    } else if let (ExprKind::Literal(Literal::Int(value)), Ty::Int(int)) =
                        (&operand.kind, target)
                        && !int.holds(*value, false)
                    {
                        casts.push((
                            Code::W2004,
                            expr.span,
                            format!("casting `{value}` to `{}` changes its value", int.name()),
                        ));
                    }
                }
                _ => {}
            }
        }
        for pat in &self.body.pats {
            let PatKind::Range { low, high, .. } = &pat.kind else {
                continue;
            };
            let Ty::Int(int) = pat.ty else {
                continue;
            };
            for bound in [low, high].into_iter().flatten() {
                if !int.holds(bound.magnitude, bound.negative) {
                    found.push((
                        Code::E2002,
                        pat.span,
                        format!("this value does not fit `{}`", int.name()),
                    ));
                }
            }
        }
        for (code, span, message) in found {
            self.report(
                code,
                span,
                message,
                "A literal fits its type.",
                "use a wider type or a smaller number",
            );
        }
        for (code, span, message) in casts {
            self.warn(
                code,
                span,
                message,
                "A cast converts a value to another type.",
                "remove the cast or write the value you mean",
            );
        }
    }

    fn pat_id(&mut self, ty: Ty, span: Span, kind: PatKind) -> PatId {
        self.body.pats.push(crate::body::Pat { ty, span, kind });
        self.body.pats.len() as u32 - 1
    }
}

/// A declaration of a constant or a static.
enum Constant {
    Associated(ast::AssocConst),
    Item(ast::ConstItem),
    Static(ast::StaticItem),
}

impl Constant {
    fn cast(node: SyntaxNode) -> Option<Constant> {
        if let Some(found) = ast::AssocConst::cast(node.clone()) {
            Some(Constant::Associated(found))
        } else if let Some(found) = ast::ConstItem::cast(node.clone()) {
            Some(Constant::Item(found))
        } else {
            ast::StaticItem::cast(node).map(Constant::Static)
        }
    }

    fn value(&self) -> Option<ast::Expr> {
        match self {
            Constant::Associated(c) => c.value(),
            Constant::Item(c) => c.value(),
            Constant::Static(c) => c.value(),
        }
    }

    fn ty(&self) -> Option<ast::Type> {
        match self {
            Constant::Associated(c) => c.ty(),
            Constant::Item(c) => c.ty(),
            Constant::Static(c) => c.ty(),
        }
    }

    fn var_token(&self) -> Option<mote_syntax::SyntaxToken> {
        match self {
            Constant::Static(c) => c.var_token(),
            _ => None,
        }
    }
}
