//! Values computed at compile time, and the queries that ask for them.
//!
//! The interpreter runs the IR, which is built above this crate, so it is
//! handed in as an [`Engine`].

use std::sync::Arc;

use mote_base::{
    BytePos, Code, Diag, DiagSink, Diagnostic, FileId, Severity, Span, StableHash, StableHasher,
    Symbol,
};
use mote_db::syntax::line_index;
use mote_db::{Cx, Durability, Participant, Writer, input, query};

use crate::body::{ExprId, ExprKind, TypedBody};
use crate::defs::{DefMap, def_map};
use crate::generics::generics_of;
use crate::sig::name_span;
use crate::ty::{DefId, Ty, TyList};
use crate::typecheck::{CheckedBody, field_defaults, instance_body, instantiate, report_checked};

/// A value that exists at compile time. Its type says how to read it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstValue {
    /// `null`, and every value that has no bytes.
    Null,
    Bool(bool),
    /// The bits of an integer at the width of its type.
    Int(u128),
    /// The bits of an `f64`, or of an `f32` in the low half.
    Float(u64),
    Char(char),
    /// A `String` or a `StrSlice`.
    Str(Arc<str>),
    /// The fields of a struct or tuple, or the elements of an array.
    Struct(Vec<ConstValue>),
    /// A variant of an enum and its fields.
    Variant(u32, Vec<ConstValue>),
    /// The elements of a `List` or `Slice`.
    List(Vec<ConstValue>),
    /// A `std.reflect.Type`, which only compile time holds.
    Type(Ty),
}

impl ConstValue {
    /// Whether a `Type` is part of the value.
    pub fn holds_type(&self) -> bool {
        match self {
            ConstValue::Type(_) => true,
            ConstValue::Struct(values)
            | ConstValue::Variant(_, values)
            | ConstValue::List(values) => values.iter().any(ConstValue::holds_type),
            _ => false,
        }
    }
}

/// An expression to evaluate: the body it is the root of, for one instance.
#[derive(Clone, Debug)]
pub struct Request {
    pub def: DefId,
    pub args: TyList,
    /// The root of the body is the expression. It has no parameters.
    pub body: Arc<TypedBody>,
    /// The function the expression is in starts here.
    pub base: Span,
}

/// A value, or what went wrong, with spans in their files.
pub type Outcome = Result<ConstValue, Vec<Diagnostic>>;

/// The interpreter.
pub type Engine = fn(&Cx<'_>, &Request) -> Outcome;

#[derive(Clone, Copy)]
pub struct EngineValue(Engine);

impl PartialEq for EngineValue {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for EngineValue {}

impl StableHash for EngineValue {
    fn stable_hash(&self, _: &mut StableHasher) {}
}

input! {
    pub struct EngineInput as fn engine_input(()) -> EngineValue
}

/// Gives the database its interpreter.
pub fn set_engine(writer: &mut Writer<'_>, engine: Engine) {
    writer.set::<EngineInput>((), EngineValue(engine), Durability::High);
}

input! {
    /// The bytes of a file a package embeds, by its path from the root.
    pub struct EmbeddedInput as fn embedded_input(Symbol) -> Arc<Vec<u8>>
}

pub(crate) fn embedded_file(cx: &Cx<'_>, path: &str) -> Option<Arc<Vec<u8>>> {
    embedded_input(cx, mote_base::intern(path))
}

pub fn set_embedded_file(writer: &mut Writer<'_>, path: String, bytes: Vec<u8>) {
    writer.set::<EmbeddedInput>(mote_base::intern(&path), Arc::new(bytes), Durability::Low);
}

pub(crate) fn engine_of(cx: &Cx<'_>) -> Option<Engine> {
    engine_input(cx, ()).map(|EngineValue(engine)| engine)
}

/// Evaluates one expression.
pub fn evaluate(cx: &Cx<'_>, request: &Request) -> Outcome {
    match engine_input(cx, ()) {
        Some(EngineValue(engine)) => engine(cx, request),
        None => Err(one(Diag::error(
            Code::E8775,
            "this compiler does not support compile time evaluation here",
        )
        .primary(request.base, "")
        .rule("A construct that is not implemented is rejected, never ignored.")
        .help("remove it"))),
    }
}

/// A diagnostic as a list to report.
pub fn one(diag: Diag) -> Vec<Diagnostic> {
    let mut sink = DiagSink::collecting();
    diag.emit(&mut sink);
    sink.into_diagnostics()
}

/// The value of a constant or static, or what went wrong.
#[derive(Debug, PartialEq, Eq)]
pub struct Evaluated(pub Outcome);

impl StableHash for Evaluated {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        format!("{self:?}").stable_hash(hasher);
    }
}

query! {
    /// Where a declaration starts, which an edit elsewhere in its file keeps.
    pub struct DeclaredAt as fn declared_at(cx, def: DefId) -> Option<Span> {
        let map = def_map(cx, ());
        let site = crate::sig::declaration_site(cx, &map, def);
        site.map(|(file, offset)| Span::new(file, offset, offset))
    }
}

query! {
    /// The value of a constant at its type arguments. An empty list of
    /// errors stands for errors already reported in its body.
    pub struct ConstValueOf as fn const_value(cx, key: (DefId, TyList)) -> Arc<Evaluated>,
    recover = constant_cycle
    {
        let (def, args) = key;
        let checked = instance_body(cx, key);
        let failed = broken(&checked);
        if failed {
            return Arc::new(Evaluated(Err(Vec::new())));
        }
        let base = declared_at(cx, def).unwrap_or(mote_base::DUMMY_SPAN);
        let request = Request {
            def,
            args,
            body: Arc::new(checked.typed.clone()),
            base,
        };
        Arc::new(Evaluated(evaluate(cx, &request)))
    }
}

/// The constants of a cycle, in the order of their definitions.
fn members(participants: &[Participant]) -> Vec<(DefId, TyList)> {
    let mut found: Vec<(DefId, TyList)> = participants
        .iter()
        .filter_map(|p| p.key::<ConstValueOf>())
        .collect();
    found.sort_by_key(|(def, _)| def.index());
    found
}

/// Reports a cycle once, at the first of its constants.
pub(crate) fn report_cycle(cx: &Cx<'_>, participants: &[Participant]) {
    let found = members(participants);
    let map = def_map(cx, ());
    let Some(&(first, _)) = found.first() else {
        mote_base::ice!("a cycle without a constant: {participants:?}");
    };
    let name = |def: DefId| map.def(def).map_or("?", |d| d.name.as_str());
    let at = |def: DefId| name_span(cx, &map, def).unwrap_or(mote_base::DUMMY_SPAN);
    let mut diag = Diag::error(
        Code::E6010,
        format!("the value of `{}` depends on itself", name(first)),
    )
    .primary(at(first), "this constant is part of a cycle")
    .rule("A constant is computed from values that do not depend on it.")
    .help("give one of the constants a value of its own");
    for &(def, _) in &found[1..] {
        diag = diag.secondary(at(def), format!("and `{}`", name(def)));
    }
    cx.diags(|sink| {
        diag.emit(sink);
    });
}

fn constant_cycle(
    cx: &Cx<'_>,
    key: (DefId, TyList),
    participants: &[Participant],
) -> Arc<Evaluated> {
    if members(participants).first() == Some(&key) {
        report_cycle(cx, participants);
    }
    Arc::new(Evaluated(Err(Vec::new())))
}

query! {
    /// Reports what evaluating a constant without type parameters found.
    pub struct ConstDiagnostics as fn const_diagnostics(cx, def: DefId) -> () {
        let value = const_value(cx, (def, TyList::EMPTY));
        if let Err(diags) = &value.0 {
            replay(cx, diags);
        }
    }
}

query! {
    /// The value of one field default at the type arguments of its struct.
    /// The field is told by its position.
    pub struct DefaultValueOf as fn default_value(cx, key: (DefId, (TyList, u32))) -> Arc<Evaluated>,
    recover = default_cycle
    {
        let (def, (args, field)) = key;
        let checked = field_defaults(cx, def);
        let root = checked.typed.defaults.iter().find(|&&(at, _)| at == field);
        let (Some(&(_, root)), false) = (root, broken(&checked)) else {
            return Arc::new(Evaluated(Err(Vec::new())));
        };
        let map = def_map(cx, ());
        let mut body = instantiate(cx, &map, &checked.typed, args.as_slice());
        body.root = root;
        let base = declared_at(cx, def).unwrap_or(mote_base::DUMMY_SPAN);
        let request = Request {
            def,
            args,
            body: Arc::new(body),
            base,
        };
        Arc::new(Evaluated(evaluate(cx, &request)))
    }
}

fn default_cycle(
    cx: &Cx<'_>,
    key: (DefId, (TyList, u32)),
    participants: &[Participant],
) -> Arc<Evaluated> {
    evaluation_cycle(cx, key.0, participants);
    Arc::new(Evaluated(Err(Vec::new())))
}

query! {
    /// Reports what is wrong with the field defaults of a struct. The
    /// values of a generic one are only known where they are used.
    pub struct DefaultDiagnostics as fn default_diagnostics(cx, def: DefId) -> () {
        let checked = field_defaults(cx, def);
        report_checked(cx, def, &checked);
        if !generics_of(cx, def).params.is_empty() || broken(&checked) {
            return;
        }
        for &(field, root) in &checked.typed.defaults {
            let value = default_value(cx, (def, (TyList::EMPTY, field)));
            let Err(diags) = &value.0 else {
                continue;
            };
            if diags.iter().any(|d| needs_run_time(d.code)) {
                let at = declared_at(cx, def).unwrap_or(mote_base::DUMMY_SPAN);
                let span = checked.typed.expr(root).span;
                let span = Span::new(at.file, span.lo() + at.lo(), span.hi() + at.lo());
                let diag = Diag::error(Code::E2090, "a field default is not a constant expression")
                    .primary(span, "this needs the running program")
                    .rule("A field default is computed while the program is compiled.")
                    .help("set the field where the value is built");
                cx.diags(|sink| {
                    diag.emit(sink);
                });
            } else {
                replay(cx, diags);
            }
        }
    }
}

/// Whether an evaluation failed because of something only a run has.
fn needs_run_time(code: Code) -> bool {
    matches!(code, Code::E6020 | Code::E6040)
}

/// Reports diagnostics that were collected earlier.
pub fn replay(cx: &Cx<'_>, diags: &[Diagnostic]) {
    cx.diags(|sink| {
        for diag in diags {
            sink.replay(diag);
        }
    });
}

/// Whether a type has a value that can be put in the program.
pub fn is_static_type(cx: &Cx<'_>, ty: Ty) -> bool {
    match ty {
        Ty::Adt(def, args) => {
            let map = def_map(cx, ());
            if map.std_item("list", "List") == Some(def) {
                return false;
            }
            if map.array_def() == Some(def) || map.std_item("list", "Slice") == Some(def) {
                return args
                    .as_slice()
                    .first()
                    .is_none_or(|&element| is_static_type(cx, element));
            }
            let Some(adt) = crate::generics::adt_instance(cx, (def, args)) else {
                return true;
            };
            adt.variants
                .iter()
                .flat_map(|v| &v.fields)
                .all(|f| mote_base::stack_guard(|| is_static_type(cx, f.ty)))
        }
        _ => true,
    }
}

/// Reports a cycle of evaluations that no constant is part of. A cycle with a
/// constant is reported by the constant.
pub(crate) fn evaluation_cycle(cx: &Cx<'_>, def: DefId, participants: &[Participant]) {
    if !members(participants).is_empty() {
        return;
    }
    let map = def_map(cx, ());
    let name = map.def(def).map_or("?", |d| d.name.as_str());
    let at = name_span(cx, &map, def).unwrap_or(mote_base::DUMMY_SPAN);
    let diag = Diag::error(
        Code::E6011,
        format!("`{name}` is needed to evaluate its own body"),
    )
    .primary(at, "this function is part of a cycle")
    .rule("Evaluating at compile time never depends on its own result.")
    .help("break the cycle");
    cx.diags(|sink| {
        diag.emit(sink);
    });
}

/// The expression a `comptime` construct computes, with what it needs of the
/// body around it. Locals declared before it have no value there.
pub(crate) fn request_for(
    def: DefId,
    args: TyList,
    mut body: TypedBody,
    root: ExprId,
    outer: u32,
    base: Span,
) -> Request {
    body.root = root;
    body.params.clear();
    for local in body.locals.iter_mut().take(outer as usize) {
        local.ty = Ty::Null;
    }
    Request {
        def,
        args,
        body: Arc::new(body),
        base,
    }
}

/// The values of the `comptime` expressions of one body.
#[derive(Debug, PartialEq, Eq)]
pub struct ComptimeValues(pub Vec<(ExprId, Outcome)>);

impl StableHash for ComptimeValues {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        format!("{self:?}").stable_hash(hasher);
    }
}

query! {
    /// Evaluates every `comptime` expression of a function at its type
    /// arguments.
    pub struct ComptimeValuesOf as fn comptime_values(cx, key: (DefId, TyList)) -> Arc<ComptimeValues> {
        let (def, args) = key;
        let checked = instance_body(cx, key);
        let computed = checked
            .typed
            .exprs
            .iter()
            .any(|e| matches!(e.kind, ExprKind::Comptime { .. }));
        if !computed {
            return Arc::new(ComptimeValues(Vec::new()));
        }
        let map = def_map(cx, ());
        let base = crate::sig::declaration_site(cx, &map, def).map_or(
            mote_base::DUMMY_SPAN,
            |(file, offset)| Span::new(file, offset, offset),
        );
        let failed = broken(&checked);
        let mut values = Vec::new();
        for (at, expr) in checked.typed.exprs.iter().enumerate() {
            let ExprKind::Comptime { value, outer } = expr.kind else {
                continue;
            };
            let outcome = if failed {
                Err(Vec::new())
            } else {
                let body = checked.typed.clone();
                evaluate(cx, &request_for(def, args, body, value, outer, base))
            };
            values.push((at as ExprId, outcome));
        }
        Arc::new(ComptimeValues(values))
    }
}

query! {
    /// Reports what the `comptime` expressions of a function without type
    /// parameters found.
    pub struct ComptimeDiagnostics as fn comptime_diagnostics(cx, def: DefId) -> () {
        let values = comptime_values(cx, (def, TyList::EMPTY));
        for (_, outcome) in &values.0 {
            if let Err(diags) = outcome {
                replay(cx, diags);
            }
        }
    }
}

/// Whether a body has errors, its own or those of its syntax, which leave
/// nothing to evaluate.
pub fn broken(body: &CheckedBody) -> bool {
    body.diags
        .iter()
        .any(|d| d.code.info().severity == Severity::Error)
        || body.typed.exprs.is_empty()
        || body
            .typed
            .exprs
            .iter()
            .any(|e| e.ty == Ty::Error || matches!(e.kind, ExprKind::Error))
}

/// An operation of `List`, `Slice` or `String` that only the interpreter has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompileOp {
    ListNew,
    ListPush,
    ListLen,
    ListIndex,
    StringNew,
    StringPush,
    StringPushStr,
    HasFeature,
    SameText,
}

/// The operation a function of `std` stands for.
pub fn compile_op(cx: &Cx<'_>, map: &DefMap, def: DefId) -> Option<CompileOp> {
    let data = map.def(def)?;
    if !data.kind.has_body() || !map.is_std(data.module) {
        return None;
    }
    let module = map.module_path(data.module);
    // The methods of a slice share their names with those of a `List`, and
    // are compiled.
    if module == "std.list"
        && let Some(signature) = crate::sig::item_signature(cx, def).as_fn()
        && let Some((_, receiver)) = signature.receiver
        && map.slice_element(receiver).is_some()
    {
        return None;
    }
    Some(match (module.as_str(), data.name.as_str()) {
        ("std.list", "new") => CompileOp::ListNew,
        ("std.list", "push") => CompileOp::ListPush,
        ("std.list", "len") => CompileOp::ListLen,
        ("std.list", "index") => CompileOp::ListIndex,
        ("std.text", "new") => CompileOp::StringNew,
        ("std.text", "push") => CompileOp::StringPush,
        ("std.text", "push_str") => CompileOp::StringPushStr,
        ("std.target", "has") => CompileOp::HasFeature,
        ("std.text", "same_text") => CompileOp::SameText,
        _ => return None,
    })
}

/// A place in a file of the package, as a program sees it.
pub struct Position {
    /// The path from the package root.
    pub file: String,
    pub line: u32,
    /// Counts characters.
    pub column: u32,
}

/// The position of a byte of a file.
pub fn source_position(cx: &Cx<'_>, file: FileId, offset: u32) -> Position {
    let root = crate::modules::package(cx, ()).map(|p| cx.file_path(p.root).to_string());
    let path = cx.file_path(file).to_string();
    let directory = root
        .as_deref()
        .and_then(|r| r.rfind('/').map(|at| &r[..=at]));
    let relative = directory
        .and_then(|d| path.strip_prefix(d))
        .unwrap_or(&path);
    let (mut line, mut column) = (0, 0);
    if let Some(lines) = line_index(cx, file) {
        let at = lines.index().floor_boundary(BytePos(offset));
        line = lines.index().line_of(at);
        let start = lines.index().line_range(line).start;
        column = lines.index().line_text(line)[..at.0 as usize - start]
            .chars()
            .count() as u32
            + 1;
    }
    Position {
        file: relative.to_string(),
        line,
        column,
    }
}

/// Whether a value of the type holds a reference, pointer, borrow or function.
pub fn has_indirections(cx: &Cx<'_>, ty: Ty) -> bool {
    match ty {
        Ty::Null | Ty::Never | Ty::Bool | Ty::Char | Ty::Int(_) | Ty::Float(_) => false,
        Ty::Adt(def, args) => {
            let map = def_map(cx, ());
            if map.array_def() == Some(def) {
                return args
                    .as_slice()
                    .first()
                    .is_none_or(|&e| has_indirections(cx, e));
            }
            if map.std_item("list", "List") == Some(def)
                || crate::copy::is_box(&map, def)
                || crate::copy::declared_borrow(cx, def)
            {
                return true;
            }
            crate::generics::adt_instance(cx, (def, args)).is_none_or(|adt| {
                adt.variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .any(|f| mote_base::stack_guard(|| has_indirections(cx, f.ty)))
            })
        }
        _ => true,
    }
}
