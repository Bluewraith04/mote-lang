//! Constant expressions in types that arithmetic alone cannot fold.

use std::sync::{Arc, LazyLock, Mutex};

use mote_base::{Code, DUMMY_SPAN, Diag, Diagnostic, Fingerprint, Span};
use mote_db::Cx;
use rustc_hash::FxHashMap;

use crate::body::TypedBody;
use crate::comptime::{ConstValue, Request, evaluate};
use crate::defs::def_map;
use crate::generics::adt_instance;
use crate::report::error;
use crate::solve::normalize_concrete;
use crate::ty::{DefId, Ty, TyList};

/// A checked expression that stands in a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConstCode(u32);

#[derive(Clone)]
struct Data {
    body: Arc<TypedBody>,
    /// The source text it was last written as.
    written: Arc<str>,
    /// The definition the expression was last written in.
    def: DefId,
    fingerprint: Fingerprint,
}

#[derive(Default)]
struct Table {
    ids: FxHashMap<String, u32>,
    codes: Vec<Data>,
}

static TABLE: LazyLock<Mutex<Table>> = LazyLock::new(Mutex::default);

/// The body without its places, by which two expressions are told apart.
fn canonical(body: &TypedBody) -> String {
    let mut body = body.clone();
    body.exprs.iter_mut().for_each(|e| e.span = DUMMY_SPAN);
    body.pats.iter_mut().for_each(|p| p.span = DUMMY_SPAN);
    body.locals.iter_mut().for_each(|l| l.span = DUMMY_SPAN);
    format!("{body:?}")
}

impl ConstCode {
    /// The code of an expression; equal expressions have one code.
    pub(crate) fn new(def: DefId, body: TypedBody, written: &str) -> ConstCode {
        let key = canonical(&body);
        let data = Data {
            fingerprint: Fingerprint::of(key.as_str()),
            body: Arc::new(body),
            def,
            written: written.into(),
        };
        let mut table = TABLE.lock().unwrap_or_else(|e| e.into_inner());
        let next = table.codes.len() as u32;
        let id = *table.ids.entry(key).or_insert(next);
        match table.codes.get_mut(id as usize) {
            Some(slot) => *slot = data,
            None => table.codes.push(data),
        }
        ConstCode(id)
    }

    fn data(self) -> Data {
        let table = TABLE.lock().unwrap_or_else(|e| e.into_inner());
        table.codes[self.0 as usize].clone()
    }

    /// The type of the value.
    pub(crate) fn ty(self) -> Ty {
        let data = self.data();
        data.body.expr(data.body.root).ty
    }

    pub(crate) fn written(self) -> String {
        self.data().written.to_string()
    }

    pub(crate) fn fingerprint(self) -> Fingerprint {
        self.data().fingerprint
    }

    /// Runs the expression at the arguments of the item it was written in.
    pub(crate) fn run(self, cx: &Cx<'_>, args: TyList) -> Result<u64, Vec<Diagnostic>> {
        let data = self.data();
        let map = def_map(cx, ());
        let body = crate::typecheck::instantiate(cx, &map, &data.body, args.as_slice());
        let request = Request {
            def: data.def,
            args,
            body: Arc::new(body),
            base: DUMMY_SPAN,
        };
        bits(evaluate(cx, &request)?).ok_or_else(Vec::new)
    }
}

/// Whether a type, or a field of it, has a constant expression that has no
/// value at its arguments.
pub(crate) fn has_no_value(cx: &Cx<'_>, ty: Ty) -> bool {
    stuck(cx, ty, &mut Vec::new())
}

/// How many instances [`has_no_value`] looks into, for a type whose fields
/// name ever larger ones.
const INSTANCES: usize = 32;

fn stuck(cx: &Cx<'_>, ty: Ty, seen: &mut Vec<Ty>) -> bool {
    let ty = normalize_concrete(cx, ty);
    let Some(list) = ty.arguments() else {
        return false;
    };
    let concrete = !list.has_vars() && !list.has_params();
    if matches!(ty, Ty::Expr(..) | Ty::Code(..)) {
        return concrete && !list.as_slice().contains(&Ty::Error);
    }
    if list
        .as_slice()
        .iter()
        .any(|&t| mote_base::stack_guard(|| stuck(cx, t, seen)))
    {
        return true;
    }
    let Ty::Adt(def, args) = ty else {
        return false;
    };
    if !concrete || seen.len() >= INSTANCES || seen.contains(&ty) {
        return false;
    }
    seen.push(ty);
    adt_instance(cx, (def, args)).is_some_and(|adt| {
        adt.variants
            .iter()
            .flat_map(|v| &v.fields)
            .any(|f| mote_base::stack_guard(|| stuck(cx, f.ty, seen)))
    })
}

/// The report of a type that [`has_no_value`].
pub(crate) fn no_value(subject: &str, span: Span) -> Diag {
    error(
        Code::E2054,
        span,
        format!("{subject} has a constant expression with no value"),
        "A constant expression neither fails, overflows nor divides by zero.",
        "use other arguments",
    )
}

/// The bits a constant argument holds for a value.
pub(crate) fn bits(value: ConstValue) -> Option<u64> {
    match value {
        ConstValue::Int(v) => u64::try_from(v).ok(),
        ConstValue::Bool(b) => Some(u64::from(b)),
        ConstValue::Char(c) => Some(u64::from(u32::from(c))),
        _ => None,
    }
}
