//! The function a program starts at when something follows `main`: it gives
//! what `main` returned to the function of `std` that reports an error, and
//! reports the blocks a checked program did not free. In a test build it calls
//! each test instead.

use mote_base::{Span, Target};
use mote_db::Cx;
use mote_types::sig::SigKind;
use mote_types::{DefId, Ty, TyList, def_map, instance_body, item_signature};

use super::{Lowerer, concrete, instance_name};
use crate::ir::{Callee, CalleeRef, Function, LocId, Op, Type, ValueId};
use crate::mono::Instance;

/// The name of the function.
pub const START: &str = "pkg.main|start";

/// A test to call: its function, its name and the error it may give.
pub struct Test {
    pub def: DefId,
    pub name: String,
    pub error: Option<Ty>,
}

/// A lowerer for the start, borrowing the body of `around`.
fn open<'a, 'cx>(cx: &'a Cx<'cx>, around: Instance, target: Target) -> Option<Lowerer<'a, 'cx>> {
    let map = def_map(cx, ());
    let body = instance_body(cx, around);
    let (file, offset) = mote_types::sig::declaration_site(cx, &map, around.0)?;
    let at = Span::new(file, offset, offset);
    let mut lowerer = Lowerer::new(cx, target, START, body, around, at);
    let entry = lowerer.b.create_block();
    lowerer.b.seal(entry);
    lowerer.b.switch_to(entry);
    Some(lowerer)
}

fn location(lowerer: &mut Lowerer<'_, '_>) -> LocId {
    let span = lowerer.body.typed.expr(lowerer.body.typed.root).span;
    lowerer.loc(span)
}

/// Calls `instance` of a function with `args`.
fn call(
    lowerer: &mut Lowerer<'_, '_>,
    (def, type_args): Instance,
    args: Vec<ValueId>,
    loc: LocId,
) -> Option<Vec<ValueId>> {
    let cx = lowerer.cx;
    let signature = item_signature(cx, def);
    let SigKind::Fn(sig) = &signature.kind else {
        return None;
    };
    let ir_sig = lowerer.ir_signature(&concrete(cx, sig.substitute(type_args.as_slice())));
    let map = lowerer.map.clone();
    let callee = Callee::Direct(CalleeRef {
        name: instance_name(cx, &map, def, type_args),
        sig: ir_sig.clone(),
        suspends: false,
    });
    let op = Op::Call { callee, args };
    Some(lowerer.b.emit(op, &ir_sig.rets, Some(loc)))
}

fn close(mut lowerer: Lowerer<'_, '_>) -> Function {
    lowerer.b.emit(Op::Ret(Vec::new()), &[], None);
    lowerer.b.finish()
}

/// The function that calls `main`, then `finish` with what it gave, then
/// `report`, at level L0; `None` when one has no signature.
pub fn lower_start(
    cx: &Cx<'_>,
    main: DefId,
    finish: Option<(DefId, Ty)>,
    report: Option<DefId>,
    target: Target,
) -> Option<Function> {
    let mut lowerer = open(cx, (main, TyList::EMPTY), target)?;
    let loc = location(&mut lowerer);
    let mut passed = call(&mut lowerer, (main, TyList::EMPTY), Vec::new(), loc)?;
    if let Some((def, error)) = finish {
        let args = std::mem::take(&mut passed);
        passed = call(&mut lowerer, (def, TyList::new(&[error])), args, loc)?;
    }
    if let Some(def) = report {
        call(&mut lowerer, (def, TyList::EMPTY), passed, loc)?;
    }
    Some(close(lowerer))
}

/// The function that calls each test and says how it went, at level L0;
/// `None` when `std` lacks what runs them.
pub fn lower_tests(cx: &Cx<'_>, tests: &[Test], target: Target) -> Option<Function> {
    let map = def_map(cx, ());
    let item = |name| map.std_item("test", name);
    let (begin, end) = (item("begin")?, item("end")?);
    let (returned_ok, summary) = (item("returned_ok")?, item("summary")?);
    let mut lowerer = open(cx, (summary, TyList::EMPTY), target)?;
    let loc = location(&mut lowerer);
    let mut failed = lowerer.b.iconst(Type::I64, 0);
    for test in tests {
        let name = test.name.as_str().into();
        let name = lowerer.string_value(&name, Ty::StrSlice)?;
        let blocks = call(&mut lowerer, (begin, TyList::EMPTY), vec![name], loc)?;
        let gave = call(&mut lowerer, (test.def, TyList::EMPTY), Vec::new(), loc)?;
        let passed = match test.error {
            Some(error) => {
                let instance = (returned_ok, TyList::new(&[error]));
                *call(&mut lowerer, instance, gave, loc)?.first()?
            }
            None => lowerer.b.iconst(Type::I8, 1),
        };
        let args = vec![name, passed, *blocks.first()?, failed];
        failed = *call(&mut lowerer, (end, TyList::EMPTY), args, loc)?.first()?;
    }
    let total = lowerer.b.iconst(Type::I64, tests.len() as u128);
    let counts = vec![total, failed];
    call(&mut lowerer, (summary, TyList::EMPTY), counts, loc)?;
    Some(close(lowerer))
}
