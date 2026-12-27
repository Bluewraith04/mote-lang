//! The function a program starts at when something follows `main`: it gives
//! what `main` returned to the function of `std` that reports an error, and
//! reports the blocks a checked program did not free.

use mote_base::{Span, Target};
use mote_db::Cx;
use mote_types::sig::SigKind;
use mote_types::{DefId, Ty, TyList, def_map, instance_body, item_signature};

use super::{Lowerer, concrete, instance_name};
use crate::ir::{Callee, CalleeRef, Function, Op, ValueId};

/// The name of the function.
pub const START: &str = "pkg.main|start";

/// The function that calls `main`, then `finish` with what it gave, then
/// `report`, at level L0; `None` when one has no signature.
pub fn lower_start(
    cx: &Cx<'_>,
    main: DefId,
    finish: Option<(DefId, Ty)>,
    report: Option<DefId>,
    target: Target,
) -> Option<Function> {
    let map = def_map(cx, ());
    let body = instance_body(cx, (main, TyList::EMPTY));
    let (file, offset) = mote_types::sig::declaration_site(cx, &map, main)?;
    let at = Span::new(file, offset, offset);
    let mut lowerer = Lowerer::new(cx, target, START, body, (main, TyList::EMPTY), at);
    let entry = lowerer.b.create_block();
    lowerer.b.seal(entry);
    lowerer.b.switch_to(entry);
    let span = lowerer.body.typed.expr(lowerer.body.typed.root).span;
    let loc = lowerer.loc(span);
    let mut passed: Vec<ValueId> = Vec::new();
    let finish = finish.map(|(def, error)| (def, TyList::new(&[error])));
    let report = report.map(|def| (def, TyList::EMPTY));
    for (def, args) in [Some((main, TyList::EMPTY)), finish, report]
        .into_iter()
        .flatten()
    {
        let signature = item_signature(cx, def);
        let SigKind::Fn(sig) = &signature.kind else {
            return None;
        };
        let ir_sig = lowerer.ir_signature(&concrete(cx, sig.substitute(args.as_slice())));
        let map = lowerer.map.clone();
        let callee = Callee::Direct(CalleeRef {
            name: instance_name(cx, &map, def, args),
            sig: ir_sig.clone(),
            suspends: false,
        });
        let call = Op::Call {
            callee,
            args: std::mem::take(&mut passed),
        };
        passed = lowerer.b.emit(call, &ir_sig.rets, Some(loc));
    }
    lowerer.b.emit(Op::Ret(Vec::new()), &[], None);
    Some(lowerer.b.finish())
}
