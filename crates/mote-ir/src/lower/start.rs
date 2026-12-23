//! The function a program starts at when `main` returns a `Result`: it calls
//! `main` and gives what it returned to the function of `std` that reports an
//! error.

use mote_base::Target;
use mote_db::Cx;
use mote_types::sig::SigKind;
use mote_types::{DefId, Ty, TyList, def_map, instance_body, item_signature};

use super::{Builder, Lowerer, Types, concrete, instance_name};
use crate::Level;
use crate::ir::{Callee, CalleeRef, Function, Op, Signature, ValueId};

/// The name of the function.
pub const START: &str = "pkg.main|start";

/// The function that calls `main` and then `finish`, at level L0; `None` when
/// either has no signature.
pub fn lower_start(
    cx: &Cx<'_>,
    main: DefId,
    finish: DefId,
    error: Ty,
    target: Target,
) -> Option<Function> {
    let map = def_map(cx, ());
    let body = instance_body(cx, (main, TyList::EMPTY));
    let (file, offset) = mote_types::sig::declaration_site(cx, &map, main)?;
    let skeleton = Function::new(
        START,
        Level::L0,
        target.spec().pointer_width,
        Signature::default(),
    );
    let mut lowerer = Lowerer {
        cx,
        map,
        types: Types::new(cx, target),
        b: Builder::new(skeleton),
        body,
        file: file.index(),
        offset,
        locals: Vec::new(),
        loops: Vec::new(),
        faults: Default::default(),
        strings: Default::default(),
        in_default: false,
        failed: false,
        diags: Vec::new(),
    };
    let entry = lowerer.b.create_block();
    lowerer.b.seal(entry);
    lowerer.b.switch_to(entry);
    let span = lowerer.body.typed.expr(lowerer.body.typed.root).span;
    let loc = lowerer.loc(span);
    let mut passed: Vec<ValueId> = Vec::new();
    for (def, args) in [(main, TyList::EMPTY), (finish, TyList::new(&[error]))] {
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
