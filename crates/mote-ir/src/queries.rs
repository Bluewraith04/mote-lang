//! The queries that give the IR of a function.

use std::sync::Arc;

use mote_base::{Diag, Span, StableHash, StableHasher, Target};
use mote_db::query;
use mote_types::sig::name_span;
use mote_types::{DefId, def_map};

use crate::ir::Function;
use crate::lower::lower_function;
use crate::mono::Instance;
use crate::ownership::InsertOwnership;
use crate::pass::{PassError, check, run_pipeline};

/// The IR of one function, if it could be lowered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceIr(pub Option<Function>);

impl StableHash for InstanceIr {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        format!("{self:?}").stable_hash(hasher);
    }
}

query! {
    /// A function at level L0, checked by the verifier.
    pub struct IrOfInstance as fn ir_of_instance(cx, key: (Instance, Target)) -> Arc<InstanceIr> {
        let ((def, args), target) = key;
        let lowering = lower_function(cx, def, args, target);
        let mut function = lowering.function;
        let map = def_map(cx, ());
        let at = name_span(cx, &map, def).unwrap_or(mote_base::DUMMY_SPAN);
        let mut report: Vec<Diag> = lowering.diags;
        if let Some(f) = &function
            && let Err(error) = check(f, "lowering")
        {
            report.push(error.diag(at));
            function = None;
        }
        cx.diags(|sink| {
            for diag in report {
                diag.emit(sink);
            }
        });
        Arc::new(InstanceIr(function))
    }
}

query! {
    /// A function at level L1: the one the lowering gave, with ownership
    /// explicit.
    pub struct OwnedIr as fn owned_ir(cx, key: (Instance, Target)) -> Arc<InstanceIr> {
        let l0 = ir_of_instance(cx, key);
        let Some(function) = &l0.0 else {
            return Arc::new(InstanceIr(None));
        };
        let mut function = function.clone();
        let result = run_pipeline(&[&InsertOwnership], &mut function, |_, _| {});
        match result {
            Ok(()) => Arc::new(InstanceIr(Some(function))),
            Err(error) => {
                report_internal(cx, key.0.0, &error);
                Arc::new(InstanceIr(None))
            }
        }
    }
}

/// Reports a pass that failed, at the name of the function.
pub fn report_internal(cx: &mote_db::Cx<'_>, def: DefId, error: &PassError) {
    let map = def_map(cx, ());
    let at: Span = name_span(cx, &map, def).unwrap_or(mote_base::DUMMY_SPAN);
    let diag = error.diag(at);
    cx.diags(|sink| {
        diag.emit(sink);
    });
}
