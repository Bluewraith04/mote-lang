//! The query that gives the machine-ready IR of a function.

use std::sync::Arc;

use mote_base::Target;
use mote_db::query;
use mote_ir::mem2reg::Mem2Reg;
use mote_ir::mono::Instance;
use mote_ir::pass::{Pass, PassError, run_pipeline};
use mote_ir::queries::{InstanceIr, owned_ir, report_internal};
use mote_ir::{Function, Level};

use crate::{Finalize, LowerAbi, LowerAggregates};

/// Runs every pass from level L1 to level L2, verifying after each.
pub fn legalize(
    f: &mut Function,
    observe: impl FnMut(&'static str, &Function),
) -> Result<(), PassError> {
    debug_assert_eq!(f.level, Level::L1);
    let passes: [&dyn Pass; 4] = [&Mem2Reg, &LowerAggregates, &LowerAbi, &Finalize];
    run_pipeline(&passes, f, observe)
}

query! {
    /// A function at level L2.
    pub struct LegalizedIr as fn legalized_ir(cx, key: (Instance, Target)) -> Arc<InstanceIr> {
        let owned = owned_ir(cx, key);
        let Some(function) = &owned.0 else {
            return Arc::new(InstanceIr(None));
        };
        let mut function = function.clone();
        match legalize(&mut function, |_, _| {}) {
            Ok(()) => Arc::new(InstanceIr(Some(function))),
            Err(error) => {
                report_internal(cx, key.0.0, &error);
                Arc::new(InstanceIr(None))
            }
        }
    }
}
