//! A call of an assertion: the check of `std`, then a fault at the caller's
//! place when it does not hold.

use mote_base::{FileId, Span};
use mote_types::body::ExprId;
use mote_types::sig::SigKind;
use mote_types::{DefId, DefMap, Ty, item_signature};

use super::{Lowered, Lowerer, concrete, instance_name};
use crate::ir::{Callee, CalleeRef, FaultKind, IntPred, Type, ValueId};
use crate::mono::Instance;

/// The function of `std` that checks for `def`, an assertion.
pub(crate) fn check_of(map: &DefMap, def: DefId) -> Option<DefId> {
    [
        ("assert", "assert_held"),
        ("assert_eq", "equal_held"),
        ("assert_ne", "unequal_held"),
    ]
    .into_iter()
    .find(|&(assertion, _)| map.std_item("fault", assertion) == Some(def))
    .and_then(|(_, check)| map.std_item("fault", check))
}

impl Lowerer<'_, '_> {
    /// Calls the check of the assertion `def` and faults when it does not hold.
    pub(super) fn assertion(
        &mut self,
        def: DefId,
        check: Instance,
        mut operands: Vec<ValueId>,
        args: &[(u32, ExprId)],
        span: Span,
    ) -> Lowered {
        let signature = item_signature(self.cx, check.0);
        let SigKind::Fn(sig) = &signature.kind else {
            mote_base::ice!("the check of an assertion is not a function");
        };
        let sig = self.ir_signature(&concrete(self.cx, sig.substitute(check.1.as_slice())));
        if self.map.std_item("fault", "assert") == Some(def) {
            // `assert` reports its condition as it is written.
            let Some(&(_, cond)) = args.iter().find(|&&(param, _)| param == 0) else {
                mote_base::ice!("`assert` without a condition");
            };
            operands.extend(self.written(cond));
        }
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, check.0, check.1);
        self.refer(name.clone(), super::Ref::Function((check.0, check.1)));
        let callee = Callee::Direct(CalleeRef {
            name,
            sig: sig.clone(),
            suspends: false,
        });
        let loc = self.loc(span);
        let Some(held) = self.emit_call(callee, operands, &sig, loc)? else {
            mote_base::ice!("the check of an assertion gives nothing");
        };
        let fault = self.fault_block(FaultKind::Reported, loc, &[]);
        let done = self.b.create_block();
        let zero = self.b.iconst(Type::I8, 0);
        let held = self.b.icmp(IntPred::Ne, held, zero);
        self.b.cond_br(held, done, fault);
        self.b.seal(done);
        self.b.switch_to(done);
        Ok(None)
    }

    /// The source text of `expr`, as a string value.
    fn written(&mut self, expr: ExprId) -> Option<ValueId> {
        let span = self.body.typed.expr(expr).span;
        let text = mote_db::syntax::file_text(self.cx, FileId::from_u32(self.file))?;
        let range = (self.offset + span.lo()) as usize..(self.offset + span.hi()) as usize;
        let written = text.get(range)?.to_string();
        self.string_value(&written.into(), Ty::StrSlice)
    }
}
