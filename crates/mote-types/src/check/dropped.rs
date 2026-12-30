//! The `drop` of a class keeps no reference to its object.

use mote_base::Code;

use super::Checker;
use crate::body::{ExprKind, TypedBody};
use crate::borrow::Ownership;
use crate::copy::implements_drop;
use crate::ty::Ty;

impl Checker<'_, '_> {
    /// Reports a `self` of a class that its `drop` copies or moves.
    pub(super) fn check_kept_self(&mut self, body: &TypedBody, owned: &Ownership) {
        let named_drop = self
            .map
            .def(self.def)
            .is_some_and(|d| d.name.as_str() == "drop");
        let Some(&this) = body.params.first() else {
            return;
        };
        let ty = body.local(this).ty;
        let class = matches!(ty, Ty::Adt(def, _) if self.map.is_class(def));
        if !named_drop || !class || !implements_drop(self.cx, self.map, ty) {
            return;
        }
        let kept = body.exprs.iter().enumerate().find(|&(at, e)| {
            let at = at as u32;
            matches!(e.kind, ExprKind::Local(local) if local == this)
                && (owned.copies.contains(&at) || owned.moves.contains(&at))
        });
        if let Some((_, kept)) = kept {
            self.report(
                Code::E4030,
                kept.span,
                "`self` cannot be kept by its `drop`",
                "The object has no reference left and is being destroyed.",
                "copy the fields that are needed",
            );
        }
    }
}
