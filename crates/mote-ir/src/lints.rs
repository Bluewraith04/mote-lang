//! Lints that need the sizes of types on the target.

use mote_base::{Code, Diag, Span, Target};
use mote_db::query;
use mote_types::body::ExprId;
use mote_types::sig::declaration_site;
use mote_types::{def_map, generics_of, instance_body};

use crate::layouts::Types;
use crate::mono::Instance;

/// The size above which a copy is large.
const LARGE: u64 = 256;

query! {
    /// W4005 for the large values that one instance copies.
    pub struct LargeCopies as fn large_copies(cx, key: (Instance, Target)) -> () {
        let ((def, args), target) = key;
        let map = def_map(cx, ());
        let body = instance_body(cx, (def, args));
        let Some((file, start)) = declaration_site(cx, &map, def) else {
            return;
        };
        let params = &generics_of(cx, def).params;
        let mut ignored = Vec::new();
        let facts =
            mote_types::borrow::check(cx, &map, def, params, &body.typed, &mut ignored);
        #[allow(clippy::disallowed_methods)] // sorted below
        let mut copies: Vec<ExprId> = facts.copies.iter().copied().collect();
        copies.sort_unstable();
        let mut types = Types::new(cx, target);
        for id in copies {
            let copy = body.typed.expr(id);
            let size = types.layout(copy.ty).size;
            if size <= LARGE {
                continue;
            }
            let span = Span::new(file, start + copy.span.lo(), start + copy.span.hi());
            let diag = Diag::warning(Code::W4005, format!("this copies {size} bytes"))
                .primary(span, "")
                .rule("Copying a value takes time that grows with its size.")
                .help("pass it to a parameter that reads it, or hold it in a `List`");
            cx.diags(|sink| {
                diag.emit_warning(sink);
            });
        }
    }
}
