//! The values of the built-ins that an instance decides.

use std::sync::Arc;

use mote_base::{FileId, Span};
use mote_layout::{Variants, layout_of};
use mote_types::body::Intrinsic;
use mote_types::comptime::{ConstValue, has_indirections, source_position};
use mote_types::generics::type_name;
use mote_types::reflect::{Placed, Reflect};
use mote_types::{Predicate, Ty, TyList, holds};

use super::{Diverged, Lowered, Lowerer};

impl Lowerer<'_, '_> {
    pub(crate) fn intrinsic(
        &mut self,
        which: Intrinsic,
        types: TyList,
        ty: Ty,
        span: Span,
    ) -> Lowered {
        let value = self.intrinsic_value(which, types, ty, span)?;
        self.materialize(&value, ty, span)
    }

    fn intrinsic_value(
        &mut self,
        which: Intrinsic,
        types: TyList,
        ty: Ty,
        span: Span,
    ) -> Result<ConstValue, Diverged> {
        let of = types.as_slice().first().copied();
        let text = |t: &str| ConstValue::Str(Arc::from(t));
        let int = |v: u64| ConstValue::Int(v.into());
        Ok(match (which, of) {
            (Intrinsic::InComptime, _) => ConstValue::Bool(self.refs.is_some()),
            (Intrinsic::ConstParameter, Some(of)) => {
                let Ty::Len(bits, _) = of else {
                    self.unsupported(span, "a const argument without a value");
                    return Err(Diverged);
                };
                match ty {
                    Ty::Bool => ConstValue::Bool(bits != 0),
                    Ty::Char => ConstValue::Char(char::from_u32(bits as u32).unwrap_or_default()),
                    _ => ConstValue::Int(bits.into()),
                }
            }
            (Intrinsic::Location, _) => {
                let at = self.offset + span.lo();
                let position = source_position(self.cx, FileId::from_u32(self.file), at);
                let name = self.map.def(self.body_instance.0);
                ConstValue::Struct(vec![
                    text(&position.file),
                    int(position.line.into()),
                    int(position.column.into()),
                    text(name.map_or("", |d| d.name.as_str())),
                ])
            }
            (Intrinsic::Implements(trait_), Some(_)) => {
                let goal = Predicate {
                    trait_,
                    args: types,
                    bindings: Vec::new(),
                    shape: None,
                };
                ConstValue::Bool(holds(self.cx, &[], &goal))
            }
            (Intrinsic::HasIndirections, Some(of)) => {
                ConstValue::Bool(has_indirections(self.cx, of))
            }
            (Intrinsic::TypeName, Some(of)) => text(&type_name(&self.map, of)),
            (Intrinsic::TypeInfo | Intrinsic::Fields | Intrinsic::Variants, Some(of)) => {
                self.reflected(which, of, span)?
            }
            (which, Some(of)) => {
                let Some(layout) = layout_of(self.cx, (of, self.types.target)) else {
                    self.unsupported(span, "a layout query of a type without a layout");
                    return Err(Diverged);
                };
                match which {
                    Intrinsic::SizeOf => int(layout.size),
                    Intrinsic::AlignOf => int(layout.align),
                    Intrinsic::HasPadding => ConstValue::Bool(!layout.padding.is_empty()),
                    Intrinsic::OffsetOf(field) => int(layout
                        .fields
                        .offsets
                        .get(field as usize)
                        .copied()
                        .unwrap_or(0)),
                    _ => mote_base::ice!("a built-in without a type argument"),
                }
            }
            _ => mote_base::ice!("a built-in without a type argument"),
        })
    }
}

impl Lowerer<'_, '_> {
    /// What `@type_info`, `@fields` or `@variants` gives for `of`.
    fn reflected(&mut self, which: Intrinsic, of: Ty, span: Span) -> Result<ConstValue, Diverged> {
        let Some(layout) = layout_of(self.cx, (of, self.types.target)) else {
            self.unsupported(span, "reflection of a type without a layout");
            return Err(Diverged);
        };
        let offsets = match &layout.variants {
            Variants::Single => vec![layout.fields.offsets.to_vec()],
            Variants::Tagged { variants, .. } | Variants::Niche { variants, .. } => {
                variants.iter().map(|v| v.fields.offsets.to_vec()).collect()
            }
        };
        let (method, args) = self.body_instance;
        let from = mote_types::asking_module(self.cx, &self.map, method, args.as_slice(), of);
        let reflect = Reflect {
            cx: self.cx,
            map: &self.map,
            from,
            placed: Placed {
                size: layout.size,
                align: layout.align,
                offsets,
            },
        };
        Ok(match which {
            Intrinsic::Fields => ConstValue::List(reflect.fields(of)),
            Intrinsic::Variants => ConstValue::List(reflect.variants(of)),
            _ => reflect.type_info(of),
        })
    }
}
