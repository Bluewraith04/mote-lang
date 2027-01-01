//! The IR types of source types, and the aggregate layouts behind them.

use std::sync::Arc;

use mote_base::FxHashMap;
use mote_base::{Target, TargetSpec};
use mote_db::Cx;
use mote_layout::{Abi, Layout, Scalar, ScalarKind, Variants, layout_of, payload_layout};
use mote_types::callable::closure;
use mote_types::sig::AdtSig;
use mote_types::ty::DefId;
use mote_types::{Ty, TyList, adt_instance, argument_names, def_map, type_name};

use crate::ir::{AggClass, AggField, AggId, AggLayout, AggVariant, FieldKind, Function, Tag, Type};

/// The bytes of the header of a heap object.
const HEADER: u64 = 16;

/// The IR type of a scalar of a layout.
pub fn scalar_type(scalar: Scalar) -> Type {
    match scalar.kind {
        ScalarKind::Int { .. } => Type::int(scalar.bits).unwrap_or_else(|| {
            mote_base::ice!("an integer of {} bits has no IR type", scalar.bits)
        }),
        ScalarKind::Float => {
            if scalar.bits == 32 {
                Type::F32
            } else {
                Type::F64
            }
        }
        ScalarKind::Pointer => Type::Ptr,
    }
}

/// Source types seen as IR types, with the layouts of the aggregates met.
pub struct Types<'a, 'cx> {
    cx: &'a Cx<'cx>,
    pub target: Target,
    aggs: FxHashMap<Ty, Option<AggId>>,
    /// The fields of class objects.
    payloads: FxHashMap<Ty, Option<AggId>>,
    /// Set when a type that is too large was met; it has been reported.
    pub too_large: bool,
}

impl<'a, 'cx> Types<'a, 'cx> {
    pub fn new(cx: &'a Cx<'cx>, target: Target) -> Self {
        Types {
            cx,
            target,
            aggs: FxHashMap::default(),
            payloads: FxHashMap::default(),
            too_large: false,
        }
    }

    pub fn spec(&self) -> TargetSpec {
        self.target.spec()
    }

    /// The layout of a type; one that is too large gives a layout of nothing.
    pub fn layout(&mut self, ty: Ty) -> Arc<Layout> {
        match layout_of(self.cx, (ty, self.target)) {
            Some(layout) => layout,
            None => {
                self.too_large = true;
                layout_of(self.cx, (Ty::Null, self.target)).unwrap_or_else(|| {
                    mote_base::ice!("the layout of Null was asked for and is missing")
                })
            }
        }
    }

    /// Whether values of the type take no bytes or cannot exist.
    pub fn is_erased(&mut self, ty: Ty) -> bool {
        let layout = self.layout(ty);
        layout.size == 0 || layout.uninhabited
    }

    /// The IR type of a value of `ty`, `None` for one that has no value.
    pub fn value_type(&mut self, f: &mut Function, ty: Ty) -> Option<Type> {
        if matches!(ty, Ty::Null | Ty::Never) || self.is_erased(ty) {
            return None;
        }
        Some(match def_map(self.cx, ()).represented(ty) {
            Ty::Adt(def, _) if def_map(self.cx, ()).is_class(def) => Type::Ptr,
            Ty::Adt(..) | Ty::StrSlice | Ty::Fn(..) | Ty::Closure(..) | Ty::Dyn(..) => {
                Type::Agg(self.agg(f, ty)?)
            }
            Ty::Param(_) | Ty::Var(_) | Ty::Error => {
                mote_base::ice!("the type {ty:?} reached the IR")
            }
            _ => match self.layout(ty).abi {
                Abi::Scalar(scalar) => scalar_type(scalar),
                _ => mote_base::ice!("the type {ty:?} is not a scalar"),
            },
        })
    }

    /// The aggregate layout of a struct, enum or string slice.
    pub fn agg(&mut self, f: &mut Function, ty: Ty) -> Option<AggId> {
        // Every slice has the one layout of a `StrSlice`.
        let ty = def_map(self.cx, ()).represented(ty);
        if let Some(&known) = self.aggs.get(&ty) {
            return known;
        }
        let layout = self.layout(ty);
        if layout.size == 0 || layout.uninhabited {
            self.aggs.insert(ty, None);
            return None;
        }
        let (name, variants) = match self.array(ty) {
            // Elements are reached by address, so an array lists no field.
            Some(_) => (self.array_name(ty), vec![Vec::new()]),
            None => self.shape(ty),
        };
        let id = self.aggregate(f, name, variants, &layout);
        self.aggs.insert(ty, Some(id));
        Some(id)
    }

    /// The fields of a class object as an aggregate, and how far they are from
    /// its start. No aggregate stands for fields that take no bytes.
    pub fn payload(&mut self, f: &mut Function, ty: Ty) -> (Option<AggId>, u64) {
        let Ty::Adt(def, args) = ty else {
            mote_base::ice!("the type {ty:?} is not a class");
        };
        let Some(layout) = payload_layout(self.cx, (def, args, self.target)) else {
            self.too_large = true;
            return (None, HEADER);
        };
        let start = round_up(HEADER, layout.align);
        if let Some(&known) = self.payloads.get(&ty) {
            return (known, start);
        }
        let id = (layout.size != 0).then(|| {
            let Some(adt) = adt_instance(self.cx, (def, args)) else {
                mote_base::ice!("the layout of a definition that is not a type was asked for");
            };
            let name = self.name_of(def, args);
            self.aggregate(f, name, field_types(&adt), &layout)
        });
        self.payloads.insert(ty, id);
        (id, start)
    }

    /// The size and alignment of the fields of a class object.
    pub fn payload_size(&mut self, ty: Ty) -> (u64, u64) {
        let Ty::Adt(def, args) = ty else {
            mote_base::ice!("the type {ty:?} is not a class");
        };
        match payload_layout(self.cx, (def, args, self.target)) {
            Some(layout) => (layout.size, layout.align),
            None => {
                self.too_large = true;
                (0, 1)
            }
        }
    }

    /// Adds the aggregate of the layout to the function.
    fn aggregate(
        &mut self,
        f: &mut Function,
        name: String,
        variants: Vec<Vec<Ty>>,
        layout: &Layout,
    ) -> AggId {
        let class = match layout.abi {
            Abi::Scalar(a) => AggClass::Regs(vec![(0, scalar_type(a))]),
            Abi::ScalarPair(a, b) => {
                let second = round_up(a.size(), b.size().max(1));
                AggClass::Regs(vec![(0, scalar_type(a)), (second, scalar_type(b))])
            }
            Abi::Aggregate => AggClass::Memory,
            Abi::Uninhabited => AggClass::Zst,
        };
        let tag = match &layout.variants {
            Variants::Single => Tag::None,
            Variants::Tagged { tag, variants } => Tag::Tagged {
                ty: scalar_type(*tag),
                marks: variants.iter().map(|v| v.tag.unwrap_or(0)).collect(),
            },
            Variants::Niche {
                untagged,
                niche,
                variants,
            } => Tag::Niche {
                offset: niche.offset,
                // A tag is compared as an integer, a pointer one too.
                ty: match scalar_type(niche.scalar) {
                    Type::Ptr => f.pointer_int(),
                    ty => ty,
                },
                untagged: *untagged,
                marks: variants.iter().map(|v| v.tag).collect(),
            },
        };
        let offsets = variant_offsets(layout);
        let mut out = Vec::new();
        for (variant, offsets) in variants.iter().zip(offsets) {
            let mut fields = Vec::new();
            for (&field_ty, &offset) in variant.iter().zip(&offsets) {
                let kind = self.field_kind(f, field_ty);
                fields.push(AggField { offset, kind });
            }
            out.push(AggVariant { fields });
        }
        f.aggs.push(AggLayout {
            name,
            size: layout.size,
            align: layout.align,
            class,
            variants: out,
            tag,
        });
        AggId(f.aggs.len() as u32 - 1)
    }

    /// The element type and length of a fixed array.
    pub fn array(&self, ty: Ty) -> Option<(Ty, u64)> {
        let Ty::Adt(def, args) = ty else {
            return None;
        };
        match *args.as_slice() {
            [element, Ty::Len(length, _)] if def_map(self.cx, ()).array_def() == Some(def) => {
                Some((element, length))
            }
            _ => None,
        }
    }

    fn array_name(&self, ty: Ty) -> String {
        match ty {
            Ty::Adt(def, args) => self.name_of(def, args),
            _ => mote_base::ice!("the type {ty:?} is not an array"),
        }
    }

    fn field_kind(&mut self, f: &mut Function, ty: Ty) -> FieldKind {
        match self.value_type(f, ty) {
            None => FieldKind::Zst,
            Some(Type::Agg(id)) => FieldKind::Agg(id),
            Some(scalar) => FieldKind::Scalar(scalar),
        }
    }

    /// The name and the field types of each variant.
    fn shape(&mut self, ty: Ty) -> (String, Vec<Vec<Ty>>) {
        match ty {
            Ty::StrSlice => ("StrSlice".to_string(), vec![vec![Ty::INT, Ty::String]]),
            Ty::Adt(def, args) => {
                let Some(adt) = adt_instance(self.cx, (def, args)) else {
                    mote_base::ice!("the layout of a definition that is not a type was asked for");
                };
                (self.name_of(def, args), field_types(&adt))
            }
            // The code and the environment; each is a pointer, as the data of
            // a `String` is.
            Ty::Fn(..) | Ty::Dyn(..) => {
                let name = type_name(&def_map(self.cx, ()), ty);
                (name, vec![vec![Ty::String, Ty::String]])
            }
            Ty::Closure(..) => {
                let count = closure(ty).map_or(0, |c| c.captures.len());
                (
                    type_name(&def_map(self.cx, ()), ty),
                    vec![vec![Ty::String; count]],
                )
            }
            _ => mote_base::ice!("the type {ty:?} has no aggregate layout"),
        }
    }

    fn name_of(&self, def: DefId, args: TyList) -> String {
        let map = def_map(self.cx, ());
        let mut name = map
            .def(def)
            .map_or_else(|| "?".to_string(), |d| d.name.as_str().to_string());
        name.push_str(&argument_names(&map, args));
        name
    }
}

fn field_types(adt: &AdtSig) -> Vec<Vec<Ty>> {
    adt.variants
        .iter()
        .map(|v| v.fields.iter().map(|f| f.ty).collect())
        .collect()
}

/// The offsets of the fields of each variant.
fn variant_offsets(layout: &Layout) -> Vec<Vec<u64>> {
    match &layout.variants {
        Variants::Single => vec![layout.fields.offsets.clone()],
        Variants::Tagged { variants, .. } | Variants::Niche { variants, .. } => {
            variants.iter().map(|v| v.fields.offsets.clone()).collect()
        }
    }
}

fn round_up(value: u64, align: u64) -> u64 {
    value.next_multiple_of(align)
}
