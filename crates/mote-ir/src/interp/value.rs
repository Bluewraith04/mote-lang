//! Compile time values as bytes, laid out as compiled code lays them out.

use std::sync::Arc;

use mote_base::Target;
use mote_db::Cx;
use mote_layout::{Layout, Variants, layout_of};
use mote_types::comptime::ConstValue;
use mote_types::reflect::{numbered_type, type_number};
use mote_types::ty::FloatTy;
use mote_types::{Ty, adt_instance, def_map};

use super::memory::{Blob, Ptr};
use crate::lower::instance_name;
use crate::mono::Instance;

/// What holds the parts of a value that are not in its own bytes.
pub trait Heap {
    /// A pointer to a string object.
    fn string(&mut self, text: &Arc<str>) -> Option<Ptr>;
    /// A pointer to a list object that stays, with these elements `stride`
    /// bytes apart from `first` on.
    fn list(&mut self, items: Vec<Blob>, stride: u64, first: u64) -> Option<Ptr>;
    /// A pointer to constant elements `stride` bytes apart.
    fn array(&mut self, items: Vec<Blob>, stride: u64) -> Option<Ptr>;
    fn read_string(&self, ptr: Ptr, length: Option<u64>) -> Option<Arc<str>>;
    fn read_list(&self, ptr: Ptr, stride: u64, first: u64) -> Option<Vec<Blob>>;
    fn read_array(&self, ptr: Ptr, stride: u64, count: u64) -> Option<Vec<Blob>>;
    /// The code address of the function `instance`, named `name`.
    fn function(&mut self, name: String, instance: Instance) -> Option<u64>;
    fn read_function(&self, address: u64) -> Option<Instance>;
}

/// Reads and writes values of source types.
pub struct Codec<'a, 'cx> {
    pub cx: &'a Cx<'cx>,
    pub target: Target,
}

/// What a type is made of.
pub enum Shape {
    Bool,
    Char,
    Int,
    Float,
    String,
    StrSlice,
    /// Elements one after another.
    Array(Ty, u64),
    /// `List`, a pointer to its object.
    List(Ty),
    /// A length and the address of the elements.
    Slice(Ty),
    /// The field types of each variant; a struct has one.
    Adt(Vec<Vec<Ty>>),
    /// A code address and an environment.
    Function,
    /// No bytes.
    Nothing,
}

impl Codec<'_, '_> {
    pub fn layout(&self, ty: Ty) -> Option<Arc<Layout>> {
        layout_of(self.cx, (ty, self.target))
    }

    pub fn shape(&self, ty: Ty) -> Shape {
        match ty {
            Ty::Bool => Shape::Bool,
            Ty::Char => Shape::Char,
            Ty::Int(_) => Shape::Int,
            Ty::Float(_) => Shape::Float,
            Ty::String => Shape::String,
            Ty::StrSlice => Shape::StrSlice,
            Ty::Fn(..) => Shape::Function,
            Ty::Adt(def, args) => {
                let map = def_map(self.cx, ());
                let of = args.as_slice();
                if map.array_def() == Some(def)
                    && let [element, Ty::Len(length, _)] = *of
                {
                    return Shape::Array(element, length);
                }
                if map.std_item("list", "List") == Some(def)
                    && let Some(&element) = of.first()
                {
                    return Shape::List(element);
                }
                if let Some(element) = map.slice_element(ty) {
                    return Shape::Slice(element);
                }
                match adt_instance(self.cx, (def, args)) {
                    Some(adt) => Shape::Adt(
                        adt.variants
                            .iter()
                            .map(|v| v.fields.iter().map(|f| f.ty).collect())
                            .collect(),
                    ),
                    None => Shape::Nothing,
                }
            }
            _ => Shape::Nothing,
        }
    }

    /// The bytes from one element of a list to the next, and those before the
    /// first.
    fn list_places(&self, element: Ty) -> Option<(u64, u64)> {
        let layout = self.layout(element)?;
        let first = 32u64.next_multiple_of(layout.align.max(16));
        Some((layout.size, first))
    }

    /// The offsets of the fields of each variant.
    fn offsets(layout: &Layout) -> Vec<&[u64]> {
        match &layout.variants {
            Variants::Single => vec![&layout.fields.offsets],
            Variants::Tagged { variants, .. } | Variants::Niche { variants, .. } => {
                variants.iter().map(|v| &v.fields.offsets[..]).collect()
            }
        }
    }

    fn pointer_bytes(&self) -> u64 {
        self.target.spec().pointer_bytes()
    }

    /// The bytes of a value of `ty`.
    pub fn encode(&self, value: &ConstValue, ty: Ty, heap: &mut dyn Heap) -> Option<Blob> {
        let layout = self.layout(ty)?;
        let mut out = Blob::zeroed(layout.size);
        if layout.size == 0 {
            return Some(out);
        }
        match (value, self.shape(ty)) {
            (ConstValue::Bool(b), _) => out.set_int(0, layout.size, u128::from(*b)),
            (ConstValue::Char(c), _) => out.set_int(0, layout.size, u128::from(u32::from(*c))),
            (ConstValue::Type(of), _) => out.set_int(0, layout.size, u128::from(type_number(*of))),
            (ConstValue::Int(v), _) => out.set_int(0, layout.size, *v),
            (ConstValue::Float(bits), _) => out.set_int(0, layout.size, u128::from(*bits)),
            (ConstValue::Str(text), Shape::String) => {
                out.set_ptr(0, layout.size, heap.string(text)?);
            }
            (ConstValue::Str(text), Shape::StrSlice) => {
                let offsets = Self::offsets(&layout);
                let &[length_at, data_at] = *offsets.first()? else {
                    return None;
                };
                out.set_int(length_at, 8, text.len() as u128);
                // The bytes of a string object start after its header.
                let mut data = heap.string(text)?;
                data.offset += STRING_BYTES;
                out.set_ptr(data_at, self.pointer_bytes(), data);
            }
            (ConstValue::Struct(elements), Shape::Array(element, _)) => {
                let stride = self.layout(element)?.size;
                for (at, value) in elements.iter().enumerate() {
                    let blob = self.encode(value, element, heap)?;
                    out.write(stride * at as u64, &blob);
                }
            }
            (ConstValue::Struct(fields), Shape::Adt(types)) => {
                let offsets = Self::offsets(&layout);
                for ((value, &ty), &at) in fields.iter().zip(types.first()?).zip(*offsets.first()?)
                {
                    let blob = self.encode(value, ty, heap)?;
                    out.write(at, &blob);
                }
            }
            (ConstValue::Variant(variant, fields), Shape::Adt(types)) => {
                let at = *variant as usize;
                let offsets = Self::offsets(&layout);
                for ((value, &ty), &offset) in
                    fields.iter().zip(types.get(at)?).zip(*offsets.get(at)?)
                {
                    let blob = self.encode(value, ty, heap)?;
                    out.write(offset, &blob);
                }
                match &layout.variants {
                    Variants::Single => {}
                    Variants::Tagged { tag, variants } => {
                        out.set_int(0, tag.size(), variants.get(at)?.tag.unwrap_or(0));
                    }
                    Variants::Niche {
                        untagged,
                        niche,
                        variants,
                    } => {
                        if at != *untagged as usize {
                            let mark = variants.get(at)?.tag?;
                            out.set_int(niche.offset, niche.scalar.size(), mark);
                        }
                    }
                }
            }
            (ConstValue::List(items), Shape::List(element)) => {
                let (stride, first) = self.list_places(element)?;
                let mut blobs = Vec::with_capacity(items.len());
                for item in items {
                    blobs.push(self.encode(item, element, heap)?);
                }
                out.set_ptr(0, layout.size, heap.list(blobs, stride, first)?);
            }
            (ConstValue::List(items), Shape::Slice(element)) => {
                let offsets = Self::offsets(&layout);
                let &[length_at, data_at] = *offsets.first()? else {
                    return None;
                };
                let stride = self.layout(element)?.size;
                let mut blobs = Vec::with_capacity(items.len());
                for item in items {
                    blobs.push(self.encode(item, element, heap)?);
                }
                out.set_int(length_at, 8, items.len() as u128);
                let data = heap.array(blobs, stride)?;
                out.set_ptr(data_at, self.pointer_bytes(), data);
            }
            (ConstValue::Function(def, args), Shape::Function) => {
                let map = def_map(self.cx, ());
                let name = instance_name(self.cx, &map, *def, *args);
                let address = heap.function(name, (*def, *args))?;
                out.set_int(0, self.pointer_bytes(), u128::from(address));
            }
            (ConstValue::Null, _) => {}
            _ => return None,
        }
        Some(out)
    }

    /// The value the bytes of a `ty` hold.
    pub fn decode(&self, blob: &Blob, ty: Ty, heap: &dyn Heap) -> Option<ConstValue> {
        let layout = self.layout(ty)?;
        let size = layout.size;
        if !blob.holds(0, size) {
            return None;
        }
        let part = |offset: u64, ty: Ty| {
            let size = self.layout(ty)?.size;
            blob.holds(offset, size).then(|| blob.slice(offset, size))
        };
        Some(match self.shape(ty) {
            Shape::Bool => ConstValue::Bool(blob.int(0, size) != 0),
            Shape::Char => ConstValue::Char(char::from_u32(blob.int(0, size) as u32)?),
            Shape::Int => ConstValue::Int(blob.int(0, size)),
            Shape::Float => {
                let bits = blob.int(0, size) as u64;
                ConstValue::Float(match ty {
                    Ty::Float(FloatTy::F32) => bits & u64::from(u32::MAX),
                    _ => bits,
                })
            }
            Shape::String => ConstValue::Str(heap.read_string(*blob.ptrs.get(&0)?, None)?),
            Shape::StrSlice => {
                let offsets = Self::offsets(&layout);
                let &[length_at, data_at] = *offsets.first()? else {
                    return None;
                };
                let length = blob.int(length_at, 8) as u64;
                let data = *blob.ptrs.get(&data_at)?;
                ConstValue::Str(heap.read_string(data, Some(length))?)
            }
            Shape::Array(element, length) => {
                let stride = self.layout(element)?.size;
                let mut elements = Vec::new();
                for at in 0..length {
                    let part = part(stride * at, element)?;
                    elements.push(mote_base::stack_guard(|| {
                        self.decode(&part, element, heap)
                    })?);
                }
                ConstValue::Struct(elements)
            }
            Shape::List(element) => {
                let (stride, first) = self.list_places(element)?;
                let object = *blob.ptrs.get(&0)?;
                let mut items = Vec::new();
                for item in heap.read_list(object, stride, first)? {
                    items.push(mote_base::stack_guard(|| {
                        self.decode(&item, element, heap)
                    })?);
                }
                ConstValue::List(items)
            }
            Shape::Slice(element) => {
                let offsets = Self::offsets(&layout);
                let &[length_at, data_at] = *offsets.first()? else {
                    return None;
                };
                let length = blob.int(length_at, 8) as u64;
                let data = *blob.ptrs.get(&data_at)?;
                let stride = self.layout(element)?.size;
                let mut items = Vec::new();
                for item in heap.read_array(data, stride, length)? {
                    items.push(mote_base::stack_guard(|| {
                        self.decode(&item, element, heap)
                    })?);
                }
                ConstValue::List(items)
            }
            Shape::Adt(types) => {
                let map = def_map(self.cx, ());
                if matches!(ty, Ty::Adt(def, _) if map.std_item("reflect", "Type") == Some(def)) {
                    let number = blob.int(0, size) as u64;
                    return Some(ConstValue::Type(numbered_type(number)?));
                }
                let is_enum = matches!(ty, Ty::Adt(def, _)
                    if map.def(def).is_some_and(|d| d.kind == mote_types::ty::DefKind::Enum));
                let at = match &layout.variants {
                    Variants::Single => 0,
                    Variants::Tagged { tag, variants } => {
                        let found = blob.int(0, tag.size());
                        variants.iter().position(|v| v.tag.unwrap_or(0) == found)?
                    }
                    Variants::Niche {
                        untagged,
                        niche,
                        variants,
                    } => {
                        let found = blob.int(niche.offset, niche.scalar.size());
                        variants
                            .iter()
                            .position(|v| v.tag == Some(found))
                            .unwrap_or(*untagged as usize)
                    }
                };
                let offsets = Self::offsets(&layout);
                let mut fields = Vec::new();
                for (&ty, &offset) in types.get(at)?.iter().zip(*offsets.get(at)?) {
                    let part = part(offset, ty)?;
                    fields.push(mote_base::stack_guard(|| self.decode(&part, ty, heap))?);
                }
                if is_enum {
                    ConstValue::Variant(at as u32, fields)
                } else {
                    ConstValue::Struct(fields)
                }
            }
            Shape::Function => {
                let width = self.pointer_bytes();
                // An environment is memory of the evaluation.
                if blob.int(width, width) != 0 || blob.ptrs.contains_key(&width) {
                    return None;
                }
                let (def, args) = heap.read_function(blob.int(0, width) as u64)?;
                ConstValue::Function(def, args)
            }
            Shape::Nothing => ConstValue::Null,
        })
    }
}

/// Where the bytes of a string object start.
pub const STRING_BYTES: u64 = 32;

/// The object of a string: a header word, a zero word, the length, the
/// capacity and the bytes.
pub fn string_object(text: &str) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(text.len() + STRING_BYTES as usize);
    // The immortal flag is the second bit of the upper half of word 0.
    bytes.extend_from_slice(&(1u64 << 33).to_le_bytes());
    bytes.extend_from_slice(&0u64.to_le_bytes());
    let length = text.len() as u64;
    bytes.extend_from_slice(&length.to_le_bytes());
    bytes.extend_from_slice(&length.to_le_bytes());
    bytes.extend_from_slice(text.as_bytes());
    bytes
}
