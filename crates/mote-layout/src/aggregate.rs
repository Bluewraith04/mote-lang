//! Structs and enums, from the layouts of their fields.
//!
//! Offsets saturate at `u64::MAX`, which is larger than any limit.

use std::ops::Range;
use std::sync::Arc;

use crate::layout::{Abi, Fields, Layout, Niche, Scalar, ScalarKind, Variant, Variants, mask};

/// The field that carries a type past the largest size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Overflow {
    pub variant: usize,
    pub field: usize,
}

/// The order of fields in memory; zero-sized fields always come first.
#[derive(Clone, Copy)]
enum Order {
    LargestAlignFirst,
    SmallestAlignFirst,
}

/// Fields placed one after another.
struct Placed {
    fields: Fields,
    /// Field numbers in memory order.
    memory_order: Vec<usize>,
    end: u64,
    align: u64,
}

impl Placed {
    /// The size of the fields as a struct of their own.
    fn size(&self) -> u64 {
        round_up(self.end, self.align)
    }

    fn shift(&mut self, by: u64) {
        for offset in &mut self.fields.offsets {
            *offset = offset.saturating_add(by);
        }
    }
}

fn round_up(value: u64, align: u64) -> u64 {
    value.checked_next_multiple_of(align).unwrap_or(u64::MAX)
}

fn place(fields: &[Arc<Layout>], start: u64, order: Order) -> Placed {
    let mut memory_order: Vec<usize> = (0..fields.len()).collect();
    // The sort is stable: ties keep declaration order.
    memory_order.sort_by_key(|&at| {
        let field = &fields[at];
        let rank = match order {
            Order::LargestAlignFirst => u64::MAX - field.align,
            Order::SmallestAlignFirst => field.align,
        };
        (!field.is_zero_sized(), rank)
    });
    let mut offsets = vec![0; fields.len()];
    let mut memory_index = vec![0; fields.len()];
    let mut end = start;
    let mut align = 1;
    for (position, &at) in memory_order.iter().enumerate() {
        let field = &fields[at];
        offsets[at] = round_up(end, field.align);
        memory_index[at] = position as u32;
        end = offsets[at].saturating_add(field.size);
        align = align.max(field.align);
    }
    Placed {
        fields: Fields {
            offsets,
            memory_index,
        },
        memory_order,
        end,
        align,
    }
}

/// The largest niche of the fields; ties go to the field `order` gives first.
fn largest_niche(
    fields: &[Arc<Layout>],
    offsets: &[u64],
    order: impl IntoIterator<Item = usize>,
) -> Option<Niche> {
    let mut best: Option<Niche> = None;
    for at in order {
        let Some(niche) = fields[at].niche else {
            continue;
        };
        if best.is_none_or(|b| niche.available() > b.available()) {
            best = Some(Niche {
                offset: offsets[at] + niche.offset,
                ..niche
            });
        }
    }
    best
}

/// One or two scalar fields travel as scalars.
fn fields_abi(fields: &[Arc<Layout>], placed: &Placed) -> Abi {
    let mut sized = placed
        .memory_order
        .iter()
        .map(|&at| &fields[at])
        .filter(|f| !f.is_zero_sized())
        .map(|f| f.abi);
    match (sized.next(), sized.next(), sized.next()) {
        (Some(Abi::Scalar(a)), None, _) => Abi::Scalar(a),
        (Some(Abi::Scalar(a)), Some(Abi::Scalar(b)), None) => Abi::ScalarPair(a, b),
        _ => Abi::Aggregate,
    }
}

/// The byte ranges of `[0, size)` outside every range of `used`.
fn gaps(size: u64, mut used: Vec<Range<u64>>) -> Vec<Range<u64>> {
    used.sort_by_key(|r| r.start);
    let mut out = Vec::new();
    let mut covered = 0;
    for range in used {
        if range.start > covered {
            out.push(covered..range.start);
        }
        covered = covered.max(range.end);
    }
    if size > covered {
        out.push(covered..size);
    }
    out
}

fn extents(fields: &[Arc<Layout>], offsets: &[u64]) -> impl Iterator<Item = Range<u64>> {
    fields
        .iter()
        .zip(offsets)
        .map(|(field, &at)| at..at + field.size)
}

/// Fails on the first field in memory order that ends past `max`.
fn bounded(
    size: u64,
    max: u64,
    variant: usize,
    fields: &[Arc<Layout>],
    placed: &Placed,
) -> Result<(), Overflow> {
    if size <= max {
        return Ok(());
    }
    let past = |at: &usize| placed.fields.offsets[*at].saturating_add(fields[*at].size) > max;
    // Rounding up alone may pass the limit; the last field is named then.
    let field = placed
        .memory_order
        .iter()
        .copied()
        .find(past)
        .or_else(|| placed.memory_order.last().copied())
        .unwrap_or(0);
    Err(Overflow { variant, field })
}

fn uninhabited(fields: &[Arc<Layout>]) -> bool {
    fields.iter().any(|f| f.uninhabited)
}

pub(crate) fn structure(fields: &[Arc<Layout>], max: u64) -> Result<Layout, Overflow> {
    let placed = place(fields, 0, Order::LargestAlignFirst);
    let size = placed.size();
    bounded(size, max, 0, fields, &placed)?;
    let uninhabited = uninhabited(fields);
    Ok(Layout {
        size,
        align: placed.align,
        abi: if uninhabited {
            Abi::Uninhabited
        } else {
            fields_abi(fields, &placed)
        },
        niche: largest_niche(fields, &placed.fields.offsets, 0..fields.len()),
        padding: gaps(size, extents(fields, &placed.fields.offsets).collect()),
        fields: placed.fields,
        variants: Variants::Single,
        uninhabited,
    })
}

/// A type with no field and no stored tag.
pub(crate) fn empty(uninhabited: bool) -> Layout {
    Layout {
        size: 0,
        align: 1,
        abi: if uninhabited {
            Abi::Uninhabited
        } else {
            Abi::Aggregate
        },
        fields: Fields::default(),
        variants: Variants::Single,
        niche: None,
        uninhabited,
        padding: Vec::new(),
    }
}

/// `length` elements in a row, `None` if they pass `max`. It has no field list.
pub(crate) fn array(element: &Arc<Layout>, length: u64, max: u64) -> Option<Layout> {
    // One or two elements travel as the scalars of a struct of them.
    if (1..=2).contains(&length) {
        let fields = vec![element.clone(); length as usize];
        return structure(&fields, max).ok().map(|layout| Layout {
            fields: Fields::default(),
            ..layout
        });
    }
    // An element's size is a multiple of its alignment, so it is the stride.
    let size = element.size.checked_mul(length).filter(|&s| s <= max)?;
    let uninhabited = length > 0 && element.uninhabited;
    // The gaps of the first 64 elements are listed.
    let padding = (0..length.min(64))
        .flat_map(|at| {
            let start = at * element.size;
            let gaps = element.padding.iter();
            gaps.map(move |gap| start + gap.start..start + gap.end)
        })
        .collect();
    Some(Layout {
        size,
        align: element.align,
        abi: if uninhabited {
            Abi::Uninhabited
        } else {
            Abi::Aggregate
        },
        fields: Fields::default(),
        variants: Variants::Single,
        niche: element.niche.filter(|_| length > 0),
        uninhabited,
        padding,
    })
}

/// An enum whose variants are all units, stored as its `Int32` discriminant.
pub(crate) fn c_like(discriminants: &[i128]) -> Layout {
    let (Some(&low), Some(&high)) = (discriminants.iter().min(), discriminants.iter().max()) else {
        return empty(true);
    };
    if discriminants.len() == 1 {
        return empty(false);
    }
    let bits = 32;
    let pattern = |value: i128| value as u128 & mask(bits);
    let tag = Scalar {
        kind: ScalarKind::Int { signed: true },
        bits,
        valid: (pattern(low), pattern(high)),
    };
    let variants = discriminants
        .iter()
        .map(|&value| Variant {
            fields: Fields::default(),
            tag: Some(pattern(value)),
        })
        .collect();
    Layout {
        size: tag.size(),
        align: tag.size(),
        abi: Abi::Scalar(tag),
        fields: Fields::default(),
        niche: (tag.spare() > 0).then_some(Niche {
            offset: 0,
            scalar: tag,
        }),
        variants: Variants::Tagged { tag, variants },
        uninhabited: false,
        padding: Vec::new(),
    }
}

/// An enum with payloads, given the fields of each variant.
pub(crate) fn enumeration(variants: &[Vec<Arc<Layout>>], max: u64) -> Result<Layout, Overflow> {
    match variants {
        [] => return Ok(empty(true)),
        // Nothing to tell apart, so the enum is laid out as a struct.
        [only] => return structure(only, max),
        _ => {}
    }
    match niche_encoded(variants, max)? {
        Some(layout) => Ok(layout),
        None => tagged(variants, max),
    }
}

/// The layout without a stored tag, where the variants allow one.
fn niche_encoded(variants: &[Vec<Arc<Layout>>], max: u64) -> Result<Option<Layout>, Overflow> {
    if variants.len() < 2 {
        return Ok(None);
    }
    let mut placed: Vec<Placed> = variants
        .iter()
        .map(|fields| place(fields, 0, Order::SmallestAlignFirst))
        .collect();
    for (at, (fields, placement)) in variants.iter().zip(&placed).enumerate() {
        bounded(placement.size(), max, at, fields, placement)?;
    }
    let with_data: Vec<usize> = (0..placed.len()).filter(|&v| placed[v].end > 0).collect();
    // The largest, the first declared among equals.
    let largest = with_data.iter().copied().reduce(|best, v| {
        if placed[v].size() > placed[best].size() {
            v
        } else {
            best
        }
    });
    let Some(untagged) = largest else {
        return Ok(None);
    };
    let fields = &variants[untagged];
    let offsets = &placed[untagged].fields.offsets;
    let niche = if with_data.len() == 1 {
        largest_niche(fields, offsets, 0..fields.len())
    } else {
        // Ties go to the lowest offset.
        let order = placed[untagged].memory_order.iter().copied();
        largest_niche(fields, offsets, order)
    };
    let others = variants.len() as u128 - 1;
    let Some(niche) = niche.filter(|n| n.available() >= others) else {
        return Ok(None);
    };
    let size = placed[untagged].size();
    let after = niche.offset + niche.scalar.size();
    for (at, variant) in placed.iter_mut().enumerate() {
        if at == untagged || variant.end == 0 {
            continue;
        }
        if variant.size() > niche.offset {
            let start = round_up(after, variant.align);
            if start.saturating_add(variant.size()) > size {
                return Ok(None);
            }
            variant.shift(start);
        }
    }

    let align = placed.iter().map(|p| p.align).max().unwrap_or(1);
    let total = round_up(size, align);
    bounded(total, max, untagged, fields, &placed[untagged])?;
    let taken = niche.scalar.taking(others);
    let uninhabited = variants.iter().all(|v| uninhabited(v));
    let abi = if uninhabited {
        Abi::Uninhabited
    } else if with_data.len() > 1 {
        // Other variants keep data in bytes the scalars may not carry.
        Abi::Aggregate
    } else {
        match fields_abi(fields, &placed[untagged]) {
            Abi::Scalar(_) => Abi::Scalar(taken),
            Abi::ScalarPair(_, second) if niche.offset == 0 => Abi::ScalarPair(taken, second),
            Abi::ScalarPair(first, _) => Abi::ScalarPair(first, taken),
            other => other,
        }
    };
    let mut used = std::iter::once(niche.offset..after).collect::<Vec<_>>();
    for (fields, placement) in variants.iter().zip(&placed) {
        used.extend(extents(fields, &placement.fields.offsets));
    }
    let mut marks = (0..others).map(|k| niche.scalar.spare_value(k));
    let described = placed
        .into_iter()
        .enumerate()
        .map(|(at, placement)| Variant {
            fields: placement.fields,
            tag: (at != untagged).then(|| marks.next()).flatten(),
        })
        .collect();
    Ok(Some(Layout {
        size: total,
        align,
        abi,
        fields: Fields::default(),
        variants: Variants::Niche {
            untagged: untagged as u32,
            niche,
            variants: described,
        },
        niche: (taken.spare() > 0).then_some(Niche {
            offset: niche.offset,
            scalar: taken,
        }),
        uninhabited,
        padding: gaps(total, used),
    }))
}

/// The layout with a tag before the fields of every variant.
fn tagged(variants: &[Vec<Arc<Layout>>], max: u64) -> Result<Layout, Overflow> {
    let count = variants.len() as u128;
    let bits = match count {
        0..=0x100 => 8,
        0x101..=0x1_0000 => 16,
        _ => 32,
    };
    let tag = Scalar {
        kind: ScalarKind::Int { signed: false },
        bits,
        valid: (0, count - 1),
    };
    let placed: Vec<Placed> = variants
        .iter()
        .map(|fields| place(fields, tag.size(), Order::SmallestAlignFirst))
        .collect();
    let align = placed.iter().map(|p| p.align).fold(tag.size(), u64::max);
    let end = placed.iter().map(|p| p.end).fold(tag.size(), u64::max);
    let size = round_up(end, align);
    for (at, (fields, placement)) in variants.iter().zip(&placed).enumerate() {
        bounded(round_up(placement.end, align), max, at, fields, placement)?;
    }
    let uninhabited = variants.iter().all(|v| uninhabited(v));
    let mut used = std::iter::once(0..tag.size()).collect::<Vec<_>>();
    for (fields, placement) in variants.iter().zip(&placed) {
        used.extend(extents(fields, &placement.fields.offsets));
    }
    let described = placed
        .into_iter()
        .enumerate()
        .map(|(at, placement)| Variant {
            fields: placement.fields,
            tag: Some(at as u128),
        })
        .collect();
    Ok(Layout {
        size,
        align,
        abi: if uninhabited {
            Abi::Uninhabited
        } else if size == tag.size() {
            Abi::Scalar(tag)
        } else {
            Abi::Aggregate
        },
        fields: Fields::default(),
        niche: (tag.spare() > 0).then_some(Niche {
            offset: 0,
            scalar: tag,
        }),
        variants: Variants::Tagged {
            tag,
            variants: described,
        },
        uninhabited,
        padding: gaps(size, used),
    })
}
