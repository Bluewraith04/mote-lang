//! What holds for the layout of every type.

mod support;

#[path = "support/generate.rs"]
mod generate;

use mote_base::Target;
use mote_layout::{Abi, Fields, Layout, Variants, max_size};
use mote_types::Ty;
use support::Package;

fn check_fields(
    package: &Package,
    target: Target,
    layout: &Layout,
    fields: &Fields,
    of: &[String],
) {
    assert_eq!(fields.offsets.len(), of.len());
    let mut ranges = Vec::new();
    for (at, ty) in of.iter().enumerate() {
        let field = package.layout(ty, target);
        let offset = fields.offsets[at];
        assert_eq!(offset % field.align, 0, "aligned");
        assert!(offset + field.size <= layout.size, "inside");
        assert!(layout.align >= field.align);
        if field.size > 0 {
            ranges.push(offset..offset + field.size);
        }
    }
    ranges.sort_by_key(|r| r.start);
    assert!(
        ranges.windows(2).all(|w| w[0].end <= w[1].start),
        "no overlap"
    );
    let mut order = fields.memory_index.clone();
    order.sort_unstable();
    assert!(order.iter().copied().eq(0..of.len() as u32));
}

fn check(package: &Package, target: Target, case: &generate::Case) {
    let layout = package.layout(&case.name, target);
    assert!(layout.align.is_power_of_two());
    assert_eq!(layout.size % layout.align, 0);
    assert!(layout.size <= max_size(target.spec()));
    for range in &layout.padding {
        assert!(range.start < range.end && range.end <= layout.size);
    }
    if let Some(niche) = layout.niche {
        assert!(niche.available() > 0);
        assert!(niche.offset + niche.scalar.size() <= layout.size);
    }
    if let Abi::Scalar(scalar) = layout.abi {
        assert_eq!(scalar.size(), layout.size);
    }
    match &layout.variants {
        Variants::Single if !case.is_enum => {
            check_fields(package, target, &layout, &layout.fields, &case.variants[0]);
        }
        Variants::Single if case.variants.len() == 1 => {
            check_fields(package, target, &layout, &layout.fields, &case.variants[0]);
        }
        Variants::Single => assert!(layout.is_zero_sized()),
        Variants::Tagged { tag, variants } => {
            assert_eq!(variants.len(), case.variants.len());
            let mut seen = Vec::new();
            for (variant, fields) in variants.iter().zip(&case.variants) {
                let value = variant.tag.expect("every variant is marked");
                assert!(tag.holds(value) && !seen.contains(&value));
                seen.push(value);
                check_fields(package, target, &layout, &variant.fields, fields);
                for &offset in &variant.fields.offsets {
                    assert!(offset >= tag.size(), "after the tag");
                }
            }
        }
        Variants::Niche {
            untagged,
            niche,
            variants,
        } => {
            let mut seen = Vec::new();
            for (at, (variant, fields)) in variants.iter().zip(&case.variants).enumerate() {
                check_fields(package, target, &layout, &variant.fields, fields);
                let Some(value) = variant.tag else {
                    assert_eq!(at as u32, *untagged);
                    continue;
                };
                assert!(!niche.scalar.holds(value) && !seen.contains(&value));
                seen.push(value);
                let mark = niche.offset..niche.offset + niche.scalar.size();
                for (field, &offset) in fields.iter().zip(&variant.fields.offsets) {
                    let end = offset + package.layout(field, target).size;
                    assert!(end <= mark.start || offset >= mark.end || end == offset);
                }
            }
            assert_eq!(seen.len() + 1, case.variants.len());
        }
    }
}

#[test]
fn generated_types_have_sound_layouts() {
    let cases = generate::cases(1, 600, true);
    let package = Package::new(&generate::source(&cases));
    assert_eq!(package.errors(), Vec::<String>::new());
    let mut with_niche = 0;
    for target in Target::ALL {
        for case in &cases {
            check(&package, target, case);
            let layout = package.layout(&case.name, target);
            with_niche += usize::from(matches!(layout.variants, Variants::Niche { .. }));
        }
    }
    assert!(with_niche > 100, "only {with_niche} without a tag");
}

#[test]
fn every_run_gives_the_same_layouts() {
    let cases = generate::cases(2, 200, true);
    let source = generate::source(&cases);
    let (first, second) = (Package::new(&source), Package::new(&source));
    for target in Target::ALL {
        // Asked in the opposite order.
        for case in &cases {
            first.layout(&case.name, target);
        }
        for case in cases.iter().rev() {
            assert_eq!(
                second.layout(&case.name, target),
                first.layout(&case.name, target)
            );
        }
    }
}

#[test]
fn every_integer_type_is_as_large_as_it_is_aligned() {
    let package = Package::new("");
    for target in Target::ALL {
        for int in mote_types::ty::IntTy::ALL {
            let layout = package.of(Ty::Int(int), target);
            assert_eq!(layout.size, layout.align);
        }
    }
}
