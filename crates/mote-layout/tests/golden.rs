//! Layouts worked out by hand.

mod support;

use mote_base::Target;
use mote_layout::{Abi, Layout, ScalarKind, Variants};
use support::Package;

const WIDE: Target = Target::X86_64LinuxGnu;
const NARROW: Target = Target::Wasm32Freestanding;

const SOURCE: &str = "
struct A { a: UInt8, b: Int64, c: UInt8 }
struct Empty {}
struct Zeros { a: Null, b: Empty }
struct Never2 { a: Int, b: Never }
struct Pair { a: Int, b: Float }
struct Wrap { a: String }
struct Views { a: Int32, b: Bool, c: Char }
struct Zst { a: Int, b: Null }

enum Void {}
enum One { Only }
enum Ordering { Less, Equal, Greater }
enum Signed { Low = -1, High = 1 }

enum Shape { Circle(Float), Rect(Float, Float), Point }
enum OptionShape { Some(Shape), None }
enum OptionBool { Some(Bool), None }
enum OptionOptionBool { Some(OptionBool), None }
enum OptionChar { Some(Char), None }
enum OptionOrdering { Some(Ordering), None }
enum OptionInt { Some(Int), None }
enum OptionByte { Some(UInt8), None }
enum OptionInt32 { Some(Int32), None }
enum OptionString { Some(String), None }
enum OptionOptionString { Some(OptionString), None }
enum ResultIntString { Ok(Int), Err(String) }
enum ResultNullString { Ok(Null), Err(String) }
enum Packed { Big(Int32, Bool), Small(UInt8), Other }
enum Behind { Big(Bool, UInt8, UInt16), Small(UInt16) }
enum Newtype { Only(Int) }
enum Nothing { Only(Null) }
";

fn shape(layout: &Layout) -> (u64, u64) {
    (layout.size, layout.align)
}

#[test]
fn the_sources_check() {
    assert_eq!(Package::new(SOURCE).errors(), Vec::<String>::new());
}

#[test]
fn primitives() {
    let package = Package::new(SOURCE);
    let sizes = [
        ("Null", 0, 1),
        ("Never", 0, 1),
        ("Bool", 1, 1),
        ("Char", 4, 4),
        ("Int8", 1, 1),
        ("UInt16", 2, 2),
        ("Int32", 4, 4),
        ("Int", 8, 8),
        ("Int128", 16, 16),
        ("UInt128", 16, 16),
        ("Float32", 4, 4),
        ("Float", 8, 8),
    ];
    for target in Target::ALL {
        let pointer = target.spec().pointer_bytes();
        for (name, size, align) in sizes {
            assert_eq!(
                shape(&package.layout(name, target)),
                (size, align),
                "{name}"
            );
        }
        for name in ["ISize", "USize", "String"] {
            assert_eq!(shape(&package.layout(name, target)), (pointer, pointer));
        }
        let available = |name| package.layout(name, target).niche.map(|n| n.available());
        assert_eq!(available("Bool"), Some(254));
        assert_eq!(available("Char"), Some(0xFFEF_0000));
        assert_eq!(available("String"), Some(1));
        assert_eq!(available("USize"), None);
        assert!(package.layout("Never", target).uninhabited);
        assert_eq!(shape(&package.layout("StrSlice", target)), (16, 8));
    }
}

#[test]
fn a_string_view_is_a_length_and_a_pointer() {
    let package = Package::new(SOURCE);
    for target in [WIDE, NARROW] {
        let view = package.layout("StrSlice", target);
        assert!(matches!(view.abi, Abi::ScalarPair(length, data)
            if length.bits == 64 && data.kind == ScalarKind::Pointer));
        let niche = view.niche.expect("the pointer");
        assert_eq!((niche.offset, niche.available()), (8, 1));
    }
}

#[test]
fn structs_reorder_their_fields() {
    let package = Package::new(SOURCE);
    let a = package.layout("A", WIDE);
    assert_eq!(shape(&a), (16, 8));
    assert_eq!(a.fields.offsets, [8, 0, 9]);
    assert_eq!(a.fields.memory_index, [1, 0, 2]);
    assert_eq!(a.padding, std::slice::from_ref(&(10..16)));
    assert_eq!(a.abi, Abi::Aggregate);

    assert_eq!(shape(&package.layout("Empty", WIDE)), (0, 1));
    assert!(package.layout("Zeros", WIDE).is_zero_sized());
    let never = package.layout("Never2", WIDE);
    assert!(never.uninhabited);
    assert_eq!(never.abi, Abi::Uninhabited);
}

#[test]
fn one_or_two_scalars_stay_scalars() {
    let package = Package::new(SOURCE);
    assert!(matches!(
        package.layout("Pair", WIDE).abi,
        Abi::ScalarPair(..)
    ));
    assert!(matches!(package.layout("Wrap", WIDE).abi, Abi::Scalar(_)));
    assert!(matches!(package.layout("Zst", WIDE).abi, Abi::Scalar(_)));
    assert_eq!(package.layout("Views", WIDE).abi, Abi::Aggregate);
}

#[test]
fn unit_enums() {
    let package = Package::new(SOURCE);
    let void = package.layout("Void", WIDE);
    assert_eq!((shape(&void), void.uninhabited), ((0, 1), true));
    assert_eq!(shape(&package.layout("One", WIDE)), (0, 1));
    let ordering = package.layout("Ordering", WIDE);
    assert_eq!(shape(&ordering), (4, 4));
    let niche = ordering.niche.expect("unused discriminants");
    assert_eq!(niche.available(), (1 << 32) - 3);
    // The legal patterns wrap around zero.
    let signed = package.layout("Signed", WIDE).niche.expect("a niche");
    assert_eq!(signed.scalar.valid, (0xFFFF_FFFF, 1));
    assert_eq!(signed.scalar.spare_value(0), 2);
}

#[test]
fn tagged_enums() {
    let package = Package::new(SOURCE);
    let shape_layout = package.layout("Shape", WIDE);
    assert_eq!(shape(&shape_layout), (24, 8));
    let Variants::Tagged { tag, variants } = &shape_layout.variants else {
        panic!("{:?}", shape_layout.variants);
    };
    assert_eq!((tag.bits, tag.valid), (8, (0, 2)));
    assert_eq!(variants[1].fields.offsets, [8, 16]);
    assert_eq!(variants[2].tag, Some(2));
    // The tag of the inner enum marks the outer one.
    assert_eq!(shape(&package.layout("OptionShape", WIDE)), (24, 8));

    for target in [WIDE, NARROW] {
        assert_eq!(shape(&package.layout("OptionInt", target)), (16, 8));
        assert_eq!(shape(&package.layout("OptionByte", target)), (2, 1));
        assert_eq!(shape(&package.layout("OptionInt32", target)), (8, 4));
        assert_eq!(shape(&package.layout("ResultIntString", target)), (16, 8));
        // One variant needs no tag, whatever it holds.
        assert_eq!(shape(&package.layout("Newtype", target)), (8, 8));
        assert_eq!(shape(&package.layout("Nothing", target)), (0, 1));
        assert!(matches!(
            package.layout("Newtype", target).abi,
            Abi::Scalar(_)
        ));
    }
}

#[test]
fn niches_replace_tags() {
    let package = Package::new(SOURCE);
    for target in Target::ALL {
        let pointer = target.spec().pointer_bytes();
        for (name, size) in [
            ("OptionBool", 1),
            ("OptionOptionBool", 1),
            ("OptionChar", 4),
            ("OptionOrdering", 4),
            ("OptionString", pointer),
            ("ResultNullString", pointer),
            // A pointer has one spare pattern, used by the inner enum.
            ("OptionOptionString", 2 * pointer),
        ] {
            assert_eq!(package.layout(name, target).size, size, "{name}");
        }
    }
    let inner = package.layout("OptionBool", WIDE);
    assert_eq!(inner.niche.expect("patterns remain").available(), 253);
    let outer = package.layout("OptionOptionBool", WIDE);
    let Variants::Niche {
        untagged, variants, ..
    } = &outer.variants
    else {
        panic!("{:?}", outer.variants);
    };
    assert_eq!((*untagged, variants[1].tag), (0, Some(3)));
    let null = package.layout("OptionString", WIDE);
    assert!(matches!(null.abi, Abi::Scalar(s) if s.holds(0)));
}

#[test]
fn smaller_variants_fit_beside_a_niche() {
    let package = Package::new(SOURCE);
    // Int32 is placed after Bool: the niche is at 0 and the others follow it.
    let packed = package.layout("Packed", WIDE);
    let Variants::Niche {
        niche, variants, ..
    } = &packed.variants
    else {
        panic!("{:?}", packed.variants);
    };
    assert_eq!(shape(&packed), (8, 4));
    assert_eq!(niche.offset, 0);
    assert_eq!(variants[0].fields.offsets, [4, 0]);
    assert_eq!(variants[1].fields.offsets, [1]);
    assert_eq!((variants[1].tag, variants[2].tag), (Some(2), Some(3)));
    assert_eq!(packed.abi, Abi::Aggregate);

    let behind = package.layout("Behind", WIDE);
    let Variants::Niche { variants, .. } = &behind.variants else {
        panic!("{:?}", behind.variants);
    };
    assert_eq!(shape(&behind), (4, 2));
    assert_eq!(variants[1].fields.offsets, [2]);
}
