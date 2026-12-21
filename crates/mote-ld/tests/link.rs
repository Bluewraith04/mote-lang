//! Links small objects written byte by byte and reads the images back.

use mote_base::Code;
use mote_ld::{Flavor, Input, LinkError, Plan, link};

// ---------------------------------------------------------------- builders

struct Section {
    name: &'static str,
    /// The section holds zeros and no bytes in the file.
    zero_filled: bool,
    writable: bool,
    code: bool,
    data: Vec<u8>,
    /// Where, which symbol (1 based, as `Symbol`s are listed), type, addend.
    relocs: Vec<(u64, u32, u32, i64)>,
}

fn code(name: &'static str, data: &[u8], relocs: &[(u64, u32, u32, i64)]) -> Section {
    Section {
        name,
        zero_filled: false,
        writable: false,
        code: true,
        data: data.to_vec(),
        relocs: relocs.to_vec(),
    }
}

fn data(name: &'static str, data: &[u8], relocs: &[(u64, u32, u32, i64)]) -> Section {
    Section {
        name,
        zero_filled: false,
        writable: true,
        code: false,
        data: data.to_vec(),
        relocs: relocs.to_vec(),
    }
}

fn zeros(name: &'static str, size: usize) -> Section {
    Section {
        name,
        zero_filled: true,
        writable: true,
        code: false,
        data: vec![0; size],
        relocs: Vec::new(),
    }
}

struct Symbol {
    name: &'static str,
    /// The section, 1 based, or 0 when another object defines the symbol.
    section: u16,
    value: u64,
}

fn symbol(name: &'static str, section: u16, value: u64) -> Symbol {
    Symbol {
        name,
        section,
        value,
    }
}

fn put16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}
fn put32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}
fn put64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// A section header: name, type, flags, offset, size, link, info, align and
/// entry size.
type Header = (u32, u32, u64, u64, u64, u32, u32, u64, u64);

/// An ELF relocatable object. Relocation types: 1 is 64 bit, 4 is a 32 bit
/// distance.
fn elf_object(sections: &[Section], symbols: &[Symbol]) -> Vec<u8> {
    let mut names = vec![0u8];
    let name_at = |text: &str, table: &mut Vec<u8>| {
        let at = table.len() as u32;
        table.extend_from_slice(text.as_bytes());
        table.push(0);
        at
    };
    let mut body = Vec::new();
    // Headers: (name, type, flags, offset, size, link, info, align, entsize).
    let mut headers: Vec<Header> = vec![(0, 0, 0, 0, 0, 0, 0, 0, 0)];
    let base = 64u64;
    for section in sections {
        let flags = 2 | if section.writable { 1 } else { 0 } | if section.code { 4 } else { 0 };
        let kind = if section.zero_filled { 8 } else { 1 };
        let offset = base + body.len() as u64;
        if !section.zero_filled {
            body.extend_from_slice(&section.data);
        }
        let name = name_at(section.name, &mut names);
        headers.push((
            name,
            kind,
            flags,
            offset,
            section.data.len() as u64,
            0,
            0,
            16,
            0,
        ));
    }
    // The symbol table: the null symbol, then each symbol as global.
    let mut strings = vec![0u8];
    let mut table = vec![0u8; 24];
    for symbol in symbols {
        let name = name_at(symbol.name, &mut strings);
        put32(&mut table, name);
        table.push(0x10); // global, no type
        table.push(0);
        put16(&mut table, symbol.section);
        put64(&mut table, symbol.value);
        put64(&mut table, 0);
    }
    let symtab_index = headers.len() as u32;
    let symtab_offset = base + body.len() as u64;
    body.extend_from_slice(&table);
    let name = name_at(".symtab", &mut names);
    headers.push((
        name,
        2,
        0,
        symtab_offset,
        table.len() as u64,
        symtab_index + 1,
        1,
        8,
        24,
    ));
    let strings_offset = base + body.len() as u64;
    body.extend_from_slice(&strings);
    let name = name_at(".strtab", &mut names);
    headers.push((name, 3, 0, strings_offset, strings.len() as u64, 0, 0, 1, 0));
    for (index, section) in sections.iter().enumerate() {
        if section.relocs.is_empty() {
            continue;
        }
        let mut table = Vec::new();
        for &(at, target, kind, addend) in &section.relocs {
            put64(&mut table, at);
            put64(&mut table, (u64::from(target) << 32) | u64::from(kind));
            put64(&mut table, addend as u64);
        }
        let offset = base + body.len() as u64;
        body.extend_from_slice(&table);
        let name = name_at(".rela.text", &mut names);
        headers.push((
            name,
            4,
            0x40,
            offset,
            table.len() as u64,
            symtab_index,
            index as u32 + 1,
            8,
            24,
        ));
    }
    let names_index = headers.len() as u16;
    let name = name_at(".shstrtab", &mut names);
    let names_offset = base + body.len() as u64;
    body.extend_from_slice(&names);
    headers.push((name, 3, 0, names_offset, names.len() as u64, 0, 0, 1, 0));
    let table_at = base + body.len() as u64;

    let mut out = Vec::new();
    out.extend_from_slice(b"\x7fELF\x02\x01\x01\0");
    out.extend_from_slice(&[0; 8]);
    put16(&mut out, 1);
    put16(&mut out, 62);
    put32(&mut out, 1);
    put64(&mut out, 0);
    put64(&mut out, 0);
    put64(&mut out, table_at);
    put32(&mut out, 0);
    put16(&mut out, 64);
    put16(&mut out, 0);
    put16(&mut out, 0);
    put16(&mut out, 64);
    put16(&mut out, headers.len() as u16);
    put16(&mut out, names_index);
    out.extend_from_slice(&body);
    for (name, kind, flags, offset, size, link, info, align, entry) in headers {
        put32(&mut out, name);
        put32(&mut out, kind);
        put64(&mut out, flags);
        put64(&mut out, 0);
        put64(&mut out, offset);
        put64(&mut out, size);
        put32(&mut out, link);
        put32(&mut out, info);
        put64(&mut out, align);
        put64(&mut out, entry);
    }
    out
}

/// A COFF object. Relocation types: 1 is 64 bit, 4 is a 32 bit distance.
fn coff_object(sections: &[Section], symbols: &[Symbol]) -> Vec<u8> {
    let mut strings = vec![0u8; 4];
    let mut body = Vec::new();
    let headers_size = 20 + 40 * sections.len();
    let mut headers = Vec::new();
    for section in sections {
        let mut flags: u32 = 0x4000_0000 | (5 << 20);
        flags |= if section.code {
            0x2000_0020
        } else if section.zero_filled {
            0x80
        } else {
            0x40
        };
        if section.writable {
            flags |= 0x8000_0000;
        }
        let data_at = if section.zero_filled {
            0
        } else {
            (headers_size + body.len()) as u32
        };
        if !section.zero_filled {
            body.extend_from_slice(&section.data);
        }
        let relocs_at = if section.relocs.is_empty() {
            0
        } else {
            (headers_size + body.len()) as u32
        };
        for &(at, target, kind, _) in &section.relocs {
            put32(&mut body, at as u32);
            // The table counts the null symbol of the other formats too.
            put32(&mut body, target - 1);
            put16(&mut body, kind as u16);
        }
        headers.push((section, data_at, relocs_at, flags));
    }
    let symbols_at = headers_size + body.len();
    let mut table = Vec::new();
    for symbol in symbols {
        let at = strings.len() as u32;
        strings.extend_from_slice(symbol.name.as_bytes());
        strings.push(0);
        put32(&mut table, 0);
        put32(&mut table, at);
        put32(&mut table, symbol.value as u32);
        put16(&mut table, symbol.section);
        put16(&mut table, 0x20);
        table.push(2);
        table.push(0);
    }
    let strings_length = strings.len() as u32;
    strings[..4].copy_from_slice(&strings_length.to_le_bytes());

    let mut out = Vec::new();
    put16(&mut out, 0x8664);
    put16(&mut out, sections.len() as u16);
    put32(&mut out, 0);
    put32(&mut out, symbols_at as u32);
    put32(&mut out, symbols.len() as u32);
    put16(&mut out, 0);
    put16(&mut out, 0);
    for (section, data_at, relocs_at, flags) in headers {
        let mut name = [0u8; 8];
        name[..section.name.len()].copy_from_slice(section.name.as_bytes());
        out.extend_from_slice(&name);
        put32(&mut out, 0);
        put32(&mut out, 0);
        put32(&mut out, section.data.len() as u32);
        put32(&mut out, data_at);
        put32(&mut out, relocs_at);
        put32(&mut out, 0);
        put16(&mut out, section.relocs.len() as u16);
        put16(&mut out, 0);
        put32(&mut out, flags);
    }
    out.extend_from_slice(&body);
    out.extend_from_slice(&table);
    out.extend_from_slice(&strings);
    out
}

fn plan(flavor: Flavor, entry: &str, inputs: Vec<Vec<u8>>) -> Plan {
    Plan {
        flavor,
        entry: entry.to_string(),
        inputs: inputs
            .into_iter()
            .enumerate()
            .map(|(i, bytes)| Input {
                name: format!("input{i}"),
                bytes,
            })
            .collect(),
    }
}

fn u16_at(image: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(image[at..at + 2].try_into().unwrap())
}
fn u32_at(image: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(image[at..at + 4].try_into().unwrap())
}
fn u64_at(image: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(image[at..at + 8].try_into().unwrap())
}

// -------------------------------------------------------------------- ELF

/// `_start` calls `f`; `f` is in another object.
fn elf_pair() -> Vec<Vec<u8>> {
    vec![
        elf_object(
            &[code(".text", &[0xE8, 0, 0, 0, 0, 0xC3], &[(1, 2, 4, -4)])],
            &[symbol("_start", 1, 0), symbol("f", 0, 0)],
        ),
        elf_object(&[code(".text", &[0xC3], &[])], &[symbol("f", 1, 0)]),
    ]
}

#[test]
fn an_elf_image_starts_at_its_entry_and_calls_across_objects() {
    let image = link(&plan(Flavor::Elf, "_start", elf_pair())).expect("the link works");
    assert_eq!(&image[..4], b"\x7fELF");
    assert_eq!(u16_at(&image, 16), 2, "an executable");
    assert_eq!(u16_at(&image, 18), 62, "of x86_64");
    let entry = u64_at(&image, 24);
    assert_eq!(entry, 0x40_1000);
    // The code is at its address in the file; `f` follows `_start`, 16 aligned.
    let at = 0x1000;
    assert_eq!(image[at], 0xE8);
    let displacement = i32::from_le_bytes(image[at + 1..at + 5].try_into().unwrap());
    assert_eq!(i64::from(displacement), 0x10 - 5);
    assert_eq!(image[at + 0x10], 0xC3);
}

#[test]
fn an_elf_image_has_the_segments_its_memory_needs() {
    let objects = vec![elf_object(
        &[
            code(".text", &[0xC3, 0, 0, 0, 0, 0, 0, 0], &[]),
            data(".data", &[0; 8], &[(0, 1, 1, 0)]),
            zeros(".bss", 100),
        ],
        &[symbol("_start", 1, 0)],
    )];
    // Nothing reaches the data, so it is left out and the image has one
    // segment of code.
    let image = link(&plan(Flavor::Elf, "_start", objects)).unwrap();
    let count = u16_at(&image, 56);
    let kinds: Vec<u32> = (0..count as usize)
        .map(|i| u32_at(&image, 64 + 56 * i))
        .collect();
    assert_eq!(kinds, [1, 1, 0x6474_e551], "headers, code, stack");
}

#[test]
fn a_section_that_is_reached_is_kept_and_one_that_is_not_is_dropped() {
    // `_start` stores nothing but names `table` in a relocation: the data
    // section of `table` is kept, with the address of `_start` written in it.
    let objects = vec![elf_object(
        &[
            code(
                ".text",
                &[0x48, 0x8D, 0x05, 0, 0, 0, 0, 0xC3],
                &[(3, 4, 4, -4)],
            ),
            data(".data", &[0; 8], &[(0, 1, 1, 0)]),
            data(".data", &[0xEE; 8], &[]),
            zeros(".bss", 100),
        ],
        &[
            symbol("_start", 1, 0),
            symbol("unused", 3, 0),
            symbol("scratch", 4, 0),
            symbol("table", 2, 0),
        ],
    )];
    let image = link(&plan(Flavor::Elf, "_start", objects)).unwrap();
    let count = u16_at(&image, 56) as usize;
    let headers: Vec<(u32, u32, u64, u64, u64, u64)> = (0..count)
        .map(|i| {
            let at = 64 + 56 * i;
            (
                u32_at(&image, at),
                u32_at(&image, at + 4),
                u64_at(&image, at + 8),
                u64_at(&image, at + 16),
                u64_at(&image, at + 32),
                u64_at(&image, at + 40),
            )
        })
        .collect();
    // headers, code, data, stack
    assert_eq!(headers.len(), 4, "{headers:?}");
    let (_, flags, offset, address, file_size, memory_size) = headers[2];
    assert_eq!(flags, 6, "read and write");
    assert_eq!((file_size, memory_size), (8, 8), "the unused data is gone");
    assert_eq!(
        u64_at(&image, offset as usize),
        0x40_1000,
        "the address of _start"
    );
    assert_eq!(address, 0x40_2000);
    // The code reaches the data 0x1000 above it.
    let displacement = i32::from_le_bytes(image[0x1003..0x1007].try_into().unwrap());
    assert_eq!(i64::from(displacement), 0x1000 - 7);
}

#[test]
fn equal_inputs_give_equal_images() {
    let first = link(&plan(Flavor::Elf, "_start", elf_pair())).unwrap();
    let second = link(&plan(Flavor::Elf, "_start", elf_pair())).unwrap();
    assert_eq!(first, second);
}

#[test]
fn an_undefined_symbol_is_an_internal_error_that_names_it() {
    let objects = vec![elf_object(
        &[code(".text", &[0xE8, 0, 0, 0, 0, 0xC3], &[(1, 2, 4, -4)])],
        &[symbol("_start", 1, 0), symbol("missing", 0, 0)],
    )];
    let error = link(&plan(Flavor::Elf, "_start", objects)).unwrap_err();
    assert_eq!(
        error,
        LinkError::Undefined {
            symbol: "missing".to_string(),
            object: "input0".to_string()
        }
    );
    assert_eq!(error.code(), Code::E9050);
    assert!(error.to_string().contains("`missing`"));
}

#[test]
fn a_symbol_defined_twice_is_an_internal_error() {
    let mut objects = elf_pair();
    objects.push(elf_object(
        &[code(".text", &[0xC3], &[])],
        &[symbol("f", 1, 0)],
    ));
    let error = link(&plan(Flavor::Elf, "_start", objects)).unwrap_err();
    assert_eq!(
        error,
        LinkError::Duplicate {
            symbol: "f".to_string()
        }
    );
    assert_eq!(error.code(), Code::E9050);
}

#[test]
fn a_missing_entry_is_an_internal_error() {
    let error = link(&plan(Flavor::Elf, "main_entry", elf_pair())).unwrap_err();
    assert_eq!(
        error,
        LinkError::NoEntry {
            symbol: "main_entry".to_string()
        }
    );
}

#[test]
fn a_file_that_is_not_an_object_of_the_flavor_is_an_input_error() {
    let coff = coff_object(&[code(".text", &[0xC3], &[])], &[symbol("_start", 1, 0)]);
    let elf = elf_pair().remove(1);
    let truncated = elf[..40].to_vec();
    let cases = [
        (Flavor::Elf, vec![0u8; 3]),
        (
            Flavor::Elf,
            b"not an object file at all, just text".to_vec(),
        ),
        (Flavor::Elf, coff),
        (Flavor::Elf, truncated),
        (Flavor::Pe, elf),
    ];
    for (flavor, bytes) in cases {
        let error = link(&plan(flavor, "_start", vec![bytes])).unwrap_err();
        assert!(matches!(error, LinkError::Input { .. }), "{error:?}");
        assert_eq!(error.code(), Code::E7350);
        assert!(error.to_string().contains("`input0`"), "{error}");
    }
}

// -------------------------------------------------------------------- PE

fn pe_sections(image: &[u8]) -> Vec<(String, u32, u32, u32, u32)> {
    let optional = 0x40 + 24;
    let count = u16_at(image, 0x40 + 6) as usize;
    let size = u16_at(image, 0x40 + 20) as usize;
    (0..count)
        .map(|i| {
            let at = optional + size + 40 * i;
            let name = String::from_utf8_lossy(&image[at..at + 8])
                .trim_end_matches('\0')
                .to_string();
            (
                name,
                u32_at(image, at + 8),
                u32_at(image, at + 12),
                u32_at(image, at + 16),
                u32_at(image, at + 20),
            )
        })
        .collect()
}

/// `mote_start` calls `GetStdHandle`, which the image imports, and loads the
/// address of itself with a 64 bit relocation.
fn pe_object() -> Vec<u8> {
    coff_object(
        &[code(
            ".text",
            &[0xE8, 0, 0, 0, 0, 0x48, 0xB8, 0, 0, 0, 0, 0, 0, 0, 0, 0xC3],
            &[(1, 2, 4, 0), (7, 1, 1, 0)],
        )],
        &[symbol("mote_start", 1, 0), symbol("GetStdHandle", 0, 0)],
    )
}

#[test]
fn a_pe_image_is_a_console_executable_with_its_imports() {
    let image = link(&plan(Flavor::Pe, "mote_start", vec![pe_object()])).expect("the link works");
    assert_eq!(&image[..2], b"MZ");
    assert_eq!(&image[0x40..0x44], b"PE\0\0");
    assert_eq!(u16_at(&image, 0x44), 0x8664);
    let optional = 0x40 + 24;
    assert_eq!(u16_at(&image, optional), 0x20B);
    assert_eq!(u16_at(&image, optional + 68), 3, "console");
    assert_eq!(
        u16_at(&image, optional + 70) & 0x0160,
        0x0160,
        "aslr and nx"
    );
    let sections = pe_sections(&image);
    let names: Vec<&str> = sections.iter().map(|s| s.0.as_str()).collect();
    assert_eq!(names, [".text", ".rdata", ".reloc"]);

    // The entry is the first byte of the code.
    let (_, _, text_rva, _, text_at) = sections[0].clone();
    assert_eq!(u32_at(&image, optional + 16), text_rva);
    assert_eq!(image[text_at as usize], 0xE8);

    // The call reaches a jump through the import address table, which the
    // loader fills: it holds the address of the name of the function.
    let call = i32::from_le_bytes(
        image[text_at as usize + 1..text_at as usize + 5]
            .try_into()
            .unwrap(),
    );
    let thunk_rva = text_rva as i64 + 5 + i64::from(call);
    let thunk = text_at as usize + (thunk_rva - i64::from(text_rva)) as usize;
    assert_eq!(&image[thunk..thunk + 2], [0xFF, 0x25]);
    let (_, _, rdata_rva, _, rdata_at) = sections[1].clone();
    let slot_rva = thunk_rva
        + 6
        + i64::from(i32::from_le_bytes(
            image[thunk + 2..thunk + 6].try_into().unwrap(),
        ));
    let slot = rdata_at as usize + (slot_rva - i64::from(rdata_rva)) as usize;
    let name_rva = u64_at(&image, slot) as usize;
    let name_at = rdata_at as usize + name_rva - rdata_rva as usize + 2;
    assert_eq!(&image[name_at..name_at + 13], b"GetStdHandle\0");

    // The import directory names the library.
    let directory = u32_at(&image, optional + 112 + 8) as usize;
    let library_rva = u32_at(
        &image,
        rdata_at as usize + directory - rdata_rva as usize + 12,
    ) as usize;
    let library_at = rdata_at as usize + library_rva - rdata_rva as usize;
    assert_eq!(&image[library_at..library_at + 13], b"KERNEL32.dll\0");
}

#[test]
fn a_pe_image_lists_the_places_a_move_fixes() {
    let image = link(&plan(Flavor::Pe, "mote_start", vec![pe_object()])).unwrap();
    let sections = pe_sections(&image);
    let (_, _, reloc_rva, _, reloc_at) = sections[2].clone();
    let (_, _, text_rva, _, text_at) = sections[0].clone();
    let reloc_at = reloc_at as usize;
    assert_eq!(u32_at(&image, reloc_at), text_rva, "the page of the code");
    // One 64 bit fix up at offset 7 of the code, of type 10.
    let entry = u16_at(&image, reloc_at + 8);
    assert_eq!(entry, 0xA000 | 7);
    // The place holds the address of the entry, at the image base.
    let place = text_at as usize + 7;
    assert_eq!(u64_at(&image, place), 0x1_4000_0000 + u64::from(text_rva));
    let directory = u32_at(&image, 0x40 + 24 + 112 + 40);
    assert_eq!(directory, reloc_rva);
}

#[test]
fn a_pe_symbol_that_is_neither_defined_nor_imported_is_an_error() {
    let objects = vec![coff_object(
        &[code(".text", &[0xE8, 0, 0, 0, 0, 0xC3], &[(1, 2, 4, 0)])],
        &[symbol("mote_start", 1, 0), symbol("CreateFileW", 0, 0)],
    )];
    let error = link(&plan(Flavor::Pe, "mote_start", objects)).unwrap_err();
    assert!(matches!(error, LinkError::Undefined { ref symbol, .. } if symbol == "CreateFileW"));
}

#[test]
fn a_pe_image_without_imports_has_no_import_directory() {
    let objects = vec![coff_object(
        &[code(".text", &[0xC3], &[])],
        &[symbol("mote_start", 1, 0)],
    )];
    let image = link(&plan(Flavor::Pe, "mote_start", objects)).unwrap();
    assert_eq!(u32_at(&image, 0x40 + 24 + 112 + 8), 0);
    assert_eq!(pe_sections(&image).len(), 3);
}

#[test]
fn pe_data_comes_before_the_zeros_that_follow_it() {
    let objects = vec![coff_object(
        &[
            code(
                ".text",
                &[0x48, 0x8D, 0x05, 0, 0, 0, 0, 0xC3],
                &[(3, 2, 4, 0)],
            ),
            data(".data", &[1, 2, 3, 4, 5, 6, 7, 8], &[]),
            zeros(".bss", 64),
        ],
        &[symbol("mote_start", 1, 0), symbol("table", 2, 0)],
    )];
    let image = link(&plan(Flavor::Pe, "mote_start", objects)).unwrap();
    let sections = pe_sections(&image);
    let data = sections
        .iter()
        .find(|s| s.0 == ".data")
        .expect("a data section");
    // The unreached zeros are dropped, so the section is the eight bytes.
    assert_eq!(data.1, 8);
    assert_eq!(
        &image[data.4 as usize..data.4 as usize + 8],
        [1, 2, 3, 4, 5, 6, 7, 8]
    );
}

#[test]
fn zeros_that_are_reached_add_to_the_memory_and_not_the_file() {
    let objects = vec![elf_object(
        &[
            code(
                ".text",
                &[0x48, 0x8D, 0x05, 0, 0, 0, 0, 0xC3],
                &[(3, 2, 4, -4)],
            ),
            zeros(".bss", 100),
        ],
        &[symbol("_start", 1, 0), symbol("scratch", 2, 0)],
    )];
    let image = link(&plan(Flavor::Elf, "_start", objects)).unwrap();
    let count = u16_at(&image, 56) as usize;
    let last_load = (0..count)
        .map(|i| 64 + 56 * i)
        .rfind(|&at| u32_at(&image, at) == 1)
        .unwrap();
    assert_eq!(u32_at(&image, last_load + 4), 6, "read and write");
    assert_eq!(u64_at(&image, last_load + 32), 0, "no bytes in the file");
    assert_eq!(u64_at(&image, last_load + 40), 100, "100 bytes in memory");
}
