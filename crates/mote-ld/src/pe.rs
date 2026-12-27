//! Writes a PE executable of x86_64 that runs in the console.
//!
//! The image has the sections `.text`, `.rdata`, `.data` and `.reloc`. Calls
//! to the system library go through the import address table: each imported
//! function gets a small jump in `.text` that the objects call.

use std::collections::BTreeMap;

use crate::LinkError;
use crate::layout::{Layout, align_up};
use crate::object::{Kind, Object};

const IMAGE_BASE: u64 = 0x1_4000_0000;
const SECTION_ALIGN: u64 = 0x1000;
const FILE_ALIGN: u64 = 0x200;

const DOS_HEADER: u64 = 0x40;
const OPTIONAL_HEADER: u64 = 240;
const SECTION_HEADER: u64 = 40;

/// The one system library the images import from.
const SYSTEM_LIBRARY: &str = "KERNEL32.dll";

/// The functions of the system library an image may import.
const SYSTEM_FUNCTIONS: [&str; 6] = [
    "ExitProcess",
    "GetStdHandle",
    "GetTickCount64",
    "VirtualAlloc",
    "VirtualFree",
    "WriteFile",
];

/// The bytes of one jump through the import address table: `jmp [rip+disp]`
/// padded to eight bytes.
const THUNK: u64 = 8;

struct Section {
    name: &'static str,
    rva: u64,
    virtual_size: u64,
    contents: Vec<u8>,
    flags: u32,
}

pub(crate) fn write(objects: Vec<Object>, entry: &str) -> Result<Vec<u8>, LinkError> {
    let layout = Layout::new(objects, entry, &|name| SYSTEM_FUNCTIONS.contains(&name))?;
    let imports = layout.imports.clone();
    let has_data = layout.size(Kind::Data) + layout.size(Kind::Bss) > 0;
    let section_count = 3 + u64::from(has_data);
    let headers_size = align_up(
        DOS_HEADER + 4 + 20 + OPTIONAL_HEADER + SECTION_HEADER * section_count,
        FILE_ALIGN,
    );

    // .text: the code, then one jump for each import.
    let text_rva = align_up(headers_size, SECTION_ALIGN);
    let thunks_at = align_up(layout.size(Kind::Text), 16);
    let text_size = if imports.is_empty() {
        layout.size(Kind::Text)
    } else {
        thunks_at + THUNK * imports.len() as u64
    };

    // .rdata: the read only data, then the import tables.
    let rdata_rva = text_rva + align_up(text_size, SECTION_ALIGN);
    let tables_at = align_up(layout.size(Kind::ReadOnly), 8);
    let entries = imports.len() as u64 + 1;
    let descriptors = if imports.is_empty() { 0 } else { 40 };
    let lookup_at = tables_at + descriptors;
    let address_table_at = lookup_at + if imports.is_empty() { 0 } else { entries * 8 };
    let names_at = address_table_at + if imports.is_empty() { 0 } else { entries * 8 };
    let mut hint_names = Vec::new();
    let mut name_offsets = Vec::new();
    for name in &imports {
        name_offsets.push(names_at + hint_names.len() as u64);
        hint_names.extend_from_slice(&0u16.to_le_bytes());
        hint_names.extend_from_slice(name.as_bytes());
        hint_names.push(0);
        if hint_names.len() % 2 == 1 {
            hint_names.push(0);
        }
    }
    let library_name_at = names_at + hint_names.len() as u64;
    let library_name_size = (SYSTEM_LIBRARY.len() as u64 + 1).next_multiple_of(2);
    // A section is never empty.
    let rdata_size = if imports.is_empty() {
        layout.size(Kind::ReadOnly).max(8)
    } else {
        library_name_at + library_name_size
    };

    // .data: the data, then the zero filled data after it, which has no bytes
    // in the file.
    let data_rva = rdata_rva + align_up(rdata_size, SECTION_ALIGN);
    let bss_at = align_up(layout.size(Kind::Data), layout.align(Kind::Bss));
    let data_virtual = bss_at + layout.size(Kind::Bss);
    let after_data = if has_data {
        data_rva + align_up(data_virtual, SECTION_ALIGN)
    } else {
        data_rva
    };
    let reloc_rva = after_data;

    let bases = [
        IMAGE_BASE + text_rva,
        IMAGE_BASE + rdata_rva,
        IMAGE_BASE + data_rva,
        IMAGE_BASE + data_rva + bss_at,
    ];
    let thunk_rva = |name: &str| {
        imports
            .iter()
            .position(|n| n == name)
            .map(|i| text_rva + thunks_at + THUNK * i as u64)
    };
    let patched = layout.patch(
        bases,
        &|name| thunk_rva(name).map(|rva| IMAGE_BASE + rva),
        &|name| SYSTEM_FUNCTIONS.contains(&name),
    )?;
    let [mut text, mut rdata, data, _] = patched.contents;

    rdata.resize(rdata_size as usize, 0);
    // The jumps of the imports.
    let address_table_rva = rdata_rva + address_table_at;
    if !imports.is_empty() {
        text.resize(text_size as usize, 0xCC);
        for i in 0..imports.len() as u64 {
            let at = (thunks_at + THUNK * i) as usize;
            let here = text_rva + thunks_at + THUNK * i;
            let slot = address_table_rva + 8 * i;
            let displacement = (slot as i64 - (here as i64 + 6)) as i32;
            text[at] = 0xFF;
            text[at + 1] = 0x25;
            text[at + 2..at + 6].copy_from_slice(&displacement.to_le_bytes());
        }
        let mut put = |at: u64, bytes: &[u8]| {
            rdata[at as usize..at as usize + bytes.len()].copy_from_slice(bytes);
        };
        // The import descriptor, then the one that ends the list.
        put(tables_at, &((rdata_rva + lookup_at) as u32).to_le_bytes());
        put(
            tables_at + 12,
            &((rdata_rva + library_name_at) as u32).to_le_bytes(),
        );
        put(tables_at + 16, &(address_table_rva as u32).to_le_bytes());
        for (i, offset) in name_offsets.iter().enumerate() {
            let entry = u64::from((rdata_rva + offset) as u32).to_le_bytes();
            put(lookup_at + 8 * i as u64, &entry);
            put(address_table_at + 8 * i as u64, &entry);
        }
        put(names_at, &hint_names);
        put(library_name_at, SYSTEM_LIBRARY.as_bytes());
    }

    // The addresses the loader fixes up when it moves the image.
    let mut pages: BTreeMap<u64, Vec<u16>> = BTreeMap::new();
    for address in &patched.fixups {
        let rva = address - IMAGE_BASE;
        pages
            .entry(rva & !0xFFF)
            .or_default()
            .push(0xA000 | (rva & 0xFFF) as u16);
    }
    if pages.is_empty() {
        pages.insert(text_rva, Vec::new());
    }
    let mut relocations = Vec::new();
    for (page, mut entries) in pages {
        if entries.len() % 2 == 1 || entries.is_empty() {
            entries.push(0);
        }
        relocations.extend_from_slice(&(page as u32).to_le_bytes());
        relocations.extend_from_slice(&(8 + 2 * entries.len() as u32).to_le_bytes());
        for entry in entries {
            relocations.extend_from_slice(&entry.to_le_bytes());
        }
    }

    let mut sections = vec![
        Section {
            name: ".text",
            rva: text_rva,
            virtual_size: text_size,
            contents: text,
            flags: 0x6000_0020,
        },
        Section {
            name: ".rdata",
            rva: rdata_rva,
            virtual_size: rdata_size,
            contents: rdata,
            flags: 0x4000_0040,
        },
    ];
    if has_data {
        sections.push(Section {
            name: ".data",
            rva: data_rva,
            virtual_size: data_virtual,
            contents: data,
            flags: 0xC000_0040,
        });
    }
    let reloc_size = relocations.len() as u64;
    sections.push(Section {
        name: ".reloc",
        rva: reloc_rva,
        virtual_size: reloc_size,
        contents: relocations,
        flags: 0x4200_0040,
    });

    // File offsets of the section contents.
    let mut offsets = Vec::new();
    let mut at = headers_size;
    for section in &sections {
        offsets.push(at);
        at += align_up(section.contents.len() as u64, FILE_ALIGN);
    }
    let image_size = align_up(reloc_rva + reloc_size, SECTION_ALIGN);

    let mut image = Vec::new();
    // The DOS header: the signature and the offset of the PE header.
    image.extend_from_slice(b"MZ");
    image.resize(0x3C, 0);
    image.extend_from_slice(&(DOS_HEADER as u32).to_le_bytes());
    // The PE signature and the COFF header.
    image.extend_from_slice(b"PE\0\0");
    image.extend_from_slice(&0x8664u16.to_le_bytes());
    image.extend_from_slice(&(sections.len() as u16).to_le_bytes());
    image.extend_from_slice(&0u32.to_le_bytes()); // no timestamp
    image.extend_from_slice(&0u32.to_le_bytes());
    image.extend_from_slice(&0u32.to_le_bytes());
    image.extend_from_slice(&(OPTIONAL_HEADER as u16).to_le_bytes());
    image.extend_from_slice(&0x0022u16.to_le_bytes()); // executable, large address aware
    // The optional header.
    image.extend_from_slice(&0x20Bu16.to_le_bytes());
    image.extend_from_slice(&[14, 0]);
    let initialized =
        align_up(rdata_size, FILE_ALIGN) + align_up(layout.size(Kind::Data), FILE_ALIGN);
    image.extend_from_slice(&(align_up(text_size, FILE_ALIGN) as u32).to_le_bytes());
    image.extend_from_slice(&(initialized as u32).to_le_bytes());
    image.extend_from_slice(&(layout.size(Kind::Bss) as u32).to_le_bytes());
    image.extend_from_slice(&((patched.entry - IMAGE_BASE) as u32).to_le_bytes());
    image.extend_from_slice(&(text_rva as u32).to_le_bytes());
    image.extend_from_slice(&IMAGE_BASE.to_le_bytes());
    image.extend_from_slice(&(SECTION_ALIGN as u32).to_le_bytes());
    image.extend_from_slice(&(FILE_ALIGN as u32).to_le_bytes());
    for version in [6u16, 0, 0, 0, 6, 0] {
        image.extend_from_slice(&version.to_le_bytes());
    }
    image.extend_from_slice(&0u32.to_le_bytes());
    image.extend_from_slice(&(image_size as u32).to_le_bytes());
    image.extend_from_slice(&(headers_size as u32).to_le_bytes());
    image.extend_from_slice(&0u32.to_le_bytes()); // checksum
    image.extend_from_slice(&3u16.to_le_bytes()); // console
    // High entropy address space, dynamic base, no execute, terminal server aware.
    image.extend_from_slice(&0x8160u16.to_le_bytes());
    for size in [0x10_0000u64, 0x1_0000, 0x10_0000, 0x1000] {
        image.extend_from_slice(&size.to_le_bytes());
    }
    image.extend_from_slice(&0u32.to_le_bytes());
    image.extend_from_slice(&16u32.to_le_bytes());
    let mut directories = [(0u32, 0u32); 16];
    if !imports.is_empty() {
        directories[1] = ((rdata_rva + tables_at) as u32, descriptors as u32);
        directories[12] = (address_table_rva as u32, (entries * 8) as u32);
    }
    directories[5] = (reloc_rva as u32, reloc_size as u32);
    for (rva, size) in directories {
        image.extend_from_slice(&rva.to_le_bytes());
        image.extend_from_slice(&size.to_le_bytes());
    }
    // The section headers.
    for (section, offset) in sections.iter().zip(&offsets) {
        let mut name = [0u8; 8];
        name[..section.name.len()].copy_from_slice(section.name.as_bytes());
        image.extend_from_slice(&name);
        image.extend_from_slice(&(section.virtual_size as u32).to_le_bytes());
        image.extend_from_slice(&(section.rva as u32).to_le_bytes());
        let raw = align_up(section.contents.len() as u64, FILE_ALIGN);
        image.extend_from_slice(&(raw as u32).to_le_bytes());
        image.extend_from_slice(&(*offset as u32).to_le_bytes());
        image.extend_from_slice(&[0; 12]);
        image.extend_from_slice(&section.flags.to_le_bytes());
    }
    // The contents.
    for (section, offset) in sections.iter().zip(&offsets) {
        image.resize(*offset as usize, 0);
        image.extend_from_slice(&section.contents);
        image.resize(
            (*offset + align_up(section.contents.len() as u64, FILE_ALIGN)) as usize,
            0,
        );
    }
    Ok(image)
}
