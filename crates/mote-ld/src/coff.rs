//! Reads a COFF object of x86_64.

use crate::object::{Bytes, Kind, Object, Place, Reloc, RelocKind, Section, Symbol};

const MACHINE_X86_64: u16 = 0x8664;

const SCN_CNT_CODE: u32 = 0x20;
const SCN_CNT_UNINITIALIZED: u32 = 0x80;
const SCN_LNK_INFO: u32 = 0x200;
const SCN_LNK_REMOVE: u32 = 0x800;
const SCN_LNK_NRELOC_OVFL: u32 = 0x0100_0000;
const SCN_MEM_WRITE: u32 = 0x8000_0000;

const REL_AMD64_ADDR64: u16 = 1;
const REL_AMD64_REL32: u16 = 4;
const REL_AMD64_REL32_5: u16 = 9;

const SYM_CLASS_EXTERNAL: u8 = 2;

pub(crate) fn read(name: &str, data: &[u8]) -> Result<Object, String> {
    let file = Bytes { data };
    let machine = file.u16(0)?;
    if machine != MACHINE_X86_64 {
        return Err(format!(
            "the machine type {machine:#06x} is not x86_64 (0x8664)"
        ));
    }
    let section_count = u64::from(file.u16(2)?);
    let symbols_at = u64::from(file.u32(8)?);
    let symbol_count = u64::from(file.u32(12)?);
    let optional = u64::from(file.u16(16)?);
    let strings_at = symbols_at + symbol_count * 18;
    let string = |offset: u64| file.cstr(strings_at + offset);

    let mut sections: Vec<Section> = Vec::new();
    // For each section of the file, its index among the loaded sections.
    let mut loaded: Vec<Option<usize>> = Vec::new();
    let mut relocation_tables: Vec<(usize, u64, u64)> = Vec::new();
    for index in 0..section_count {
        let at = 20 + optional + index * 40;
        let raw_name = file.slice(at, 8)?;
        let section_name = if raw_name[0] == b'/' {
            let digits = String::from_utf8_lossy(&raw_name[1..])
                .trim_end_matches('\0')
                .to_string();
            let offset: u64 = digits
                .parse()
                .map_err(|_| format!("the section name `/{digits}` is not an offset"))?;
            string(offset)?
        } else {
            let end = raw_name.iter().position(|&b| b == 0).unwrap_or(8);
            String::from_utf8_lossy(&raw_name[..end]).into_owned()
        };
        let virtual_size = u64::from(file.u32(at + 8)?);
        let raw_size = u64::from(file.u32(at + 16)?);
        let raw_at = u64::from(file.u32(at + 20)?);
        let relocs_at = u64::from(file.u32(at + 24)?);
        let reloc_count = u64::from(file.u16(at + 32)?);
        let flags = file.u32(at + 36)?;
        if flags & SCN_LNK_NRELOC_OVFL != 0 {
            return Err(format!(
                "the section `{section_name}` has too many relocations"
            ));
        }
        if flags & (SCN_LNK_INFO | SCN_LNK_REMOVE) != 0 || section_name.starts_with(".debug") {
            loaded.push(None);
            continue;
        }
        let kind = if flags & SCN_CNT_CODE != 0 {
            Kind::Text
        } else if flags & SCN_CNT_UNINITIALIZED != 0 {
            Kind::Bss
        } else if flags & SCN_MEM_WRITE != 0 {
            Kind::Data
        } else {
            Kind::ReadOnly
        };
        let align_bits = (flags >> 20) & 0xF;
        let align = if align_bits == 0 {
            1
        } else {
            1u64 << (align_bits - 1)
        };
        let (data, size) = if kind == Kind::Bss {
            (Vec::new(), raw_size.max(virtual_size))
        } else {
            (file.slice(raw_at, raw_size)?.to_vec(), raw_size)
        };
        loaded.push(Some(sections.len()));
        relocation_tables.push((sections.len(), relocs_at, reloc_count));
        sections.push(Section {
            name: section_name,
            kind,
            align,
            data,
            size,
            relocs: Vec::new(),
        });
    }

    // Some symbols are followed by auxiliary records. A relocation counts
    // them in its symbol index, so each record maps to the symbol before it.
    let mut symbols: Vec<Symbol> = Vec::new();
    let mut table_index: Vec<usize> = Vec::new();
    let mut at = 0;
    while at < symbol_count {
        let entry = symbols_at + at * 18;
        let raw_name = file.slice(entry, 8)?;
        let symbol_name = if raw_name[..4] == [0, 0, 0, 0] {
            string(u64::from(file.u32(entry + 4)?))?
        } else {
            let end = raw_name.iter().position(|&b| b == 0).unwrap_or(8);
            String::from_utf8_lossy(&raw_name[..end]).into_owned()
        };
        let value = u64::from(file.u32(entry + 8)?);
        let section = file.u16(entry + 12)? as i16;
        let class = file.u8(entry + 16)?;
        let aux = u64::from(file.u8(entry + 17)?);
        let place = match section {
            0 if value == 0 => Place::Undefined,
            0 => {
                return Err(format!(
                    "`{symbol_name}` is a common symbol, which is not taken"
                ));
            }
            -1 => Place::Absolute(value),
            -2 => Place::Absolute(0),
            n => match loaded.get(n as usize - 1) {
                Some(Some(index)) => Place::Section(*index, value),
                // A symbol of a section that is left out is not the target of
                // a relocation of a section that is kept.
                _ => Place::Absolute(0),
            },
        };
        for _ in 0..=aux {
            table_index.push(symbols.len());
        }
        symbols.push(Symbol {
            name: symbol_name,
            place,
            global: class == SYM_CLASS_EXTERNAL,
        });
        at += 1 + aux;
    }

    for (section, relocs_at, count) in relocation_tables {
        for r in 0..count {
            let at = relocs_at + r * 10;
            let offset = u64::from(file.u32(at)?);
            let symbol = file.u32(at + 4)? as usize;
            let kind = file.u16(at + 8)?;
            let symbol = *table_index.get(symbol).ok_or_else(|| {
                format!(
                    "a relocation of `{}` names symbol {symbol}, which does not exist",
                    sections[section].name
                )
            })?;
            let place = &sections[section];
            let (kind, addend) = match kind {
                REL_AMD64_ADDR64 => {
                    let word = read_at(place, offset, 8)?;
                    (RelocKind::Abs64, word as i64)
                }
                REL_AMD64_REL32..=REL_AMD64_REL32_5 => {
                    let word = read_at(place, offset, 4)? as u32 as i32;
                    let extra = i64::from(kind - REL_AMD64_REL32);
                    (RelocKind::Rel32, i64::from(word) - 4 - extra)
                }
                other => {
                    return Err(format!(
                        "the relocation type {other} in `{}` is not taken",
                        place.name
                    ));
                }
            };
            sections[section].relocs.push(Reloc {
                offset,
                symbol,
                kind,
                addend,
            });
        }
    }
    Ok(Object {
        name: name.to_string(),
        sections,
        symbols,
    })
}

/// The little endian number of `width` bytes at `offset` of a section.
fn read_at(section: &Section, offset: u64, width: u64) -> Result<u64, String> {
    let bytes = Bytes {
        data: &section.data,
    };
    match width {
        4 => bytes.u32(offset).map(u64::from),
        _ => bytes.u64(offset),
    }
    .map_err(|_| {
        format!(
            "a relocation at byte {offset} is outside the section `{}`",
            section.name
        )
    })
}
