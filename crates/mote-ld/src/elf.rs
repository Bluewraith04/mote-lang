//! Reads an ELF relocatable object of x86_64.

use crate::object::{Bytes, Kind, Object, Place, Reloc, RelocKind, Section, Symbol};

const EM_X86_64: u16 = 62;
const ET_REL: u16 = 1;

const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHT_REL: u32 = 9;

const SHF_WRITE: u64 = 1;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;

const SHN_UNDEF: u16 = 0;
const SHN_ABS: u16 = 0xfff1;
const SHN_COMMON: u16 = 0xfff2;
const SHN_LORESERVE: u16 = 0xff00;

const STT_SECTION: u8 = 3;
const STB_LOCAL: u8 = 0;

const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;

struct Header {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
}

pub(crate) fn read(name: &str, data: &[u8]) -> Result<Object, String> {
    let file = Bytes { data };
    if file.slice(0, 4)? != b"\x7fELF" {
        return Err("the file does not start with the ELF signature".to_string());
    }
    if file.u8(4)? != 2 || file.u8(5)? != 1 {
        return Err("the file is not a 64 bit little endian ELF file".to_string());
    }
    if file.u16(16)? != ET_REL {
        return Err("the file is not a relocatable object".to_string());
    }
    let machine = file.u16(18)?;
    if machine != EM_X86_64 {
        return Err(format!("the machine type {machine} is not x86_64 (62)"));
    }
    let table = file.u64(40)?;
    let entry_size = u64::from(file.u16(58)?);
    let count = u64::from(file.u16(60)?);
    let names_index = u64::from(file.u16(62)?);

    let mut headers = Vec::new();
    for index in 0..count {
        let at = table + index * entry_size;
        headers.push(Header {
            name: file.u32(at)?,
            kind: file.u32(at + 4)?,
            flags: file.u64(at + 8)?,
            offset: file.u64(at + 24)?,
            size: file.u64(at + 32)?,
            link: file.u32(at + 40)?,
            info: file.u32(at + 44)?,
            align: file.u64(at + 48)?,
        });
    }
    let names = headers
        .get(names_index as usize)
        .ok_or("the file has no table of section names")?
        .offset;

    let mut sections: Vec<Section> = Vec::new();
    let mut loaded: Vec<Option<usize>> = Vec::new();
    for header in &headers {
        let alloc = header.flags & SHF_ALLOC != 0 && header.kind != SHT_SYMTAB;
        if !alloc || matches!(header.kind, SHT_RELA | SHT_REL) {
            loaded.push(None);
            continue;
        }
        let kind = if header.flags & SHF_EXECINSTR != 0 {
            Kind::Text
        } else if header.kind == SHT_NOBITS {
            Kind::Bss
        } else if header.flags & SHF_WRITE != 0 {
            Kind::Data
        } else {
            Kind::ReadOnly
        };
        let data = if kind == Kind::Bss {
            Vec::new()
        } else {
            file.slice(header.offset, header.size)?.to_vec()
        };
        loaded.push(Some(sections.len()));
        sections.push(Section {
            name: file.cstr(names + u64::from(header.name))?,
            kind,
            align: header.align.max(1),
            data,
            size: header.size,
            relocs: Vec::new(),
        });
    }

    let symtab = headers
        .iter()
        .find(|h| h.kind == SHT_SYMTAB)
        .ok_or("the file has no symbol table")?;
    let strings = headers
        .get(symtab.link as usize)
        .ok_or("the symbol table has no string table")?
        .offset;
    let mut symbols = Vec::new();
    for index in 0..symtab.size / 24 {
        let at = symtab.offset + index * 24;
        let info = file.u8(at + 4)?;
        let section = file.u16(at + 6)?;
        let value = file.u64(at + 8)?;
        let place = match section {
            SHN_UNDEF => Place::Undefined,
            SHN_ABS => Place::Absolute(value),
            SHN_COMMON => {
                return Err("the file has a common symbol, which is not taken".to_string());
            }
            n if n >= SHN_LORESERVE => Place::Absolute(0),
            n => match loaded.get(usize::from(n)) {
                Some(Some(index)) => Place::Section(*index, value),
                _ => Place::Absolute(0),
            },
        };
        let symbol_name = if info & 0xF == STT_SECTION {
            String::new()
        } else {
            file.cstr(strings + u64::from(file.u32(at)?))?
        };
        symbols.push(Symbol {
            name: symbol_name,
            place,
            global: info >> 4 != STB_LOCAL,
        });
    }

    for header in &headers {
        match header.kind {
            SHT_REL => return Err("a relocation table without addends is not taken".to_string()),
            SHT_RELA => {}
            _ => continue,
        }
        let Some(Some(target)) = loaded.get(header.info as usize) else {
            continue;
        };
        for r in 0..header.size / 24 {
            let at = header.offset + r * 24;
            let offset = file.u64(at)?;
            let info = file.u64(at + 8)?;
            let addend = file.u64(at + 16)? as i64;
            let kind = match (info & 0xFFFF_FFFF) as u32 {
                R_X86_64_64 => RelocKind::Abs64,
                R_X86_64_PC32 | R_X86_64_PLT32 => RelocKind::Rel32,
                other => {
                    return Err(format!("the relocation type {other} is not taken"));
                }
            };
            let symbol = (info >> 32) as usize;
            if symbol >= symbols.len() {
                return Err(format!(
                    "a relocation names symbol {symbol}, which does not exist"
                ));
            }
            sections[*target].relocs.push(Reloc {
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
