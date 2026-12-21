//! Writes a static ELF executable of x86_64.
//!
//! The image is loaded at a fixed address in up to four segments: the
//! headers, the code, the read only data, and the data with its zero filled
//! tail. It has no section headers, no interpreter and no dynamic section.

use crate::LinkError;
use crate::layout::{Layout, align_up};
use crate::object::{Kind, Object};

const BASE: u64 = 0x40_0000;
const PAGE: u64 = 4096;

const ELF_HEADER: u64 = 64;
const PROGRAM_HEADER: u64 = 56;

const PT_LOAD: u32 = 1;
const PT_GNU_STACK: u32 = 0x6474_e551;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;

struct Segment {
    /// The memory the segment holds, none for the headers.
    kind: Option<Kind>,
    flags: u32,
    offset: u64,
    address: u64,
    file_size: u64,
    memory_size: u64,
}

pub(crate) fn write(objects: Vec<Object>, entry: &str) -> Result<Vec<u8>, LinkError> {
    let layout = Layout::new(objects, entry, &|_| false)?;
    for kind in Kind::ALL {
        if layout.align(kind) > PAGE {
            return Err(LinkError::Align {
                align: layout.align(kind),
            });
        }
    }
    let text = layout.size(Kind::Text);
    let read_only = layout.size(Kind::ReadOnly);
    let data = layout.size(Kind::Data);
    let bss = layout.size(Kind::Bss);
    let has_data = data + bss > 0;
    let load_count = 1 + u64::from(text > 0) + u64::from(read_only > 0) + u64::from(has_data);
    let headers = ELF_HEADER + PROGRAM_HEADER * (load_count + 1);

    let mut segments = vec![Segment {
        kind: None,
        flags: PF_R,
        offset: 0,
        address: BASE,
        file_size: headers,
        memory_size: headers,
    }];
    let mut offset = align_up(headers, PAGE);
    let mut bases = [0u64; 4];
    let mut place = |kind: Kind, flags: u32, file_size: u64, memory_size: u64| {
        let segment = Segment {
            kind: Some(kind),
            flags,
            offset,
            address: BASE + offset,
            file_size,
            memory_size,
        };
        offset = align_up(offset + file_size, PAGE);
        segment
    };
    if text > 0 {
        let segment = place(Kind::Text, PF_R | PF_X, text, text);
        bases[Kind::Text.index()] = segment.address;
        segments.push(segment);
    }
    if read_only > 0 {
        let segment = place(Kind::ReadOnly, PF_R, read_only, read_only);
        bases[Kind::ReadOnly.index()] = segment.address;
        segments.push(segment);
    }
    if has_data {
        let bss_at = align_up(data, layout.align(Kind::Bss));
        let segment = place(Kind::Data, PF_R | PF_W, data, bss_at + bss);
        bases[Kind::Data.index()] = segment.address;
        bases[Kind::Bss.index()] = segment.address + bss_at;
        segments.push(segment);
    }

    let patched = layout.patch(bases, &|_| None, &|_| false)?;
    let mut image = Vec::new();
    // The ELF header.
    image.extend_from_slice(b"\x7fELF\x02\x01\x01\0");
    image.extend_from_slice(&[0; 8]);
    image.extend_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    image.extend_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    image.extend_from_slice(&1u32.to_le_bytes());
    image.extend_from_slice(&patched.entry.to_le_bytes());
    image.extend_from_slice(&ELF_HEADER.to_le_bytes()); // program headers
    image.extend_from_slice(&0u64.to_le_bytes()); // no section headers
    image.extend_from_slice(&0u32.to_le_bytes());
    image.extend_from_slice(&(ELF_HEADER as u16).to_le_bytes());
    image.extend_from_slice(&(PROGRAM_HEADER as u16).to_le_bytes());
    image.extend_from_slice(&((load_count + 1) as u16).to_le_bytes());
    image.extend_from_slice(&64u16.to_le_bytes());
    image.extend_from_slice(&[0; 4]);
    // The program headers.
    for segment in &segments {
        image.extend_from_slice(&PT_LOAD.to_le_bytes());
        image.extend_from_slice(&segment.flags.to_le_bytes());
        image.extend_from_slice(&segment.offset.to_le_bytes());
        image.extend_from_slice(&segment.address.to_le_bytes());
        image.extend_from_slice(&segment.address.to_le_bytes());
        image.extend_from_slice(&segment.file_size.to_le_bytes());
        image.extend_from_slice(&segment.memory_size.to_le_bytes());
        image.extend_from_slice(&PAGE.to_le_bytes());
    }
    image.extend_from_slice(&PT_GNU_STACK.to_le_bytes());
    image.extend_from_slice(&(PF_R | PF_W).to_le_bytes());
    image.extend_from_slice(&[0; 40]);
    // The contents, each segment at its offset.
    for segment in &segments {
        if let Some(kind) = segment.kind {
            image.resize(segment.offset as usize, 0);
            image.extend_from_slice(&patched.contents[kind.index()]);
        }
    }
    Ok(image)
}
