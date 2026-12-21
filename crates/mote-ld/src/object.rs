//! What the readers make of an object file: sections, symbols and
//! relocations, the same for every format.

/// The kind of memory a section is loaded into.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// Executable code.
    Text,
    /// Data that is read and never written.
    ReadOnly,
    /// Data that is written, with initial contents.
    Data,
    /// Data that is written and starts as zeros.
    Bss,
}

impl Kind {
    pub(crate) const ALL: [Kind; 4] = [Kind::Text, Kind::ReadOnly, Kind::Data, Kind::Bss];

    pub(crate) fn index(self) -> usize {
        match self {
            Kind::Text => 0,
            Kind::ReadOnly => 1,
            Kind::Data => 2,
            Kind::Bss => 3,
        }
    }
}

/// How a relocation writes the address of its symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RelocKind {
    /// The 64 bit address of the symbol plus the addend.
    Abs64,
    /// The 32 bit distance from the place to the symbol plus the addend.
    Rel32,
}

#[derive(Clone, Debug)]
pub(crate) struct Reloc {
    /// Where in the section the value is written.
    pub offset: u64,
    /// The index of the symbol in the object.
    pub symbol: usize,
    pub kind: RelocKind,
    pub addend: i64,
}

#[derive(Clone, Debug)]
pub(crate) struct Section {
    pub name: String,
    pub kind: Kind,
    pub align: u64,
    /// The contents; empty for `Bss`.
    pub data: Vec<u8>,
    /// The size in memory.
    pub size: u64,
    pub relocs: Vec<Reloc>,
}

/// Where a symbol is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Place {
    /// Another object defines it.
    Undefined,
    /// At an offset of a section of this object.
    Section(usize, u64),
    /// At a fixed address.
    Absolute(u64),
}

#[derive(Clone, Debug)]
pub(crate) struct Symbol {
    pub name: String,
    pub place: Place,
    /// Whether other objects see the symbol.
    pub global: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct Object {
    pub name: String,
    /// The loaded sections. A relocation names a symbol, which names one.
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

/// A byte slice that reads little endian numbers and reports what is missing.
#[derive(Clone, Copy)]
pub(crate) struct Bytes<'a> {
    pub data: &'a [u8],
}

impl<'a> Bytes<'a> {
    pub(crate) fn slice(&self, at: u64, length: u64) -> Result<&'a [u8], String> {
        let end = at
            .checked_add(length)
            .filter(|&e| e <= self.data.len() as u64);
        match end {
            Some(end) => Ok(&self.data[at as usize..end as usize]),
            None => Err(format!(
                "the file ends before byte {} of its {} bytes",
                at.saturating_add(length),
                self.data.len()
            )),
        }
    }

    pub(crate) fn u8(&self, at: u64) -> Result<u8, String> {
        Ok(self.slice(at, 1)?[0])
    }

    pub(crate) fn u16(&self, at: u64) -> Result<u16, String> {
        let b = self.slice(at, 2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    pub(crate) fn u32(&self, at: u64) -> Result<u32, String> {
        let b = self.slice(at, 4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub(crate) fn u64(&self, at: u64) -> Result<u64, String> {
        let b = self.slice(at, 8)?;
        let mut word = [0; 8];
        word.copy_from_slice(b);
        Ok(u64::from_le_bytes(word))
    }

    /// The text that ends at the first zero byte at or after `at`.
    pub(crate) fn cstr(&self, at: u64) -> Result<String, String> {
        let rest = self
            .data
            .get(at as usize..)
            .ok_or_else(|| format!("a name starts at byte {at}, past the end of the file"))?;
        let end = rest
            .iter()
            .position(|&b| b == 0)
            .ok_or_else(|| format!("the name at byte {at} has no end"))?;
        String::from_utf8(rest[..end].to_vec())
            .map_err(|_| format!("the name at byte {at} is not text"))
    }
}
