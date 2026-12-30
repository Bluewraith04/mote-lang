//! Chooses which sections an image holds, where each goes inside its kind of
//! memory, and writes the addresses its relocations name.

use std::collections::BTreeMap;

use crate::LinkError;
use crate::object::{Kind, Object, Place, RelocKind};

/// What a symbol stands for once the objects are together.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Target {
    Section(usize, usize, u64),
    Absolute(u64),
    Import(String),
}

/// The sections that are kept and their places within each kind of memory.
pub(crate) struct Layout {
    objects: Vec<Object>,
    /// For each section of each object, its offset in its kind of memory,
    /// or none when nothing reaches it.
    placed: Vec<Vec<Option<u64>>>,
    sizes: [u64; 4],
    aligns: [u64; 4],
    globals: BTreeMap<String, (usize, usize)>,
    /// The functions that are imported and used, in order of first use.
    pub imports: Vec<String>,
    entry: Target,
}

/// The contents of each kind of memory, and what the image needs fixed up.
pub(crate) struct Patched {
    /// The bytes of `Text`, `ReadOnly` and `Data`; `Bss` has none.
    pub contents: [Vec<u8>; 4],
    /// The addresses at which a 64 bit address is stored.
    pub fixups: Vec<u64>,
    pub entry: u64,
}

pub(crate) fn align_up(value: u64, align: u64) -> u64 {
    value.div_ceil(align) * align
}

impl Layout {
    /// Keeps the sections the symbol `entry` reaches.
    ///
    /// `imports` says whether a symbol that no object defines is a function
    /// the image imports.
    pub(crate) fn new(
        objects: Vec<Object>,
        entry: &str,
        imports: &dyn Fn(&str) -> bool,
    ) -> Result<Layout, LinkError> {
        let mut globals: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        for (o, object) in objects.iter().enumerate() {
            for (s, symbol) in object.symbols.iter().enumerate() {
                if !symbol.global || symbol.place == Place::Undefined {
                    continue;
                }
                if globals.insert(symbol.name.clone(), (o, s)).is_some() {
                    return Err(LinkError::Duplicate {
                        symbol: symbol.name.clone(),
                    });
                }
            }
        }
        let mut layout = Layout {
            placed: objects
                .iter()
                .map(|o| vec![None; o.sections.len()])
                .collect(),
            objects,
            sizes: [0; 4],
            aligns: [1; 4],
            globals,
            imports: Vec::new(),
            entry: Target::Absolute(0),
        };
        let Some(&(o, s)) = layout.globals.get(entry) else {
            return Err(LinkError::NoEntry {
                symbol: entry.to_string(),
            });
        };
        layout.entry = layout.resolve(o, s, imports)?;

        // Keep what the entry reaches.
        let mut kept: Vec<Vec<bool>> = layout
            .objects
            .iter()
            .map(|o| vec![false; o.sections.len()])
            .collect();
        let mut work = Vec::new();
        if let Target::Section(o, s, _) = layout.entry {
            kept[o][s] = true;
            work.push((o, s));
        }
        while let Some((o, s)) = work.pop() {
            for r in 0..layout.objects[o].sections[s].relocs.len() {
                let symbol = layout.objects[o].sections[s].relocs[r].symbol;
                if let Target::Section(to, ts, _) = layout.resolve(o, symbol, imports)?
                    && !kept[to][ts]
                {
                    kept[to][ts] = true;
                    work.push((to, ts));
                }
            }
        }

        for (o, object) in layout.objects.iter().enumerate() {
            for (s, section) in object.sections.iter().enumerate() {
                if !kept[o][s] {
                    continue;
                }
                let kind = section.kind.index();
                let offset = align_up(layout.sizes[kind], section.align);
                layout.placed[o][s] = Some(offset);
                layout.sizes[kind] = offset + section.size;
                layout.aligns[kind] = layout.aligns[kind].max(section.align);
            }
        }
        // Imports in order of first use, over the sections that are kept.
        let mut seen = Vec::new();
        for (o, object) in layout.objects.iter().enumerate() {
            for (s, section) in object.sections.iter().enumerate() {
                if layout.placed[o][s].is_none() {
                    continue;
                }
                for reloc in &section.relocs {
                    if let Target::Import(name) = layout.resolve(o, reloc.symbol, imports)?
                        && !seen.contains(&name)
                    {
                        seen.push(name);
                    }
                }
            }
        }
        layout.imports = seen;
        Ok(layout)
    }

    /// The size in bytes of a kind of memory.
    pub(crate) fn size(&self, kind: Kind) -> u64 {
        self.sizes[kind.index()]
    }

    /// The alignment of a kind of memory.
    pub(crate) fn align(&self, kind: Kind) -> u64 {
        self.aligns[kind.index()]
    }

    fn resolve(
        &self,
        object: usize,
        symbol: usize,
        imports: &dyn Fn(&str) -> bool,
    ) -> Result<Target, LinkError> {
        let found = &self.objects[object].symbols[symbol];
        match &found.place {
            Place::Section(s, offset) => Ok(Target::Section(object, *s, *offset)),
            Place::Absolute(address) => Ok(Target::Absolute(*address)),
            Place::Undefined => {
                if let Some(&(o, s)) = self.globals.get(&found.name) {
                    return match &self.objects[o].symbols[s].place {
                        Place::Section(sec, offset) => Ok(Target::Section(o, *sec, *offset)),
                        Place::Absolute(address) => Ok(Target::Absolute(*address)),
                        Place::Undefined => unreachable!("only defined symbols are global here"),
                    };
                }
                if imports(&found.name) {
                    return Ok(Target::Import(found.name.clone()));
                }
                Err(LinkError::Undefined {
                    symbol: found.name.clone(),
                    object: self.objects[object].name.clone(),
                })
            }
        }
    }

    /// Writes the contents of every kind of memory with its relocations
    /// applied, given the address each kind starts at and the address of
    /// each imported function.
    pub(crate) fn patch(
        &self,
        bases: [u64; 4],
        imported: &dyn Fn(&str) -> Option<u64>,
        imports: &dyn Fn(&str) -> bool,
    ) -> Result<Patched, LinkError> {
        let mut contents: [Vec<u8>; 4] = std::array::from_fn(|k| {
            if k == Kind::Bss.index() {
                Vec::new()
            } else {
                vec![0; self.sizes[k] as usize]
            }
        });
        let mut fixups = Vec::new();
        for (o, object) in self.objects.iter().enumerate() {
            for (s, section) in object.sections.iter().enumerate() {
                let Some(offset) = self.placed[o][s] else {
                    continue;
                };
                // Zero filled memory has no bytes to write.
                if section.kind == Kind::Bss {
                    continue;
                }
                let kind = section.kind.index();
                let at = offset as usize;
                contents[kind]
                    .get_mut(at..at + section.data.len())
                    .ok_or_else(|| LinkError::Input {
                        name: object.name.clone(),
                        message: format!("the section `{}` is larger than it says", section.name),
                    })?
                    .copy_from_slice(&section.data);
                for reloc in &section.relocs {
                    let place = bases[kind] + offset + reloc.offset;
                    let target = match self.resolve(o, reloc.symbol, imports)? {
                        Target::Section(to, ts, value) => {
                            let placed = self.placed[to][ts].expect("a reached section is placed");
                            bases[self.objects[to].sections[ts].kind.index()] + placed + value
                        }
                        Target::Absolute(address) => address,
                        Target::Import(name) => imported(&name).ok_or(LinkError::Undefined {
                            symbol: name,
                            object: object.name.clone(),
                        })?,
                    };
                    let value = target.wrapping_add(reloc.addend as u64);
                    let field = offset as usize + reloc.offset as usize;
                    match reloc.kind {
                        RelocKind::Abs64 => {
                            write(&mut contents[kind], field, &value.to_le_bytes(), object)?;
                            fixups.push(place);
                        }
                        RelocKind::Rel32 => {
                            let distance = value.wrapping_sub(place) as i64;
                            let Ok(distance) = i32::try_from(distance) else {
                                return Err(LinkError::Range {
                                    object: object.name.clone(),
                                    section: section.name.clone(),
                                    distance,
                                });
                            };
                            write(&mut contents[kind], field, &distance.to_le_bytes(), object)?;
                        }
                    }
                }
            }
        }
        let entry = match &self.entry {
            Target::Section(o, s, value) => {
                let placed = self.placed[*o][*s].expect("the entry section is placed");
                bases[self.objects[*o].sections[*s].kind.index()] + placed + value
            }
            Target::Absolute(address) => *address,
            Target::Import(name) => {
                return Err(LinkError::NoEntry {
                    symbol: name.clone(),
                });
            }
        };
        Ok(Patched {
            contents,
            fixups,
            entry,
        })
    }
}

fn write(memory: &mut [u8], at: usize, bytes: &[u8], object: &Object) -> Result<(), LinkError> {
    memory
        .get_mut(at..at + bytes.len())
        .ok_or_else(|| LinkError::Input {
            name: object.name.clone(),
            message: "a relocation is outside its section".to_string(),
        })?
        .copy_from_slice(bytes);
    Ok(())
}
