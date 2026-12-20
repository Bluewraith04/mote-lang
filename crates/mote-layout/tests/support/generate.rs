//! Random structs and enums, the same ones on every run.

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    /// A number below `bound`.
    pub fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % bound as u64) as usize
    }
}

#[derive(Clone, Debug)]
pub struct Case {
    pub name: String,
    pub is_enum: bool,
    /// The field types of each variant; a struct has one.
    pub variants: Vec<Vec<String>>,
    /// Given for the enums whose variants are all units.
    pub discriminants: Vec<i64>,
}

impl Case {
    #[allow(dead_code)] // Each test file uses a part.
    pub fn is_c_like(&self) -> bool {
        self.is_enum && self.variants.iter().all(Vec::is_empty)
    }

    fn source(&self) -> String {
        let name = &self.name;
        if !self.is_enum {
            let fields: Vec<String> = self.variants[0]
                .iter()
                .enumerate()
                .map(|(at, ty)| format!("    f{at}: {ty}\n"))
                .collect();
            return format!("struct {name} {{\n{}}}\n", fields.concat());
        }
        let variants: Vec<String> = self
            .variants
            .iter()
            .enumerate()
            .map(|(at, fields)| match self.discriminants.get(at) {
                Some(value) => format!("    V{at} = {value}\n"),
                None if fields.is_empty() => format!("    V{at}\n"),
                None => format!("    V{at}({})\n", fields.join(", ")),
            })
            .collect();
        format!("enum {name} {{\n{}}}\n", variants.concat())
    }
}

pub fn source(cases: &[Case]) -> String {
    cases.iter().map(Case::source).collect()
}

const PRIMITIVES: [&str; 17] = [
    "Null", "Bool", "Char", "Int8", "Int16", "Int32", "Int64", "ISize", "UInt8", "UInt16",
    "UInt32", "UInt64", "USize", "Float32", "Float", "String", "Never",
];

fn field(rng: &mut Rng, earlier: &[Case], wide: bool) -> String {
    if !earlier.is_empty() && rng.below(4) == 0 {
        // A recent type, so that values nest several deep.
        let back = rng.below(earlier.len().min(8));
        return earlier[earlier.len() - 1 - back].name.clone();
    }
    if wide && rng.below(16) == 0 {
        return ["Int128", "UInt128"][rng.below(2)].to_string();
    }
    PRIMITIVES[rng.below(PRIMITIVES.len())].to_string()
}

fn fields(rng: &mut Rng, earlier: &[Case], wide: bool, most: usize) -> Vec<String> {
    let count = rng.below(most + 1);
    (0..count).map(|_| field(rng, earlier, wide)).collect()
}

/// `count` types, each using primitives and the ones before it. `wide` allows
/// the 128 bit integers.
pub fn cases(seed: u64, count: usize, wide: bool) -> Vec<Case> {
    let mut rng = Rng::new(seed);
    let mut cases: Vec<Case> = Vec::with_capacity(count);
    for at in 0..count {
        let mut case = Case {
            name: format!("T{at}"),
            is_enum: true,
            variants: Vec::new(),
            discriminants: Vec::new(),
        };
        match rng.below(8) {
            0..3 => {
                case.is_enum = false;
                case.variants = vec![fields(&mut rng, &cases, wide, 6)];
            }
            3 => {
                let count = rng.below(5);
                case.variants = vec![Vec::new(); count];
                let mut value = rng.below(9) as i64 - 4;
                for _ in 0..count {
                    case.discriminants.push(value);
                    value += 1 + rng.below(3) as i64;
                }
            }
            // One variant with data among units.
            4..6 => {
                case.variants = vec![Vec::new(); 1 + rng.below(4)];
                let at = rng.below(case.variants.len());
                case.variants[at] = fields(&mut rng, &cases, wide, 3);
            }
            _ => {
                let count = 1 + rng.below(4);
                case.variants = (0..count)
                    .map(|_| fields(&mut rng, &cases, wide, 3))
                    .collect();
            }
        }
        cases.push(case);
    }
    cases
}
