//! Linker symbol names of functions and static data.
//!
//! A symbol is `_M1`, then `N`, a one digit base 36 count of segments, then
//! each segment as its length in decimal followed by its identifier. An
//! identifier that is not ASCII is Punycode encoded behind a `$`. An instance
//! adds `I`, each type argument behind a `T`, and `E`. A name whose
//! symbol is longer than 240 bytes is written as `_M1H` and the first 32 hex
//! digits of the SHA-256 of the long form. Static data
//! adds the suffix of its kind after the path.

use std::fmt;

use mote_base::StableHasher;
use mote_types::{DefMap, Ty, type_name};

/// The scheme digit that follows `_M` in every symbol.
const VERSION: char = '1';

/// The longest symbol written out in full, in bytes.
const MAX_LENGTH: usize = 240;

/// The most segments one path can have, which a single base 36 digit counts.
const MAX_SEGMENTS: usize = 35;

/// What the name of a vtable entry adds to that of its method.
pub const ENTRY_SUFFIX: &str = ".shim<d>";

/// Why a name has no symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MangleError {
    /// The path has more segments than one digit counts.
    TooManySegments { name: String, segments: usize },
    /// A segment is empty.
    EmptySegment { name: String },
}

impl fmt::Display for MangleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MangleError::TooManySegments { name, segments } => write!(
                f,
                "`{name}` has {segments} path segments; a symbol holds at most {MAX_SEGMENTS}"
            ),
            MangleError::EmptySegment { name } => write!(f, "`{name}` has an empty path segment"),
        }
    }
}

/// The symbol of a function named `pkg.<module path>.<type>.<name>`, followed
/// by the type arguments of an instance, as in `<Int64;pkg.Point>`. A method a
/// trait gives is named `<type path>|<trait path>|<name>`, and its symbol has
/// `X` and the trait path between the type and the name.
pub fn function_symbol(name: &str) -> Result<String, MangleError> {
    if let Some(method) = name.strip_suffix(ENTRY_SUFFIX) {
        return Ok(function_symbol(method)? + ENTRY_SUFFIX);
    }
    let (path, arguments) = split_arguments(name);
    let mut symbol = Symbol::default();
    match path.split('|').collect::<Vec<_>>()[..] {
        [type_path, trait_path, method] => symbol.method(type_path, trait_path, method)?,
        _ => symbol.path(path)?,
    }
    if let Some(arguments) = arguments {
        symbol.instance(arguments)?;
    }
    Ok(finish(symbol.out, ""))
}

/// The word that stands for a type at run time: a hash of its canonical
/// mangled name, `written` being the name of the type.
pub fn type_word(written: &str) -> Result<u64, MangleError> {
    let mut symbol = Symbol::default();
    symbol.argument(written)?;
    let mut hasher = StableHasher::new();
    hasher.write_bytes(finish(symbol.out, "").as_bytes());
    Ok(hasher.finish().low64())
}

/// The word of the type `ty`.
pub(crate) fn type_id(map: &DefMap, ty: Ty) -> u64 {
    match type_word(&type_name(map, ty)) {
        Ok(word) => word,
        Err(error) => mote_base::ice!("the type has no mangled name: {error:?}"),
    }
}

/// The symbol of a static datum of a program.
///
/// `symbol` is the name the IR gives it: a dot, the kind of datum, and the
/// content hash, such as `.str00ab...`. The datum belongs to the root of the
/// program, `root`.
pub fn data_symbol(root: &str, symbol: &str) -> Result<String, MangleError> {
    path_symbol(root, symbol)
}

fn path_symbol(path: &str, suffix: &str) -> Result<String, MangleError> {
    Ok(finish(encoded_path(path)?, suffix))
}

/// Puts the scheme in front of a mangled name, or of its hash if it is long.
fn finish(mangled: String, suffix: &str) -> String {
    let mut out = format!("_M{VERSION}{mangled}");
    if out.len() > MAX_LENGTH {
        let digest = sha256(out.as_bytes());
        out = format!("_M{VERSION}H");
        for byte in &digest[..16] {
            out.push_str(&format!("{byte:02x}"));
        }
    }
    out.push_str(suffix);
    out
}

/// A dotted path as its count of segments and each segment with its length.
fn encoded_path(path: &str) -> Result<String, MangleError> {
    let segments: Vec<&str> = path.split('.').collect();
    if segments.iter().any(|s| s.is_empty()) {
        return Err(MangleError::EmptySegment {
            name: path.to_string(),
        });
    }
    if segments.len() > MAX_SEGMENTS {
        return Err(MangleError::TooManySegments {
            name: path.to_string(),
            segments: segments.len(),
        });
    }
    let mut out = String::from("N");
    out.push(char::from_digit(segments.len() as u32, 36).expect("at most 35 is a digit"));
    for segment in segments {
        let ident = identifier(segment);
        out.push_str(&ident.len().to_string());
        out.push_str(&ident);
    }
    Ok(out)
}

/// A name split into its path and the text between `<` and `>`.
fn split_arguments(name: &str) -> (&str, Option<&str>) {
    match name.split_once('<') {
        Some((path, rest)) => (path, Some(rest.strip_suffix('>').unwrap_or(rest))),
        None => (name, None),
    }
}

/// The letter of a primitive type.
fn primitive(name: &str) -> Option<char> {
    Some(match name {
        "Bool" => 'b',
        "Char" => 'c',
        "Int8" => 'a',
        "Int16" => 's',
        "Int32" => 'i',
        "Int64" => 'l',
        "Int128" => 'q',
        "UInt8" => 'h',
        "UInt16" => 't',
        "UInt32" => 'j',
        "UInt64" => 'm',
        "UInt128" => 'p',
        "ISize" => 'x',
        "USize" => 'y',
        "Float32" => 'f',
        "Float64" => 'd',
        "Null" => 'n',
        "Never" => 'z',
        "StrSlice" => 'e',
        _ => return None,
    })
}

/// A symbol being written, with the paths it has so far.
#[derive(Default)]
struct Symbol {
    out: String,
    /// Each path once, in the order of first appearance.
    paths: Vec<String>,
}

impl Symbol {
    /// A path; a repeated one longer than 8 bytes is written as `B<index>_`.
    fn path(&mut self, path: &str) -> Result<(), MangleError> {
        let encoded = encoded_path(path)?;
        match self.paths.iter().position(|p| *p == encoded) {
            Some(at) if encoded.len() > 8 => {
                self.out.push('B');
                self.out.push_str(&base36(at));
                self.out.push('_');
            }
            Some(_) => self.out.push_str(&encoded),
            None => {
                self.out.push_str(&encoded);
                self.paths.push(encoded);
            }
        }
        Ok(())
    }

    /// A method of a trait: the type, `X`, the trait, then the method, which
    /// the segment count of the type includes.
    fn method(
        &mut self,
        type_path: &str,
        trait_path: &str,
        method: &str,
    ) -> Result<(), MangleError> {
        let whole = encoded_path(&format!("{type_path}.{method}"))?;
        let ident = identifier(method);
        let last = format!("{}{ident}", ident.len());
        self.out.push_str(&whole[..whole.len() - last.len()]);
        self.out.push('X');
        self.path(trait_path)?;
        self.out.push_str(&last);
        Ok(())
    }

    /// The type arguments of an instance, separated by `;`.
    fn instance(&mut self, arguments: &str) -> Result<(), MangleError> {
        self.out.push('I');
        let (mut depth, mut start) = (0usize, 0);
        for (at, c) in arguments.char_indices() {
            match c {
                '<' => depth += 1,
                '>' => depth = depth.saturating_sub(1),
                ';' if depth == 0 => {
                    self.argument(&arguments[start..at])?;
                    start = at + 1;
                }
                _ => {}
            }
        }
        self.argument(&arguments[start..])?;
        self.out.push('E');
        Ok(())
    }

    fn argument(&mut self, name: &str) -> Result<(), MangleError> {
        self.out.push('T');
        if let Some(letter) = primitive(name) {
            self.out.push(letter);
            return Ok(());
        }
        self.out.push('P');
        let (path, arguments) = split_arguments(name);
        self.path(if path == "String" { "std.String" } else { path })?;
        match arguments {
            Some(arguments) => mote_base::stack_guard(|| self.instance(arguments)),
            None => Ok(()),
        }
    }
}

fn base36(mut value: usize) -> String {
    let mut digits = Vec::new();
    loop {
        digits.push(char::from_digit((value % 36) as u32, 36).expect("a digit"));
        value /= 36;
        if value == 0 {
            break;
        }
    }
    digits.iter().rev().collect()
}

/// An identifier as it is written in a symbol.
fn identifier(text: &str) -> String {
    if text.is_ascii() {
        text.to_string()
    } else {
        format!("${}", punycode(text).replace('-', "$"))
    }
}

/// The SHA-256 digest of `bytes`.
fn sha256(bytes: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut message = bytes.to_vec();
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&((bytes.len() as u64) * 8).to_be_bytes());
    for block in message.chunks(64) {
        let mut w = [0u32; 64];
        for (i, word) in block.chunks(4).enumerate() {
            w[i] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choose = (e & f) ^ (!e & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(choose)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(majority);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (word, add) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *word = word.wrapping_add(add);
        }
    }
    let mut digest = [0u8; 32];
    for (chunk, word) in digest.chunks_mut(4).zip(state) {
        chunk.copy_from_slice(&word.to_be_bytes());
    }
    digest
}

/// RFC 3492 encoding of `text`.
fn punycode(text: &str) -> String {
    const BASE: u32 = 36;
    const T_MIN: u32 = 1;
    const T_MAX: u32 = 26;
    const SKEW: u32 = 38;
    const DAMP: u32 = 700;
    let digit = |d: u32| {
        char::from(if d < 26 {
            b'a' + d as u8
        } else {
            b'0' + (d - 26) as u8
        })
    };
    let adapt = |mut delta: u32, points: u32, first: bool| {
        delta /= if first { DAMP } else { 2 };
        delta += delta / points;
        let mut k = 0;
        while delta > ((BASE - T_MIN) * T_MAX) / 2 {
            delta /= BASE - T_MIN;
            k += BASE;
        }
        k + (BASE - T_MIN + 1) * delta / (delta + SKEW)
    };
    let points: Vec<u32> = text.chars().map(u32::from).collect();
    let mut out: String = text.chars().filter(char::is_ascii).collect();
    let basic = out.len() as u32;
    let mut handled = basic;
    if basic > 0 {
        out.push('-');
    }
    let (mut n, mut delta, mut bias) = (128u32, 0u32, 72u32);
    while (handled as usize) < points.len() {
        let next = points
            .iter()
            .copied()
            .filter(|&c| c >= n)
            .min()
            .expect("an unhandled code point remains");
        delta += (next - n) * (handled + 1);
        n = next;
        for &c in &points {
            if c < n {
                delta += 1;
            }
            if c == n {
                let mut q = delta;
                let mut k = BASE;
                loop {
                    let t = if k <= bias {
                        T_MIN
                    } else if k >= bias + T_MAX {
                        T_MAX
                    } else {
                        k - bias
                    };
                    if q < t {
                        break;
                    }
                    out.push(digit(t + (q - t) % (BASE - t)));
                    q = (q - t) / (BASE - t);
                    k += BASE;
                }
                out.push(digit(q));
                bias = adapt(delta, handled + 1, handled == basic);
                delta = 0;
                handled += 1;
            }
        }
        delta += 1;
        n += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_instance_adds_its_type_arguments() {
        assert_eq!(
            function_symbol("pkg.id<Int64;StrSlice>").unwrap(),
            "_M1N23pkg2idITlTeE"
        );
        assert_eq!(
            function_symbol("pkg.id<String>").unwrap(),
            "_M1N23pkg2idITPN23std6StringE"
        );
        assert_eq!(
            function_symbol("pkg.f<pkg.Pair<Bool;Char>>").unwrap(),
            "_M1N23pkg1fITPN23pkg4PairITbTcEE"
        );
    }

    #[test]
    fn a_trait_method_names_its_type_and_trait() {
        assert_eq!(
            function_symbol("util_v1.Foo|std.Debug|fmt").unwrap(),
            "_M1N37util_v13FooXN23std5Debug3fmt"
        );
    }

    #[test]
    fn a_repeated_long_path_is_a_reference() {
        assert_eq!(
            function_symbol("pkg.f<pkg.Point;pkg.Point>").unwrap(),
            "_M1N23pkg1fITPN23pkg5PointTPB1_E"
        );
    }

    #[test]
    fn a_path_is_its_segments_with_lengths() {
        assert_eq!(function_symbol("pkg.main").unwrap(), "_M1N23pkg4main");
        assert_eq!(
            function_symbol("pkg.shapes.Point.new").unwrap(),
            "_M1N43pkg6shapes5Point3new"
        );
    }

    #[test]
    fn data_adds_its_suffix_to_the_root_path() {
        assert_eq!(data_symbol("pkg", ".str00ff").unwrap(), "_M1N13pkg.str00ff");
    }

    #[test]
    fn a_symbol_uses_only_the_symbol_alphabet() {
        let symbol = function_symbol("pkg.größe.Ünï.çode").unwrap();
        assert!(
            symbol
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || "_.$".contains(c)),
            "{symbol}"
        );
    }

    #[test]
    fn non_ascii_identifiers_are_punycode() {
        // The examples of RFC 3492 section 7.1 and the usual German one.
        assert_eq!(punycode("bücher"), "bcher-kva");
        assert_eq!(punycode("München"), "Mnchen-3ya");
        assert_eq!(punycode("ü"), "tda");
        assert_eq!(identifier("bücher"), "$bcher$kva");
    }

    #[test]
    fn thirty_six_segments_have_no_symbol() {
        let name = vec!["a"; 36].join(".");
        assert!(matches!(
            function_symbol(&name),
            Err(MangleError::TooManySegments { segments: 36, .. })
        ));
        let name = vec!["a"; 35].join(".");
        assert!(function_symbol(&name).unwrap().starts_with("_M1Nz"));
    }

    fn hex(digest: [u8; 32]) -> String {
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn sha256_matches_the_published_digests() {
        assert_eq!(
            hex(sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex(sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let long = vec![b'a'; 1000];
        assert_eq!(
            hex(sha256(&long)),
            "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
        );
    }

    #[test]
    fn a_symbol_over_240_bytes_is_a_hash() {
        let segment = "a".repeat(30);
        let name = format!(
            "pkg.{segment}.{segment}.{segment}.{segment}.{segment}.{segment}.{segment}.{segment}.{segment}"
        );
        let symbol = function_symbol(&name).unwrap();
        assert_eq!(symbol.len(), 3 + 32 + 1, "{symbol}");
        assert!(symbol.starts_with("_M1H"));
        assert_eq!(symbol, function_symbol(&name).unwrap());
        let data = data_symbol(&name, ".str00ff").unwrap();
        assert!(
            data.starts_with("_M1H") && data.ends_with(".str00ff"),
            "{data}"
        );
        // Two long names that differ give different symbols.
        let other = name.replacen("pkg", "pkh", 1);
        assert_ne!(function_symbol(&other).unwrap(), symbol);
    }

    #[test]
    fn an_empty_segment_has_no_symbol() {
        assert!(matches!(
            function_symbol("pkg..main"),
            Err(MangleError::EmptySegment { .. })
        ));
    }
}
