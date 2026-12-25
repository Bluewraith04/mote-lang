//! Source files, normalized paths and access to their text.

use std::fmt;
use std::path::Path;
use std::sync::Arc;

use crate::hash::FxHashMap;

use crate::diag::Diag;
use crate::ids::Id;
use crate::registry::Code;
use crate::span::Span;
use crate::text::LineIndex;

/// Marker of the ids that name source files.
pub struct SourceFile;

pub type FileId = Id<SourceFile>;

/// Largest file text in bytes.
pub const MAX_FILE_BYTES: u64 = u32::MAX as u64;

/// A UTF-8 path with `/` separators and no `.`, `..` inside or empty segments.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NormPath(String);

impl NormPath {
    /// Normalizes lexically; the case of names is kept.
    pub fn new(path: &str) -> NormPath {
        let path = path.replace('\\', "/");
        let drive =
            path.as_bytes().get(1) == Some(&b':') && path.as_bytes()[0].is_ascii_alphabetic();
        let (root, rest) = if drive {
            let letter = path[..1].to_ascii_lowercase();
            match path[2..].strip_prefix('/') {
                Some(rest) => (format!("{letter}:/"), rest),
                None => (format!("{letter}:"), &path[2..]),
            }
        } else if let Some(rest) = path.strip_prefix("//") {
            ("//".to_string(), rest)
        } else if let Some(rest) = path.strip_prefix('/') {
            ("/".to_string(), rest)
        } else {
            (String::new(), path.as_str())
        };
        // A UNC server and share cannot be stepped out of.
        let fixed = if root == "//" { 2 } else { 0 };
        let mut parts: Vec<&str> = Vec::new();
        for part in rest.split('/') {
            match part {
                "" | "." => {}
                ".." if parts.len() > fixed && parts.last() != Some(&"..") => {
                    parts.pop();
                }
                ".." if !root.is_empty() => {}
                _ => parts.push(part),
            }
        }
        NormPath(format!("{root}{}", parts.join("/")))
    }

    /// Normalizes an operating system path, which must be valid UTF-8.
    pub fn from_path(path: &Path) -> Result<NormPath, LoadError> {
        match path.to_str() {
            Some(text) => Ok(NormPath::new(text)),
            None => Err(LoadError::Io {
                path: NormPath::new(&path.to_string_lossy()),
                message: "the path is not valid UTF-8".to_string(),
            }),
        }
    }

    /// The name of a file that exists only in memory.
    pub fn virtual_file(name: &str) -> NormPath {
        NormPath(format!("<virtual>/{name}"))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for NormPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Why a file's text could not be taken.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoadError {
    TooLarge { path: NormPath },
    NotUtf8 { path: NormPath, offset: usize },
    Io { path: NormPath, message: String },
}

impl LoadError {
    pub fn path(&self) -> &NormPath {
        match self {
            LoadError::TooLarge { path }
            | LoadError::NotUtf8 { path, .. }
            | LoadError::Io { path, .. } => path,
        }
    }

    /// The diagnostic for this error, placed at `at`.
    pub fn diagnostic(&self, at: Span) -> Diag {
        match self {
            LoadError::TooLarge { .. } => {
                Diag::error(Code::E8010, "source file is larger than 4 GiB")
                    .primary(at, "this file is not read")
                    .rule("a source file is smaller than 4 GiB")
                    .help("split the file into modules")
            }
            LoadError::NotUtf8 { offset, .. } => {
                Diag::error(Code::E8011, "source file is not valid UTF-8")
                    .primary(at, format!("invalid byte at offset {offset}"))
                    .rule("source files are UTF-8 text")
                    .help("save the file with UTF-8 encoding")
            }
            LoadError::Io { message, .. } => {
                Diag::error(Code::E8012, format!("cannot read source file: {message}"))
                    .primary(at, "this file is not read")
                    .rule("every source file of a module must be readable")
                    .help("check that the file exists and its permissions allow reading")
            }
        }
    }
}

/// Read access to source text for renderers and fixes.
pub trait SourceProvider: Send + Sync {
    fn path(&self, file: FileId) -> &NormPath;
    fn text(&self, file: FileId) -> Arc<str>;
    fn line_index(&self, file: FileId) -> Arc<LineIndex>;
    fn display_name(&self, file: FileId) -> String;
    fn contains(&self, file: FileId) -> bool;
}

struct Entry {
    path: NormPath,
    index: Arc<LineIndex>,
    text: Arc<str>,
}

impl Entry {
    fn new(path: NormPath, text: &str) -> Entry {
        let text: Arc<str> = text.into();
        Entry {
            path,
            index: Arc::new(LineIndex::new(text.clone())),
            text,
        }
    }
}

/// Files held in memory, one id per path.
#[derive(Default)]
pub struct SourceMap {
    files: Vec<Entry>,
    ids: FxHashMap<NormPath, FileId>,
    root: Option<NormPath>,
}

impl SourceMap {
    pub fn new() -> SourceMap {
        SourceMap::default()
    }

    /// Sets the directory left out of displayed names.
    pub fn set_root(&mut self, root: NormPath) {
        self.root = Some(root);
    }

    /// Adds a file, or replaces its text if the path is known.
    pub fn add_file(&mut self, path: NormPath, text: String) -> Result<FileId, LoadError> {
        if text.len() as u64 >= MAX_FILE_BYTES {
            return Err(LoadError::TooLarge { path });
        }
        if let Some(&file) = self.ids.get(&path) {
            self.files[file.as_usize()] = Entry::new(path, &text);
            return Ok(file);
        }
        let file = FileId::from_u32(self.files.len() as u32);
        self.ids.insert(path.clone(), file);
        self.files.push(Entry::new(path, &text));
        Ok(file)
    }

    /// Adds a file from its bytes, keeping any byte order mark and line ending.
    pub fn add_bytes(&mut self, path: NormPath, bytes: Vec<u8>) -> Result<FileId, LoadError> {
        match String::from_utf8(bytes) {
            Ok(text) => self.add_file(path, text),
            Err(error) => Err(LoadError::NotUtf8 {
                path,
                offset: error.utf8_error().valid_up_to(),
            }),
        }
    }

    pub fn replace_text(&mut self, file: FileId, text: String) -> Result<(), LoadError> {
        let path = self.files[file.as_usize()].path.clone();
        self.add_file(path, text).map(|_| ())
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

impl SourceProvider for SourceMap {
    fn path(&self, file: FileId) -> &NormPath {
        &self.files[file.as_usize()].path
    }

    fn text(&self, file: FileId) -> Arc<str> {
        self.files[file.as_usize()].text.clone()
    }

    fn line_index(&self, file: FileId) -> Arc<LineIndex> {
        self.files[file.as_usize()].index.clone()
    }

    fn display_name(&self, file: FileId) -> String {
        let path = self.path(file).as_str();
        let inside = self
            .root
            .as_ref()
            .and_then(|root| path.strip_prefix(root.as_str())?.strip_prefix('/'));
        inside.unwrap_or(path).to_string()
    }

    fn contains(&self, file: FileId) -> bool {
        file.as_usize() < self.files.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_are_normalized() {
        for (input, expected) in [
            ("a/./b//c/", "a/b/c"),
            ("a/b/../c", "a/c"),
            ("../../a", "../../a"),
            ("/../a", "/a"),
            (r"C:\x\y\..\z", "c:/x/z"),
            (r"\\server\share\x\..", "//server/share"),
            (r"\\server\share\..\..", "//server/share"),
        ] {
            assert_eq!(NormPath::new(input).as_str(), expected, "{input}");
        }
    }

    #[test]
    fn text_is_kept_as_given() {
        let mut map = SourceMap::new();
        map.set_root(NormPath::new("/pkg"));
        let text = "\u{feff}a\r\n";
        let file = map
            .add_bytes(NormPath::new("/pkg/src/a.mote"), text.into())
            .unwrap();
        assert_eq!(&*map.text(file), text);
        assert_eq!(map.display_name(file), "src/a.mote");
        let error = map.add_bytes(NormPath::new("b"), vec![b'o', b'k', 0xff]);
        assert_eq!(
            error,
            Err(LoadError::NotUtf8 {
                path: NormPath::new("b"),
                offset: 2
            })
        );
    }

    #[cfg(windows)]
    #[test]
    fn non_utf8_paths_are_refused() {
        use std::os::windows::ffi::OsStringExt;
        let path = std::ffi::OsString::from_wide(&[0x61, 0xd800]);
        let error = NormPath::from_path(Path::new(&path));
        assert!(matches!(error, Err(LoadError::Io { .. })));
    }

    #[cfg(unix)]
    #[test]
    fn non_utf8_paths_are_refused() {
        use std::os::unix::ffi::OsStrExt;
        let path = std::ffi::OsStr::from_bytes(&[0x61, 0xff]);
        let error = NormPath::from_path(Path::new(path));
        assert!(matches!(error, Err(LoadError::Io { .. })));
    }
}
