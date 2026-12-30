//! Foundations shared by every compiler crate: ids, symbols, sources, hashing
//! and diagnostics.

#![deny(unsafe_code)]

pub mod cancel;
pub mod diag;
pub mod explain;
pub mod fix;
pub mod hash;
pub mod ice;
pub mod ids;
pub mod intern;
pub mod limits;
pub mod lint;
pub mod registry;
pub mod render;
pub mod source;
pub mod span;
pub mod target;
pub mod text;
pub mod trace;

pub use cancel::{CancelToken, Cancelled};
pub use diag::{
    Applicability, ChainStep, Diag, DiagSink, Diagnostic, Edit, ErrorGuaranteed, Label, Note,
    NoteKind, Report, Severity, Suggestion,
};
pub use explain::{explain, explain_list};
pub use fix::{FixResult, apply_fixes};
pub use hash::{Fingerprint, FxHashMap, FxHashSet, Seeded, StableHash, StableHasher};
pub use ice::{ice_context, install_ice_hook};
pub use ids::{Arena, ArenaFull, Id, IdMap, IdSet};
pub use intern::{Ident, Symbol, intern, sym};
pub use limits::{COMPILER_STACK, Limits, stack_guard};
pub use lint::{Level, LintGroup, LintLevels};
pub use registry::{Code, CodeInfo, Status};
pub use render::{ColorChoice, RenderOptions, render_human, render_json_line, render_json_summary};
pub use source::{FileId, LoadError, NormPath, SourceMap, SourceProvider};
pub use span::{DUMMY_SPAN, Expansion, ExpansionKind, ExpansionTable, ExpnId, Span, Spanned};
pub use target::{Abi, Arch, Os, Target, TargetSpec};
pub use text::{
    BytePos, CroppedLine, DisplayCol, LineIndex, ScalarCol, Utf16Col, crop_line, display_width,
};
