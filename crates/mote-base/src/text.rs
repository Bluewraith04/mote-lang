//! Line and column lookup, display width and normalization checks.

use std::ops::Range;
use std::sync::Arc;

use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

pub const TAB_WIDTH: usize = 4;

/// Byte offset in a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BytePos(pub u32);

/// 1-based column in Unicode scalar values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ScalarCol(pub u32);

/// 0-based column in UTF-16 code units.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Utf16Col(pub u32);

/// 0-based terminal column.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DisplayCol(pub u32);

/// Whether `text` is in Unicode normalization form C.
pub fn is_nfc(text: &str) -> bool {
    unicode_normalization::is_nfc(text)
}

/// The text in normalization form C.
pub fn nfc(text: &str) -> String {
    use unicode_normalization::UnicodeNormalization;
    text.nfc().collect()
}

/// Offsets of the line starts of one version of a file's text.
#[derive(Debug)]
pub struct LineIndex {
    text: Arc<str>,
    starts: Vec<u32>,
}

impl LineIndex {
    pub fn new(text: Arc<str>) -> LineIndex {
        let breaks = text.bytes().enumerate().filter(|&(_, b)| b == b'\n');
        let starts = std::iter::once(0)
            .chain(breaks.map(|(i, _)| i as u32 + 1))
            .collect();
        LineIndex { text, starts }
    }

    pub fn line_count(&self) -> u32 {
        self.starts.len() as u32
    }

    /// The nearest character boundary at or before `offset`.
    pub fn floor_boundary(&self, offset: BytePos) -> BytePos {
        let mut offset = (offset.0 as usize).min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        BytePos(offset as u32)
    }

    /// 1-based line holding `offset`.
    pub fn line_of(&self, offset: BytePos) -> u32 {
        self.starts.partition_point(|&start| start <= offset.0) as u32
    }

    /// Bytes of a 1-based line without its terminator.
    pub fn line_range(&self, line: u32) -> Range<usize> {
        let index = (line.clamp(1, self.line_count()) - 1) as usize;
        let start = self.starts[index] as usize;
        let mut end = match self.starts.get(index + 1) {
            Some(&next) => next as usize - 1,
            None => self.text.len(),
        };
        if self.starts.len() > index + 1 && self.text[start..end].ends_with('\r') {
            end -= 1;
        }
        start..end
    }

    pub fn line_text(&self, line: u32) -> &str {
        &self.text[self.line_range(line)]
    }

    /// The text of a line before `offset`, without a byte order mark.
    fn before(&self, offset: BytePos) -> &str {
        let offset = self.floor_boundary(offset);
        let start = self.starts[self.line_of(offset) as usize - 1] as usize;
        let before = &self.text[start..offset.0 as usize];
        match start {
            0 => before.strip_prefix('\u{feff}').unwrap_or(before),
            _ => before,
        }
    }

    pub fn col_scalar(&self, offset: BytePos) -> ScalarCol {
        ScalarCol(self.before(offset).chars().count() as u32 + 1)
    }

    pub fn col_utf16(&self, offset: BytePos) -> Utf16Col {
        let offset = self.floor_boundary(offset);
        let start = self.starts[self.line_of(offset) as usize - 1] as usize;
        let before = &self.text[start..offset.0 as usize];
        Utf16Col(before.encode_utf16().count() as u32)
    }

    /// Offset of a UTF-16 position, clamped inside the line.
    pub fn offset_from_utf16(&self, line: u32, col: Utf16Col) -> BytePos {
        let range = self.line_range(line);
        let mut units = 0;
        for (offset, ch) in self.text[range.clone()].char_indices() {
            units += ch.len_utf16() as u32;
            if units > col.0 {
                return BytePos((range.start + offset) as u32);
            }
        }
        BytePos(range.end as u32)
    }
}

fn cluster_width(cluster: &str) -> usize {
    match cluster {
        "\t" => TAB_WIDTH,
        _ if cluster.chars().next().is_some_and(char::is_control) => 0,
        _ => cluster.width().min(2),
    }
}

/// The columns a line of source fits in.
pub const LINE_WIDTH: usize = 100;

/// Terminal columns taken by `text`.
pub fn display_width(text: &str) -> usize {
    text.graphemes(true).map(cluster_width).sum()
}

/// Part of a long line around a span.
#[derive(Debug, PartialEq, Eq)]
pub struct CroppedLine {
    pub text: String,
    /// Columns of the span in `text`.
    pub span: Range<usize>,
}

const ELLIPSIS: &str = "...";

/// Shortens a display line to `max_cols`, keeping the span in view.
pub fn crop_line(line: &str, span: Range<usize>, max_cols: usize) -> CroppedLine {
    let total = display_width(line);
    if total <= max_cols {
        return CroppedLine {
            text: line.to_string(),
            span,
        };
    }
    let room = max_cols.saturating_sub(2 * ELLIPSIS.len()).max(1);
    let lead = room.saturating_sub(span.len()) / 2;
    let from = span
        .start
        .saturating_sub(lead)
        .min(total.saturating_sub(room));
    let mut text = String::new();
    let (mut col, mut first, mut last) = (0, None, 0);
    for cluster in line.graphemes(true) {
        let width = cluster_width(cluster);
        if col >= from && col + width <= from + room {
            first.get_or_insert(col);
            text.push_str(cluster);
            last = col + width;
        }
        col += width;
    }
    let first = first.unwrap_or(from);
    let left = if first > 0 { ELLIPSIS } else { "" };
    let shift = |at: usize| at.clamp(first, last) - first + left.len();
    let span = shift(span.start)..shift(span.end);
    let right = if last < total { ELLIPSIS } else { "" };
    CroppedLine {
        text: format!("{left}{text}{right}"),
        span,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Deterministic pseudo-random text over the awkward characters.
    fn random_text(seed: u64) -> String {
        const PIECES: [&str; 8] = ["a", "é", "𝄞", "\n", "\r\n", "\t", " ", "漢"];
        let mut state = seed;
        let mut text = String::from(if seed.is_multiple_of(3) {
            "\u{feff}"
        } else {
            ""
        });
        for _ in 0..seed % 40 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            text.push_str(PIECES[(state >> 61) as usize]);
        }
        text
    }

    #[test]
    fn line_index_matches_a_naive_scan() {
        for seed in 0..2000 {
            let text = random_text(seed);
            let index = LineIndex::new(text.as_str().into());
            let (mut line, mut col, mut utf16) = (1, 1, 0);
            for (offset, ch) in text.char_indices() {
                let at = BytePos(offset as u32);
                assert_eq!(index.line_of(at), line, "{text:?}");
                assert_eq!(index.col_scalar(at), ScalarCol(col), "{text:?}");
                assert_eq!(index.col_utf16(at), Utf16Col(utf16), "{text:?}");
                if ch != '\n' && !text[offset..].starts_with("\r\n") {
                    assert_eq!(index.offset_from_utf16(line, Utf16Col(utf16)), at);
                }
                if ch == '\n' {
                    (line, col, utf16) = (line + 1, 1, 0);
                } else {
                    col += u32::from(ch != '\u{feff}' || offset != 0);
                    utf16 += ch.len_utf16() as u32;
                }
            }
            assert_eq!(index.line_count(), line);
        }
    }

    #[test]
    fn widths() {
        for (text, width) in [
            ("abc", 3),
            ("漢字", 4),
            ("🎉", 2),
            ("🇳🇬", 2),
            ("e\u{301}", 1),
            ("\t", 4),
            ("\u{7}", 0),
        ] {
            assert_eq!(display_width(text), width, "{text:?}");
        }
    }

    #[test]
    fn cropping_keeps_the_span_visible() {
        let line = format!("{}needle{}", "a".repeat(200), "b".repeat(200));
        let cropped = crop_line(&line, 200..206, 100);
        assert_eq!(&cropped.text[cropped.span.clone()], "needle");
        assert!(cropped.text.starts_with("...") && cropped.text.ends_with("..."));
        assert!(cropped.text.len() <= 100);
        assert_eq!(crop_line("short", 0..2, 100).text, "short");
    }
}
