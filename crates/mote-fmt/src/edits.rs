//! The difference between a text and its formatting: edits of the gaps
//! between tokens, and a unified diff of lines.

use std::fmt::Write;
use std::ops::Range;

use mote_syntax::SyntaxKind::{self, *};
use mote_syntax::lex;

/// Replaces the bytes of `range` with `text`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    pub range: Range<usize>,
    pub text: String,
}

/// The text with the edits, which are in order, applied.
pub fn apply(text: &str, edits: &[Edit]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    for edit in edits {
        out.push_str(&text[at..edit.range.start]);
        out.push_str(&edit.text);
        at = edit.range.end;
    }
    out.push_str(&text[at..]);
    out
}

type Token<'a> = (SyntaxKind, &'a str, usize);

fn tokens(text: &str) -> Vec<Token<'_>> {
    let lexed = lex(text);
    let mut at = 0;
    let mut out = Vec::new();
    for (&kind, &len) in lexed.kinds.iter().zip(&lexed.lens) {
        let end = at + len as usize;
        if !matches!(kind, WHITESPACE | NEWLINE) {
            out.push((kind, &text[at..end], at));
        }
        at = end;
    }
    out
}

struct Builder<'a> {
    old: &'a str,
    new: &'a str,
    edits: Vec<Edit>,
}

impl Builder<'_> {
    /// Makes `old[from]` read as `new[to]`, merging with an adjacent edit.
    fn replace(&mut self, from: Range<usize>, to: Range<usize>) {
        let text = &self.new[to];
        if &self.old[from.clone()] == text {
            return;
        }
        match self.edits.last_mut() {
            Some(last) if last.range.end == from.start => {
                last.range.end = from.end;
                last.text.push_str(text);
            }
            _ => self.edits.push(Edit {
                range: from,
                text: text.to_string(),
            }),
        }
    }
}

/// The edits that turn `old` into `new`, keeping the tokens they share.
pub fn edits(old: &str, new: &str) -> Vec<Edit> {
    let (a, b) = (tokens(old), tokens(new));
    let same = |i: usize, j: usize| {
        a.get(i)
            .zip(b.get(j))
            .is_some_and(|(x, y)| (x.0, x.1) == (y.0, y.1))
    };
    let separator = |t: &Token<'_>| matches!(t.0, COMMA | SEMI);
    let mut out = Builder {
        old,
        new,
        edits: Vec::new(),
    };
    // Where the last token that both texts share ends.
    let (mut i, mut j, mut from, mut to) = (0, 0, 0, 0);
    while i < a.len() && j < b.len() {
        if same(i, j) {
            out.replace(from..a[i].2, to..b[j].2);
            from = a[i].2 + a[i].1.len();
            to = b[j].2 + b[j].1.len();
            (i, j) = (i + 1, j + 1);
        } else if separator(&a[i]) && same(i + 1, j) {
            i += 1;
        } else if separator(&b[j]) && same(i, j + 1) {
            j += 1;
        } else if a[i].0 == b[j].0 && (same(i + 1, j + 1) || i + 1 == a.len()) {
            // A comment or string that changed in place.
            out.replace(from..a[i].2, to..b[j].2);
            let (end_a, end_b) = (a[i].2 + a[i].1.len(), b[j].2 + b[j].1.len());
            out.replace(a[i].2..end_a, b[j].2..end_b);
            (from, to) = (end_a, end_b);
            (i, j) = (i + 1, j + 1);
        } else {
            break;
        }
    }
    // What is left is replaced up to the tokens both texts end with.
    let (mut end_a, mut end_b) = (a.len(), b.len());
    while end_a > i && end_b > j && same(end_a - 1, end_b - 1) {
        (end_a, end_b) = (end_a - 1, end_b - 1);
    }
    let start = |t: &[Token<'_>], at: usize, len: usize| t.get(at).map_or(len, |t| t.2);
    let (mut stop_a, mut stop_b) = (start(&a, end_a, old.len()), start(&b, end_b, new.len()));
    out.replace(from..stop_a, to..stop_b);
    for (x, y) in a[end_a..].iter().zip(&b[end_b..]) {
        let (after_a, after_b) = (x.2 + x.1.len(), y.2 + y.1.len());
        stop_a = start(&a, end_a + 1, old.len());
        stop_b = start(&b, end_b + 1, new.len());
        out.replace(after_a..stop_a, after_b..stop_b);
        (end_a, end_b) = (end_a + 1, end_b + 1);
    }
    out.edits
}

/// Lines of context around a change in a diff.
const CONTEXT: usize = 3;
/// Most changes the shortest diff is searched for.
const MAX_CHANGES: usize = 4000;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Line {
    Same,
    Removed,
    Added,
}

/// The shortest script turning `a` into `b`, or all of `a` removed and all
/// of `b` added when it is too long to search for.
fn script(a: &[&str], b: &[&str]) -> Vec<Line> {
    let (n, m) = (a.len() as isize, b.len() as isize);
    let max = (n + m).min(MAX_CHANGES as isize);
    let at = |k: isize| (k + max) as usize;
    let mut v = vec![0isize; 2 * max as usize + 2];
    let mut trace = Vec::new();
    for d in 0..=max {
        trace.push(v.clone());
        let mut k = -d;
        while k <= d {
            let down = k == -d || k != d && v[at(k - 1)] < v[at(k + 1)];
            let mut x = if down { v[at(k + 1)] } else { v[at(k - 1)] + 1 };
            let mut y = x - k;
            while x < n && y < m && a[x as usize] == b[y as usize] {
                (x, y) = (x + 1, y + 1);
            }
            v[at(k)] = x;
            if x >= n && y >= m {
                return backtrack(&trace, at, n, m);
            }
            k += 2;
        }
    }
    let mut all = vec![Line::Removed; a.len()];
    all.extend(vec![Line::Added; b.len()]);
    all
}

fn backtrack(trace: &[Vec<isize>], at: impl Fn(isize) -> usize, n: isize, m: isize) -> Vec<Line> {
    let (mut x, mut y) = (n, m);
    let mut out = Vec::new();
    for (d, v) in trace.iter().enumerate().rev() {
        let d = d as isize;
        let k = x - y;
        let down = k == -d || k != d && v[at(k - 1)] < v[at(k + 1)];
        let previous = if down { k + 1 } else { k - 1 };
        let (px, py) = if d == 0 {
            (0, 0)
        } else {
            (v[at(previous)], v[at(previous)] - previous)
        };
        while x > px && y > py {
            out.push(Line::Same);
            (x, y) = (x - 1, y - 1);
        }
        if d > 0 {
            out.push(if down { Line::Added } else { Line::Removed });
        }
        (x, y) = (px, py);
    }
    out.reverse();
    out
}

/// A unified diff from `old` to `new`, or nothing if their lines are alike.
pub fn diff(path: &str, old: &str, new: &str) -> String {
    let a: Vec<&str> = old.split_inclusive('\n').collect();
    let b: Vec<&str> = new.split_inclusive('\n').collect();
    let head = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let tail = a[head..]
        .iter()
        .rev()
        .zip(b[head..].iter().rev())
        .take_while(|(x, y)| x == y)
        .count();
    let mut lines = vec![Line::Same; head];
    lines.extend(script(&a[head..a.len() - tail], &b[head..b.len() - tail]));
    lines.extend(vec![Line::Same; tail]);
    let changed: Vec<usize> = (0..lines.len())
        .filter(|&i| lines[i] != Line::Same)
        .collect();
    if changed.is_empty() {
        return String::new();
    }
    let mut out = format!("--- {path}\n+++ {path}\n");
    // The lines of each text before entry `i` of the script.
    let mut before = vec![(0usize, 0usize)];
    for line in &lines {
        let (x, y) = before[before.len() - 1];
        before.push((
            x + usize::from(*line != Line::Added),
            y + usize::from(*line != Line::Removed),
        ));
    }
    let mut next = 0;
    while next < changed.len() {
        let mut last = next;
        while last + 1 < changed.len() && changed[last + 1] - changed[last] <= 2 * CONTEXT + 1 {
            last += 1;
        }
        let from = changed[next].saturating_sub(CONTEXT);
        let to = (changed[last] + CONTEXT + 1).min(lines.len());
        let (old_at, new_at) = before[from];
        let (old_end, new_end) = before[to];
        let _ = writeln!(
            out,
            "@@ -{},{} +{},{} @@",
            old_at + 1,
            old_end - old_at,
            new_at + 1,
            new_end - new_at
        );
        for i in from..to {
            let (x, y) = before[i];
            let (mark, text) = match lines[i] {
                Line::Same => (' ', a[x]),
                Line::Removed => ('-', a[x]),
                Line::Added => ('+', b[y]),
            };
            out.push(mark);
            out.push_str(text);
            if !text.ends_with('\n') {
                out.push_str("\n\\ No newline at end of file\n");
            }
        }
        next = last + 1;
    }
    out
}
