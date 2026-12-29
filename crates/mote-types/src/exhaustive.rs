//! Exhaustiveness and reachability of patterns, by the usefulness of a row
//! against a pattern matrix.

use std::sync::Arc;

use mote_base::{Code, Span};
use mote_db::Cx;

use crate::body::{Bound, Condition, ExprId, ExprKind, PatId, PatKind, Stmt, TypedBody};
use crate::defs::DefMap;
use crate::generics::adt_instance;
use crate::report::{error, warning};
use crate::sig::{Shape, item_signature};
use crate::ty::{DefId, IntTy, Ty, TyList};

/// Most missing values one diagnostic shows.
const WITNESSES: usize = 3;

/// What the outermost part of a value can be.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ctor {
    Variant(u32),
    Bool(bool),
    Null,
    String(Arc<str>),
    /// Integers or characters, both ends included, ordered as unsigned.
    Range(u128, u128),
    /// Arrays of `len` elements. With `split` the class stands for longer
    /// ones too: the elements before it are at the start, the rest at the end.
    Slice {
        len: usize,
        split: Option<usize>,
    },
}

impl Ctor {
    fn covers(&self, other: &Ctor) -> bool {
        match (self, other) {
            (Ctor::Range(low, high), Ctor::Range(a, b)) => low <= a && b <= high,
            _ => self == other,
        }
    }
}

#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Ctor(Ctor, Vec<Pat>),
    /// An array pattern, which fits every length it has room in if it has
    /// `..` and one length if not.
    Slice {
        prefix: Vec<Pat>,
        rest: bool,
        suffix: Vec<Pat>,
    },
    Or(Vec<(Span, Pat)>),
}

impl Pat {
    /// Whether an array of `len` elements fits.
    fn takes(&self, length: usize) -> bool {
        match self {
            Pat::Slice {
                prefix,
                rest,
                suffix,
            } => {
                let written = prefix.len() + suffix.len();
                written == length || *rest && written < length
            }
            _ => false,
        }
    }

    /// The elements of an array pattern at one length that fits.
    fn elements(&self, length: usize) -> Vec<&Pat> {
        let Pat::Slice { prefix, suffix, .. } = self else {
            return Vec::new();
        };
        let middle = length - prefix.len() - suffix.len();
        let middle = std::iter::repeat_n(&WILD, middle);
        prefix.iter().chain(middle).chain(suffix).collect()
    }
}

/// For each or-pattern inside `pat`, the whole pattern with that or-pattern
/// narrowed to each of its alternatives.
fn narrowed(pat: &Pat) -> Vec<Vec<(Span, Pat)>> {
    fn within(parts: &[Pat], rebuild: &dyn Fn(Vec<Pat>) -> Pat) -> Vec<Vec<(Span, Pat)>> {
        let mut groups = Vec::new();
        for (at, part) in parts.iter().enumerate() {
            for group in mote_base::stack_guard(|| narrowed(part)) {
                let group = group.into_iter().map(|(span, part)| {
                    let mut parts = parts.to_vec();
                    parts[at] = part;
                    (span, rebuild(parts))
                });
                groups.push(group.collect());
            }
        }
        groups
    }
    match pat {
        Pat::Wild => Vec::new(),
        Pat::Ctor(ctor, parts) => within(parts, &|parts| Pat::Ctor(ctor.clone(), parts)),
        Pat::Slice {
            prefix,
            rest,
            suffix,
        } => {
            let all: Vec<Pat> = prefix.iter().chain(suffix).cloned().collect();
            within(&all, &|mut parts| {
                let suffix = parts.split_off(prefix.len());
                Pat::Slice {
                    prefix: parts,
                    rest: *rest,
                    suffix,
                }
            })
        }
        Pat::Or(list) => {
            let mut groups = vec![list.clone()];
            for (_, alternative) in list {
                groups.extend(mote_base::stack_guard(|| narrowed(alternative)));
            }
            groups
        }
    }
}

static WILD: Pat = Pat::Wild;

/// The matrix grew past the limit.
struct TooLarge;

type Rows<'p> = Vec<Vec<&'p Pat>>;

/// Signed values are moved up so that their order is the unsigned one.
const SIGN: u128 = 1 << 127;

fn encode(int: IntTy, bound: Bound) -> u128 {
    if !int.signed() {
        return bound.magnitude;
    }
    let value = if bound.negative {
        bound.magnitude.wrapping_neg()
    } else {
        bound.magnitude
    };
    value ^ SIGN
}

/// The values of an integer or character type.
fn domain(ty: Ty) -> Option<Vec<(u128, u128)>> {
    match ty {
        Ty::Int(int) if int.signed() => {
            let half = 1u128 << (int.bits() - 1);
            Some(vec![(SIGN - half, SIGN + (half - 1))])
        }
        Ty::Int(int) => Some(vec![(0, u128::MAX >> (128 - int.bits()))]),
        Ty::Char => Some(vec![(0, 0xD7FF), (0xE000, 0x10_FFFF)]),
        _ => None,
    }
}

/// The parts of a row's first pattern, one for each alternative.
fn alternatives<'p>(head: &'p Pat, out: &mut Vec<&'p Pat>) {
    match head {
        Pat::Or(list) => {
            for (_, pat) in list {
                mote_base::stack_guard(|| alternatives(pat, out));
            }
        }
        other => out.push(other),
    }
}

struct Matrix<'a, 'db> {
    cx: &'a Cx<'db>,
    map: &'a DefMap,
    body: &'a TypedBody,
    cells: u64,
    /// A pattern that was reported makes the results meaningless.
    broken: bool,
}

impl Matrix<'_, '_> {
    fn lower(&mut self, id: PatId) -> Pat {
        let pat = self.body.pat(id);
        let ty = pat.ty;
        mote_base::stack_guard(|| match &pat.kind {
            PatKind::Error => {
                self.broken = true;
                Pat::Wild
            }
            PatKind::Wild => Pat::Wild,
            PatKind::Binding { sub, .. } => sub.map_or(Pat::Wild, |sub| self.lower(sub)),
            PatKind::Bool(value) => Pat::Ctor(Ctor::Bool(*value), Vec::new()),
            PatKind::Null => Pat::Ctor(Ctor::Null, Vec::new()),
            PatKind::String(value) => Pat::Ctor(Ctor::String(value.clone()), Vec::new()),
            PatKind::Range {
                low,
                high,
                inclusive,
            } => self.range(ty, *low, *high, *inclusive),
            PatKind::Variant {
                variant, fields, ..
            } => {
                let fields = fields.iter().map(|&f| self.lower(f)).collect();
                Pat::Ctor(Ctor::Variant(*variant), fields)
            }
            PatKind::Deref(inner) => self.lower(*inner),
            PatKind::Array {
                prefix,
                rest,
                suffix,
                ..
            } => Pat::Slice {
                prefix: prefix.iter().map(|&p| self.lower(p)).collect(),
                rest: *rest,
                suffix: suffix.iter().map(|&p| self.lower(p)).collect(),
            },
            PatKind::Or(list) => Pat::Or(
                list.iter()
                    .map(|&p| (self.body.pat(p).span, self.lower(p)))
                    .collect(),
            ),
        })
    }

    fn range(&mut self, ty: Ty, low: Option<Bound>, high: Option<Bound>, inclusive: bool) -> Pat {
        let Some(domain) = domain(ty) else {
            self.broken = true;
            return Pat::Wild;
        };
        let value = |bound| match ty {
            Ty::Int(int) => encode(int, bound),
            _ => bound.magnitude,
        };
        let start = low.map_or(domain[0].0, value);
        let end = match high {
            Some(bound) if inclusive => Some(value(bound)),
            Some(bound) => value(bound).checked_sub(1),
            None => domain.last().map(|d| d.1),
        };
        match end {
            Some(end) if start <= end => Pat::Ctor(Ctor::Range(start, end), Vec::new()),
            _ => {
                self.broken = true;
                Pat::Wild
            }
        }
    }

    /// The types of the parts of a value built by `ctor`.
    fn parts(&self, ctor: &Ctor, ty: Ty) -> Vec<Ty> {
        if let Ctor::Slice { len, .. } = ctor {
            let element = self.array(ty).map_or(Ty::Error, |(element, _)| element);
            return vec![element; *len];
        }
        let (Ctor::Variant(variant), Ty::Adt(def, args)) = (ctor, ty) else {
            return Vec::new();
        };
        let adt = adt_instance(self.cx, (def, args));
        adt.as_ref()
            .and_then(|adt| adt.variants.get(*variant as usize))
            .map_or_else(Vec::new, |v| v.fields.iter().map(|f| f.ty).collect())
    }

    /// The ranges of `within` cut wherever a pattern of the column begins or
    /// ends.
    fn split(&self, within: &[(u128, u128)], heads: &[&Pat]) -> Vec<Ctor> {
        let mut cuts: Vec<u128> = Vec::new();
        for head in heads {
            if let Pat::Ctor(Ctor::Range(low, high), _) = head {
                cuts.push(*low);
                cuts.extend(high.checked_add(1));
            }
        }
        cuts.sort_unstable();
        cuts.dedup();
        let mut ranges = Vec::new();
        for &(low, high) in within {
            let mut start = low;
            for &cut in cuts.iter().filter(|&&c| c > low && c <= high) {
                ranges.push(Ctor::Range(start, cut - 1));
                start = cut;
            }
            ranges.push(Ctor::Range(start, high));
        }
        ranges
    }

    /// The element type and length of an array or a slice. The length of a
    /// slice is not known.
    fn array(&self, ty: Ty) -> Option<(Ty, Ty)> {
        let Ty::Adt(def, args) = ty else {
            return None;
        };
        let sliced = ["Slice", "MutSlice", "List"]
            .iter()
            .any(|name| self.map.std_item("list", name) == Some(def));
        match *args.as_slice() {
            [element, length] if Some(def) == self.map.array_def() => Some((element, length)),
            [element] if sliced => Some((element, Ty::Error)),
            _ => None,
        }
    }

    /// The classes of array lengths that the patterns of a column tell apart.
    fn lengths(length: Ty, heads: &[&Pat]) -> Vec<Ctor> {
        let (mut front, mut back, mut exact) = (0, 0, None::<usize>);
        for head in heads {
            if let Pat::Slice {
                prefix,
                rest,
                suffix,
            } = head
            {
                if *rest {
                    front = front.max(prefix.len());
                    back = back.max(suffix.len());
                } else {
                    exact = exact.max(Some(prefix.len()));
                }
            }
        }
        let open = (front + back).max(exact.map_or(0, |longest| longest + 1));
        let class = |len, split| Ctor::Slice { len, split };
        if let Ty::Len(count, _) = length {
            let count = usize::try_from(count).unwrap_or(usize::MAX);
            return vec![if count <= open {
                class(count, None)
            } else {
                class(open, Some(front))
            }];
        }
        (0..open)
            .map(|len| class(len, None))
            .chain([class(open, Some(front))])
            .collect()
    }

    /// Every way to build a value of `ty`, if there are finitely many.
    fn signature(&self, ty: Ty, heads: &[&Pat]) -> Option<Vec<Ctor>> {
        if let Some((_, length)) = self.array(ty) {
            return Some(Self::lengths(length, heads));
        }
        match ty {
            Ty::Bool => Some(vec![Ctor::Bool(false), Ctor::Bool(true)]),
            Ty::Null => Some(vec![Ctor::Null]),
            Ty::Never => Some(Vec::new()),
            Ty::Adt(def, _) => {
                let signature = item_signature(self.cx, def);
                let count = signature.as_adt()?.variants.len() as u32;
                Some((0..count).map(Ctor::Variant).collect())
            }
            _ => Some(self.split(&domain(ty)?, heads)),
        }
    }

    /// A value that `q` matches and no row does, if there is one.
    fn useful<'p>(
        &mut self,
        rows: &Rows<'p>,
        q: &[&'p Pat],
        types: &[Ty],
    ) -> Result<Option<Vec<Pat>>, TooLarge> {
        self.cells += (rows.len() as u64 + 1) * (q.len() as u64 + 1);
        if self.cells > self.cx.limits().pattern_cells {
            return Err(TooLarge);
        }
        self.cx.check_cancelled();
        let (Some((&head, rest)), Some((&ty, types_rest))) = (q.split_first(), types.split_first())
        else {
            return Ok(rows.is_empty().then(Vec::new));
        };
        let column = widest(rows, q);
        if column != 0 {
            return self.swapped(rows, q, types, column);
        }
        // Each row once for every alternative of its first pattern.
        let mut flat: Vec<(&'p Pat, &[&'p Pat])> = Vec::new();
        for row in rows {
            let mut firsts = Vec::new();
            alternatives(row[0], &mut firsts);
            flat.extend(firsts.into_iter().map(|first| (first, &row[1..])));
        }
        let heads: Vec<&Pat> = flat.iter().map(|&(h, _)| h).collect();

        match head {
            Pat::Slice { .. } => {
                let mut column = heads.clone();
                column.push(head);
                let Some(classes) = self.signature(ty, &column) else {
                    return Ok(None);
                };
                for ctor in classes {
                    let Ctor::Slice { len, .. } = ctor else {
                        continue;
                    };
                    if !head.takes(len) {
                        continue;
                    }
                    let args = head.elements(len);
                    let found = self.specialized(&flat, ctor, &args, rest, ty, types_rest)?;
                    if found.is_some() {
                        return Ok(found);
                    }
                }
                Ok(None)
            }
            Pat::Or(list) => {
                for (_, pat) in list {
                    let mut q = vec![pat];
                    q.extend_from_slice(rest);
                    let found = mote_base::stack_guard(|| self.useful(rows, &q, types))?;
                    if found.is_some() {
                        return Ok(found);
                    }
                }
                Ok(None)
            }
            Pat::Ctor(Ctor::Range(low, high), _) => {
                for ctor in self.split(&[(*low, *high)], &heads) {
                    let found = self.specialized(&flat, ctor, &[], rest, ty, types_rest)?;
                    if found.is_some() {
                        return Ok(found);
                    }
                }
                Ok(None)
            }
            Pat::Ctor(ctor, args) => {
                let args: Vec<&Pat> = args.iter().collect();
                self.specialized(&flat, ctor.clone(), &args, rest, ty, types_rest)
            }
            Pat::Wild => {
                let signature = self.signature(ty, &heads);
                let present = |ctor: &Ctor| {
                    heads.iter().any(|h| match (h, ctor) {
                        (Pat::Ctor(c, _), _) => c.covers(ctor),
                        (_, Ctor::Slice { len, .. }) => h.takes(*len),
                        _ => false,
                    })
                };
                if let Some(signature) = &signature
                    && signature.iter().all(present)
                {
                    for ctor in signature {
                        let arity = self.parts(ctor, ty).len();
                        let args: Vec<&Pat> = vec![&WILD; arity];
                        let found =
                            self.specialized(&flat, ctor.clone(), &args, rest, ty, types_rest)?;
                        if found.is_some() {
                            return Ok(found);
                        }
                    }
                    return Ok(None);
                }
                let default: Rows<'p> = flat
                    .iter()
                    .filter(|(h, _)| matches!(h, Pat::Wild))
                    .map(|(_, tail)| tail.to_vec())
                    .collect();
                let found = mote_base::stack_guard(|| self.useful(&default, rest, types_rest))?;
                Ok(found.map(|tail| {
                    let missing = signature
                        .filter(|s| s.iter().any(present))
                        .and_then(|s| s.into_iter().find(|c| !present(c)));
                    let first = match missing {
                        Some(ctor) => {
                            let arity = self.parts(&ctor, ty).len();
                            Pat::Ctor(ctor, vec![Pat::Wild; arity])
                        }
                        None => Pat::Wild,
                    };
                    std::iter::once(first).chain(tail).collect()
                }))
            }
        }
    }

    /// `useful` with `column` moved to the front.
    fn swapped<'p>(
        &mut self,
        rows: &Rows<'p>,
        q: &[&'p Pat],
        types: &[Ty],
        column: usize,
    ) -> Result<Option<Vec<Pat>>, TooLarge> {
        let mut rows = rows.clone();
        rows.iter_mut().for_each(|row| row.swap(0, column));
        let mut q = q.to_vec();
        q.swap(0, column);
        let mut types = types.to_vec();
        types.swap(0, column);
        let found = mote_base::stack_guard(|| self.useful(&rows, &q, &types))?;
        Ok(found.map(|mut witness| {
            witness.swap(0, column);
            witness
        }))
    }

    /// Usefulness among the values built by one constructor.
    fn specialized<'p>(
        &mut self,
        flat: &[(&'p Pat, &[&'p Pat])],
        ctor: Ctor,
        args: &[&'p Pat],
        rest: &[&'p Pat],
        ty: Ty,
        types_rest: &[Ty],
    ) -> Result<Option<Vec<Pat>>, TooLarge> {
        let mut types = self.parts(&ctor, ty);
        let arity = types.len();
        types.extend_from_slice(types_rest);
        let mut rows: Rows<'p> = Vec::new();
        for &(head, tail) in flat {
            let mut row: Vec<&'p Pat> = match head {
                Pat::Wild => vec![&WILD; arity],
                Pat::Ctor(c, parts) if c.covers(&ctor) => parts.iter().collect(),
                Pat::Slice { .. } if matches!(ctor, Ctor::Slice { len, .. } if head.takes(len)) => {
                    head.elements(arity)
                }
                _ => continue,
            };
            row.extend_from_slice(tail);
            rows.push(row);
        }
        let mut q = args.to_vec();
        q.extend_from_slice(rest);
        let found = mote_base::stack_guard(|| self.useful(&rows, &q, &types))?;
        Ok(found.map(|mut parts| {
            let tail = parts.split_off(arity);
            std::iter::once(Pat::Ctor(ctor, parts))
                .chain(tail)
                .collect()
        }))
    }

    /// Values of `ty` that no row matches, at most one more than are shown.
    fn missing(&mut self, rows: &[Pat], ty: Ty) -> Result<Vec<Pat>, TooLarge> {
        let mut found: Vec<Pat> = Vec::new();
        while found.len() <= WITNESSES {
            let matrix: Rows<'_> = rows.iter().chain(&found).map(|p| vec![p]).collect();
            let witness = self.useful(&matrix, &[&WILD], &[ty])?;
            match witness.and_then(|w| w.into_iter().next()) {
                Some(witness) => found.push(witness),
                None => break,
            }
        }
        Ok(found)
    }

    /// A pattern as it is written in source.
    fn show(&self, pat: &Pat, ty: Ty) -> String {
        match pat {
            Pat::Wild => "_".into(),
            Pat::Or(list) => list
                .iter()
                .map(|(_, p)| self.show(p, ty))
                .collect::<Vec<_>>()
                .join(" | "),
            // A witness is built from constructors.
            Pat::Slice { .. } => "_".into(),
            Pat::Ctor(Ctor::Slice { split, .. }, parts) => {
                let element = self.array(ty).map_or(Ty::Error, |(element, _)| element);
                let mut parts: Vec<String> = parts.iter().map(|p| self.show(p, element)).collect();
                if let Some(split) = split {
                    parts.insert(*split, "..".into());
                }
                format!("[{}]", parts.join(", "))
            }
            Pat::Ctor(Ctor::Bool(value), _) => value.to_string(),
            Pat::Ctor(Ctor::Null, _) => "null".into(),
            Pat::Ctor(Ctor::String(value), _) => format!("{value:?}"),
            Pat::Ctor(Ctor::Range(low, high), _) => {
                let one = |value: u128| match ty {
                    Ty::Int(int) if int.signed() => ((value ^ SIGN) as i128).to_string(),
                    Ty::Char => u32::try_from(value)
                        .ok()
                        .and_then(char::from_u32)
                        .map_or_else(|| "_".into(), |c| format!("'{}'", c.escape_default())),
                    _ => value.to_string(),
                };
                if low == high {
                    one(*low)
                } else {
                    format!("{}..={}", one(*low), one(*high))
                }
            }
            Pat::Ctor(Ctor::Variant(variant), parts) => match ty {
                Ty::Adt(def, args) => self.show_variant(def, args, *variant, parts),
                _ => "_".into(),
            },
        }
    }

    fn show_variant(&self, def: DefId, args: TyList, variant: u32, parts: &[Pat]) -> String {
        let instance = adt_instance(self.cx, (def, args));
        let (Some(data), Some(adt)) = (self.map.def(def), instance.as_deref()) else {
            return "_".into();
        };
        let Some(declared) = adt.variants.get(variant as usize) else {
            return "_".into();
        };
        let name = if adt.is_enum {
            format!("{}.{}", data.name, declared.name)
        } else {
            data.name.to_string()
        };
        let fields = declared.fields.iter().zip(parts);
        match declared.shape {
            Shape::Unit => name,
            Shape::Tuple => {
                let parts: Vec<String> = fields.map(|(f, p)| self.show(p, f.ty)).collect();
                if self.map.is_tuple(def) {
                    let comma = if parts.len() == 1 { "," } else { "" };
                    return format!("({}{comma})", parts.join(", "));
                }
                format!("{name}({})", parts.join(", "))
            }
            Shape::Named => {
                let mut parts: Vec<String> = fields
                    .filter(|(_, p)| !matches!(p, Pat::Wild))
                    .map(|(f, p)| format!("{}: {}", f.name, self.show(p, f.ty)))
                    .collect();
                if parts.len() < declared.fields.len() {
                    parts.push("..".into());
                }
                format!("{name} {{ {} }}", parts.join(", "))
            }
        }
    }

    fn check_match(
        &mut self,
        scrutinee: ExprId,
        arms: &[crate::body::Arm],
        out: &mut Vec<mote_base::Diag>,
    ) -> Result<(), TooLarge> {
        let ty = self.body.expr(scrutinee).ty;
        if ty == Ty::Error {
            return Ok(());
        }
        let patterns: Vec<Pat> = arms.iter().map(|a| self.lower(a.pat)).collect();
        if self.broken {
            return Ok(());
        }
        let mut covering: Vec<Pat> = Vec::new();
        for (arm, pattern) in arms.iter().zip(&patterns) {
            let rows: Rows<'_> = covering.iter().map(|p| vec![p]).collect();
            let at = self.body.pat(arm.pat).span;
            if self.useful(&rows, &[pattern], &[ty])?.is_none() {
                out.push(unreachable(at));
            } else {
                let mut reported: Vec<Span> = Vec::new();
                for group in narrowed(pattern) {
                    let mut rows = rows.clone();
                    for (span, narrow) in &group {
                        let inside = reported
                            .iter()
                            .any(|r| r.lo() <= span.lo() && span.hi() <= r.hi());
                        if !inside && self.useful(&rows, &[narrow], &[ty])?.is_none() {
                            out.push(unreachable(*span));
                            reported.push(*span);
                        }
                        rows.push(vec![narrow]);
                    }
                }
            }
            if arm.guard.is_none() {
                covering.push(pattern.clone());
            }
        }
        let missing = self.missing(&covering, ty)?;
        if !missing.is_empty() {
            let mut shown: Vec<String> = missing
                .iter()
                .take(WITNESSES)
                .map(|p| format!("`{}`", self.show(p, ty)))
                .collect();
            if missing.len() > WITNESSES {
                shown.push("others".into());
            }
            out.push(
                error(
                    Code::E2045,
                    self.body.expr(scrutinee).span,
                    "the `match` does not cover every value",
                    "Every value of the matched type matches an arm without a guard.",
                    "add an arm for the missing values, or a `_` arm",
                )
                .note(format!("not covered: {}", shown.join(", "))),
            );
        }
        Ok(())
    }

    /// A value the pattern does not match; `None` if it matches every one.
    fn refutes(&mut self, pat: PatId) -> Result<Option<Option<String>>, TooLarge> {
        let ty = self.body.pat(pat).ty;
        self.broken = false;
        let pattern = self.lower(pat);
        if self.broken || ty == Ty::Error {
            return Ok(None);
        }
        let witness = self.useful(&vec![vec![&pattern]], &[&WILD], &[ty])?;
        let shown = witness
            .and_then(|w| w.into_iter().next())
            .map(|w| self.show(&w, ty));
        Ok(Some(shown))
    }

    /// E2043: a `let` or `for` pattern must match every value.
    fn require_irrefutable(
        &mut self,
        pat: PatId,
        out: &mut Vec<mote_base::Diag>,
    ) -> Result<(), TooLarge> {
        if let Some(Some(witness)) = self.refutes(pat)? {
            out.push(
                error(
                    Code::E2043,
                    self.body.pat(pat).span,
                    "this pattern does not match every value",
                    "A `let` or `for` pattern matches every value.",
                    "use `let .. else`, `if let` or `match`",
                )
                .note(format!("not matched: `{witness}`")),
            );
        }
        Ok(())
    }

    fn conditions(
        &mut self,
        conditions: &[Condition],
        out: &mut Vec<mote_base::Diag>,
    ) -> Result<(), TooLarge> {
        for condition in conditions {
            if let Condition::Let { pat, .. } = condition
                && let Some(None) = self.refutes(*pat)?
            {
                out.push(warning(
                    Code::W2430,
                    self.body.pat(*pat).span,
                    "this pattern always matches",
                    "A condition with a pattern tests whether it matches.",
                    "use a `let` statement",
                ));
            }
        }
        Ok(())
    }

    fn expression(
        &mut self,
        kind: &ExprKind,
        out: &mut Vec<mote_base::Diag>,
    ) -> Result<(), TooLarge> {
        self.broken = false;
        self.cells = 0;
        match kind {
            ExprKind::Match {
                scrutinee, arms, ..
            } => self.check_match(*scrutinee, arms, out),
            ExprKind::If { conditions, .. } | ExprKind::While { conditions, .. } => {
                self.conditions(conditions, out)
            }
            ExprKind::For { pat, .. } | ExprKind::ForEach { pat, .. } => {
                self.require_irrefutable(*pat, out)
            }
            ExprKind::Block { stmts, .. } => {
                for stmt in stmts {
                    if let Stmt::Let {
                        pat,
                        otherwise: None,
                        init: Some(_),
                    } = stmt
                    {
                        self.require_irrefutable(*pat, out)?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

/// The column to take apart next: the first of those most rows look into,
/// among the ones `q` leaves open. The first column stays if `q` looks into
/// it.
fn widest(rows: &Rows<'_>, q: &[&Pat]) -> usize {
    if !matches!(q.first(), Some(Pat::Wild)) {
        return 0;
    }
    let looked = |column: usize| {
        rows.iter()
            .filter(|row| !matches!(row[column], Pat::Wild))
            .count()
    };
    (0..q.len())
        .filter(|&column| matches!(q[column], Pat::Wild))
        .map(|column| (looked(column), std::cmp::Reverse(column)))
        .max()
        .map_or(0, |(_, std::cmp::Reverse(column))| column)
}

fn unreachable(span: Span) -> mote_base::Diag {
    warning(
        Code::W2001,
        span,
        "this pattern is never reached",
        "An earlier arm matches every value this one does.",
        "remove it or move it up",
    )
}

/// Checks every pattern of a body.
pub(crate) fn check(cx: &Cx<'_>, map: &DefMap, body: &TypedBody, out: &mut Vec<mote_base::Diag>) {
    let mut matrix = Matrix {
        cx,
        map,
        body,
        cells: 0,
        broken: false,
    };
    for expr in &body.exprs {
        if matrix.expression(&expr.kind, out).is_err() {
            out.push(error(
                Code::E2553,
                expr.span,
                "these patterns are too large to check",
                "The cases of a pattern matrix are limited.",
                "split the `match` into smaller ones",
            ));
        }
    }
}
