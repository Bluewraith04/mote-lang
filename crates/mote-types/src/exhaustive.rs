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
    Or(Vec<Pat>),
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
            for pat in list {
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
            PatKind::Or(list) => Pat::Or(list.iter().map(|&p| self.lower(p)).collect()),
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

    /// Every way to build a value of `ty`, if there are finitely many.
    fn signature(&self, ty: Ty, heads: &[&Pat]) -> Option<Vec<Ctor>> {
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
        // Each row once for every alternative of its first pattern.
        let mut flat: Vec<(&'p Pat, &[&'p Pat])> = Vec::new();
        for row in rows {
            let mut firsts = Vec::new();
            alternatives(row[0], &mut firsts);
            flat.extend(firsts.into_iter().map(|first| (first, &row[1..])));
        }
        let heads: Vec<&Pat> = flat.iter().map(|&(h, _)| h).collect();

        match head {
            Pat::Or(list) => {
                for pat in list {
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
                    heads
                        .iter()
                        .any(|h| matches!(h, Pat::Ctor(c, _) if c.covers(ctor)))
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
                .map(|p| self.show(p, ty))
                .collect::<Vec<_>>()
                .join(" | "),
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
            } else if let (Pat::Or(list), PatKind::Or(ids)) =
                (pattern, &self.body.pat(arm.pat).kind)
            {
                let mut rows = rows;
                for (alternative, &id) in list.iter().zip(ids) {
                    if self.useful(&rows, &[alternative], &[ty])?.is_none() {
                        out.push(unreachable(self.body.pat(id).span));
                    }
                    rows.push(vec![alternative]);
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
                    "A `let` condition tests whether a pattern matches.",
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
