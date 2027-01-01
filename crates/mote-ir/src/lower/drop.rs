//! Drops and `close` calls. A local drops where its scope is left, and a value
//! that nothing has taken drops at the end of its statement.

use mote_base::{FileId, FxHashMap, FxHashSet, Span, intern};
use mote_db::Cx;
use mote_types::body::{ExprId, ExprKind, LocalId, PatId, PatKind, TypedBody, WithBinding};
use mote_types::borrow::Ownership;
use mote_types::callable;
use mote_types::comptime::{ConstValue, source_position};
use mote_types::config::build_config;
use mote_types::copy::{
    implements_drop, is_box, is_counted, is_list, is_move_only, is_weak, needs_drop,
    observable_drop,
};
use mote_types::lang::Lang;
use mote_types::sig::SigKind;
use mote_types::traits::{Predicate, implementation};
use mote_types::ty::DefId;
use mote_types::ty::IntTy;
use mote_types::{DefMap, Ty, TyList, adt_instance, item_signature, normalize_concrete, resolve};

use super::closure::held_type;
use super::{Diverged, Lowered, Lowerer, Ref, Storage, Val, concrete, instance_name};
use crate::ir::{BinOp, BlockId, Callee, CalleeRef, FieldKind, IntPred, Op, Type, ValueId};
use crate::mono::Instance;

/// The fields that lead to a part of a value.
type Path = Vec<u32>;

/// What runs when a scope is left.
#[derive(Clone)]
enum Cleanup {
    Local(LocalId),
    /// A part of a matched value that no binding took, and the flag that says
    /// whether it is there.
    Part(ValueId, Ty, Option<u32>),
    /// The `close` call of a `with` binding.
    Close(ExprId),
}

/// An owned value that nothing has taken.
#[derive(Clone)]
pub(super) struct Temp {
    expr: ExprId,
    slot: Option<ValueId>,
    ty: Ty,
    /// The parts that something else took.
    skip: Vec<Path>,
}

#[derive(Default)]
pub(crate) struct Drops {
    facts: Ownership,
    scopes: Vec<Vec<Cleanup>>,
    temps: Vec<Temp>,
    /// The ownership cell of a local, or of the part of it at a path.
    cells: FxHashMap<(LocalId, Path), u32>,
    /// How many ownership cells the body has.
    made_cells: u32,
    /// The cells that have to hold their value for what drops now.
    guards: Vec<u32>,
    /// The parts that are moved somewhere, of each local.
    parts: FxHashMap<LocalId, Vec<Path>>,
    /// Which alternative of an `|` pattern matched.
    matched: FxHashMap<PatId, ValueId>,
}

/// Where the scopes and temporaries stand, to come back to.
#[derive(Clone, Copy)]
pub(crate) struct Mark {
    pub(crate) scopes: usize,
    pub(crate) temps: usize,
}

/// The functions of `std` that handle the references of a counted type.
struct Counted {
    retain: Option<DefId>,
    release: Option<DefId>,
    /// All of them.
    others: Vec<DefId>,
}

fn counted(map: &DefMap, def: DefId) -> Option<Counted> {
    let (module, names): (&str, &[&str]) = if map.is_class(def) {
        let names = &[
            "class_new",
            "class_retain",
            "class_release",
            "class_destroy",
        ];
        ("mem", names)
    } else if is_box(map, def) {
        let names = &["box_retain", "box_payload", "box_isolate", "box_destroy"];
        ("mem", names)
    } else if is_list(map, def) {
        ("list", &["list_retain", "list_destroy", "list_isolate"])
    } else if is_weak(map, def) {
        ("mem", &["weak_retain", "weak_release"])
    } else {
        return None;
    };
    let prefix = if map.is_class(def) {
        "class"
    } else if is_weak(map, def) {
        "weak"
    } else if is_box(map, def) {
        "box"
    } else {
        "list"
    };
    let item = |name: &str| map.std_item(module, name);
    Some(Counted {
        retain: item(&format!("{prefix}_retain")),
        release: item(&format!("{prefix}_release")),
        others: names.iter().filter_map(|name| item(name)).collect(),
    })
}

/// The type arguments of the functions that count the references of `ty`: a
/// class is given whole.
fn glue_args(map: &DefMap, def: DefId, args: TyList, ty: Ty) -> TyList {
    if map.is_class(def) {
        TyList::new(&[ty])
    } else {
        args
    }
}

/// The function of `std` named `name` that handles the references of a
/// `String`.
fn string_glue(map: &DefMap, name: &str) -> Option<Instance> {
    Some((map.std_item("text", name)?, TyList::new(&[])))
}

/// The `drop` method that the program declares for `ty`.
fn own_drop(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> Option<Instance> {
    if !implements_drop(cx, map, ty) {
        return None;
    }
    let drop = map.lang_item(Lang::Drop)?;
    let (block, args) = resolve(cx, &Predicate::new(drop, &[ty]))?;
    let method = implementation(map, block, intern("drop"))?;
    Some((method, TyList::new(&args)))
}

/// The `drop` method that `ty` has of its own.
fn drop_method(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> Option<Instance> {
    if ty == Ty::String {
        return string_glue(map, "string_release");
    }
    if let Ty::Adt(def, args) = ty
        && let Some(glue) = counted(map, def)
    {
        return Some((glue.release?, glue_args(map, def, args, ty)));
    }
    own_drop(cx, map, ty)
}

/// What creating, calling and dropping a value of `ty` calls, where it is a
/// function value or an owning closure.
fn closure_glue(cx: &Cx<'_>, map: &DefMap, ty: Ty, found: &mut Vec<Instance>) {
    let mem = |name: &str, args: &[Ty]| {
        let function = map.std_item("mem", name)?;
        Some((function, TyList::new(args)))
    };
    if matches!(ty, Ty::Dyn(..)) {
        found.extend(mem("dyn_retain", &[]));
        found.extend(mem("dyn_release", &[]));
        return;
    }
    let closure = callable::closure(ty).filter(|c| c.owning);
    if closure.is_none() && !matches!(ty, Ty::Fn(..)) {
        return;
    }
    found.extend(mem("closure_retain", &[]));
    found.extend(mem("closure_release", &[]));
    let Some(closure) = closure else {
        return;
    };
    let held = [held_type(map, closure.captures)];
    found.extend(mem("closure_new", &held));
    found.extend(mem("closure_destroy", &held));
    let params = &[];
    if closure
        .captures
        .iter()
        .any(|&t| is_move_only(cx, map, params, t))
    {
        found.extend(mem("closure_emptied", &held));
    }
    if closure.mutates {
        found.extend(mem("closure_isolate", &held));
    }
}

/// The types of the values that a value of `ty` holds.
fn held(cx: &Cx<'_>, map: &DefMap, ty: Ty) -> Vec<Ty> {
    if let Some(closure) = callable::closure(ty).filter(|c| c.owning) {
        return closure.captures.to_vec();
    }
    let Ty::Adt(def, args) = ty else {
        return Vec::new();
    };
    if map.array_def() == Some(def) || is_counted(map, def) {
        return args.as_slice().first().copied().into_iter().collect();
    }
    let Some(sig) = adt_instance(cx, (def, args)) else {
        return Vec::new();
    };
    let fields = sig.variants.iter().flat_map(|v| &v.fields);
    fields.map(|f| normalize_concrete(cx, f.ty)).collect()
}

/// The `drop` methods that dropping a value of `ty` calls.
pub(crate) fn drop_methods(
    cx: &Cx<'_>,
    map: &DefMap,
    ty: Ty,
    seen: &mut FxHashSet<Ty>,
    found: &mut Vec<Instance>,
) {
    if !seen.insert(ty) || !needs_drop(cx, map, ty) {
        return;
    }
    found.extend(drop_method(cx, map, ty));
    closure_glue(cx, map, ty, found);
    if ty == Ty::String {
        found.extend(string_glue(map, "string_retain"));
    }
    if let Ty::Adt(def, args) = ty
        && let Some(glue) = counted(map, def)
    {
        // The compiler also calls these where a value is copied, read or
        // written.
        let given = glue_args(map, def, args, ty);
        found.extend(glue.others.into_iter().map(|function| (function, given)));
        if map.is_class(def) {
            found.extend(own_drop(cx, map, ty));
        }
    }
    for inner in held(cx, map, ty) {
        mote_base::stack_guard(|| drop_methods(cx, map, inner, seen, found));
    }
}

/// Whether the body has anything to run where a scope is left.
fn cleans(cx: &Cx<'_>, map: &DefMap, body: &TypedBody) -> bool {
    let mut seen = FxHashSet::default();
    let types = body.exprs.iter().map(|e| e.ty);
    let types = types.chain(body.locals.iter().map(|l| l.ty));
    let mut types = types.filter(|&ty| seen.insert(ty));
    types.any(|ty| needs_drop(cx, map, ty))
        || body
            .exprs
            .iter()
            .any(|e| matches!(e.kind, ExprKind::With { .. }))
}

/// The local and fields of a place that is moved out of.
fn moved_part(body: &TypedBody, expr: ExprId) -> Option<(LocalId, Path)> {
    match body.expr(expr).kind {
        ExprKind::Local(local) => Some((local, Vec::new())),
        ExprKind::Field { base, field } => {
            let (local, mut path) = moved_part(body, base)?;
            path.push(field);
            Some((local, path))
        }
        _ => None,
    }
}

impl Lowerer<'_, '_> {
    /// Finds what the body drops and moves, if it drops anything.
    pub(super) fn prepare_drops(&mut self) {
        let typed = self.typed();
        if !cleans(self.cx, &self.map, &typed.typed) {
            return;
        }
        let def = self.body_instance.0;
        let mut ignored = Vec::new();
        let params = &mote_types::generics_of(self.cx, def).params;
        let facts =
            mote_types::borrow::check(self.cx, &self.map, def, params, &typed.typed, &mut ignored);
        let mut parts: FxHashMap<LocalId, Vec<Path>> = FxHashMap::default();
        #[allow(clippy::disallowed_methods)] // sorted below
        let mut moved: Vec<ExprId> = facts.moves.iter().copied().collect();
        moved.sort_unstable();
        let moved = moved
            .into_iter()
            .filter_map(|e| moved_part(&typed.typed, e));
        let taken = typed.typed.exprs.iter().filter_map(|e| match &e.kind {
            ExprKind::Match {
                scrutinee, arms, ..
            } if arms.iter().any(|a| facts.taking.contains(&a.pat)) => {
                moved_part(&typed.typed, *scrutinee)
            }
            _ => None,
        });
        for (local, path) in moved.chain(taken) {
            let found = parts.entry(local).or_default();
            if !path.is_empty() && !found.contains(&path) {
                found.push(path);
            }
        }
        self.drops = Some(Box::new(Drops {
            facts,
            scopes: vec![Vec::new()],
            parts,
            matched: FxHashMap::default(),
            ..Drops::default()
        }));
    }

    /// Whether the body moves any of `locals` away.
    pub(super) fn moves_out_of(&self, locals: &[LocalId]) -> bool {
        let Some(drops) = &self.drops else {
            return false;
        };
        let params = &mote_types::generics_of(self.cx, self.body_instance.0).params;
        #[allow(clippy::disallowed_methods)] // only asks whether one is there
        let mut moved = drops.facts.moves.iter();
        moved.any(|&expr| {
            moved_part(&self.body.typed, expr).is_some_and(|(local, _)| {
                let ty = self.body.typed.local(local).ty;
                locals.contains(&local) && is_move_only(self.cx, &self.map, params, ty)
            })
        })
    }

    pub(crate) fn droppable(&mut self, ty: Ty) -> bool {
        self.drops.is_some() && needs_drop(self.cx, &self.map, ty)
    }

    pub(super) fn mark(&self) -> Mark {
        match &self.drops {
            Some(drops) => Mark {
                scopes: drops.scopes.len(),
                temps: drops.temps.len(),
            },
            None => Mark {
                scopes: 0,
                temps: 0,
            },
        }
    }

    pub(super) fn open_scope(&mut self) {
        if let Some(drops) = &mut self.drops {
            drops.scopes.push(Vec::new());
        }
    }

    /// Leaves the innermost scope, running its cleanup if control gets here.
    pub(super) fn close_scope(&mut self) {
        let depth = self.mark().scopes;
        if depth == 0 {
            return;
        }
        self.clean_scopes(depth - 1);
        if let Some(drops) = &mut self.drops {
            drops.scopes.pop();
        }
    }

    /// Runs the cleanup of the scopes from `depth` on, the innermost first.
    pub(super) fn clean_scopes(&mut self, depth: usize) {
        let Some(drops) = &self.drops else {
            return;
        };
        let due: Vec<Cleanup> = drops.scopes[depth..]
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev().cloned())
            .collect();
        for cleanup in due {
            if self.b.current().is_none() {
                return;
            }
            match cleanup {
                Cleanup::Local(local) => self.drop_local(local),
                Cleanup::Part(address, ty, cell) => {
                    self.guarded(cell, |this| this.drop_at(Some(address), ty, None, &[]));
                    if let Some(cell) = cell {
                        self.mark_cell(cell, false);
                    }
                }
                Cleanup::Close(call) => {
                    // A call of a `close` that returns cannot diverge.
                    let _ = self.lower_expr(call);
                }
            }
        }
    }

    /// Runs the drops of the temporaries from `from` on, the last first.
    pub(super) fn drop_temps(&mut self, from: usize) {
        let Some(drops) = &self.drops else {
            return;
        };
        let due: Vec<(Option<ValueId>, Ty, Vec<Path>)> = drops.temps[from..]
            .iter()
            .rev()
            .map(|t| (t.slot, t.ty, t.skip.clone()))
            .collect();
        for (slot, ty, skip) in due {
            if self.b.current().is_none() {
                return;
            }
            self.drop_at(slot, ty, None, &skip);
        }
    }

    /// Forgets the temporaries from `from` on.
    pub(super) fn end_temps(&mut self, from: usize) {
        if let Some(drops) = &mut self.drops {
            drops.temps.truncate(from);
        }
    }

    /// Records the value of `id` as owned by nothing yet.
    pub(super) fn made(&mut self, id: ExprId, value: Val) {
        if self.drops.is_none() || self.in_default {
            return;
        }
        let ty = self.ty_of(id);
        if !self.droppable(ty) {
            return;
        }
        let typed = self.typed();
        let moved = self
            .drops
            .as_ref()
            .is_some_and(|d| d.facts.moves.contains(&id));
        let fresh = match typed.typed.expr(id).kind {
            ExprKind::Construct { .. }
            | ExprKind::Call { .. }
            | ExprKind::CallValue { .. }
            | ExprKind::Array { .. }
            | ExprKind::Repeat { .. }
            | ExprKind::Block { .. }
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Loop { .. }
            | ExprKind::With { .. }
            | ExprKind::Closure { .. }
            | ExprKind::FnValue(_)
            | ExprKind::Dyn(_)
            | ExprKind::Const(_) => true,
            ExprKind::Comptime { .. } => self.refs.is_none(),
            _ => false,
        };
        let copied = !fresh
            && !moved
            && self
                .drops
                .as_ref()
                .is_some_and(|d| d.facts.copies.contains(&id));
        if !fresh && !moved && !copied {
            return;
        }
        if moved {
            match moved_part(&typed.typed, id) {
                Some((local, path)) => self.set_flag(local, &path, false),
                // A field of a temporary leaves the rest of it behind.
                None => self.take_field(id),
            }
        }
        let slot = value.map(|value| {
            let slot = self.new_slot(ty);
            self.store_to(slot, ty, value);
            slot
        });
        if copied {
            self.retain_at(slot, ty);
        }
        if let Some(drops) = &mut self.drops {
            drops.temps.push(Temp {
                expr: id,
                slot,
                ty,
                skip: Vec::new(),
            });
        }
    }

    fn take_field(&mut self, id: ExprId) {
        let mut at = id;
        let mut path = Vec::new();
        let typed = self.typed();
        while let ExprKind::Field { base, field } = typed.typed.expr(at).kind {
            path.insert(0, field);
            at = base;
        }
        if let Some(drops) = &mut self.drops
            && let Some(temp) = drops.temps.iter_mut().rev().find(|t| t.expr == at)
        {
            temp.skip.push(path);
        }
    }

    /// The value of `id` has an owner now.
    pub(super) fn take(&mut self, id: ExprId) {
        if let Some(drops) = &mut self.drops
            && let Some(at) = drops.temps.iter().rposition(|t| t.expr == id)
        {
            drops.temps.remove(at);
        }
    }

    /// Where the temporary value of `id` is kept.
    pub(super) fn temp_slot(&self, id: ExprId) -> Option<ValueId> {
        let drops = self.drops.as_ref()?;
        drops.temps.iter().rev().find(|t| t.expr == id)?.slot
    }

    fn cell(&self, local: LocalId, path: &[u32]) -> Option<u32> {
        let cells = &self.drops.as_ref()?.cells;
        cells.get(&(local, path.to_vec())).copied()
    }

    fn new_cell(&mut self) -> u32 {
        let Some(drops) = &mut self.drops else {
            mote_base::ice!("a cell in a body that drops nothing");
        };
        drops.made_cells += 1;
        drops.made_cells - 1
    }

    fn mark_cell(&mut self, cell: u32, owned: bool) {
        self.b.emit(Op::Own { cell, owned }, &[], None);
    }

    /// Runs `drop` for what it drops only where `cell` holds its value.
    fn guarded(&mut self, cell: Option<u32>, drop: impl FnOnce(&mut Self)) {
        let before = self.drops.as_ref().map_or(0, |d| d.guards.len());
        if let Some(drops) = &mut self.drops {
            drops.guards.extend(cell);
        }
        drop(self);
        if let Some(drops) = &mut self.drops {
            drops.guards.truncate(before);
        }
    }

    /// The cells of a local whose path `wanted` accepts, in the order of
    /// their paths.
    fn mark_cells(&mut self, local: LocalId, owned: bool, wanted: impl Fn(&[u32]) -> bool) {
        let Some(drops) = &self.drops else {
            return;
        };
        #[allow(clippy::disallowed_methods)] // sorted below
        let mut found: Vec<(Path, u32)> = drops
            .cells
            .iter()
            .filter(|((l, p), _)| *l == local && wanted(p))
            .map(|((_, p), &cell)| (p.clone(), cell))
            .collect();
        found.sort_unstable();
        for (_, cell) in found {
            self.mark_cell(cell, owned);
        }
    }

    /// Gives the part at `path` and the parts inside it their value, or says
    /// that the part at `path` has gone.
    pub(super) fn set_flag(&mut self, local: LocalId, path: &[u32], set: bool) {
        self.mark_cells(local, set, |p| {
            if set { p.starts_with(path) } else { p == path }
        });
    }

    /// Gives a local that now has its value, or none yet, to the innermost
    /// scope, which drops it.
    pub(super) fn own(&mut self, local: LocalId, has_value: bool) {
        let ty = self.body.typed.local(local).ty;
        if !self.droppable(ty) {
            return;
        }
        let Some(drops) = &self.drops else {
            return;
        };
        let mut paths = vec![Path::new()];
        paths.extend(drops.parts.get(&local).into_iter().flatten().cloned());
        for path in paths {
            let known = self.cell(local, &path);
            let cell = known.unwrap_or_else(|| self.new_cell());
            self.mark_cell(cell, has_value);
            if let Some(drops) = &mut self.drops {
                drops.cells.insert((local, path), cell);
            }
        }
        if let Some(scope) = self.drops.as_mut().and_then(|d| d.scopes.last_mut()) {
            scope.push(Cleanup::Local(local));
        }
    }

    /// Drops what statement `at` of the block `id` used last, where no program
    /// can tell when it is dropped.
    pub(super) fn release(&mut self, id: ExprId, at: usize) {
        let Some(drops) = &self.drops else {
            return;
        };
        let found = drops.facts.released.get(&id).into_iter().flatten();
        let due: Vec<LocalId> = found.filter(|r| r.0 == at).map(|r| r.1).collect();
        for local in due.into_iter().rev() {
            let ty = self.body.typed.local(local).ty;
            if self.b.current().is_some()
                && self.cell(local, &[]).is_some()
                && !observable_drop(self.cx, &self.map, ty)
            {
                self.drop_local(local);
            }
        }
    }

    /// Runs `call` where the innermost scope is left.
    pub(super) fn close_later(&mut self, call: ExprId) {
        if let Some(scope) = self.drops.as_mut().and_then(|d| d.scopes.last_mut()) {
            scope.push(Cleanup::Close(call));
        }
    }

    fn drop_local(&mut self, local: LocalId) {
        let ty = self.body.typed.local(local).ty;
        let address = self.local_slot(local);
        self.drop_at(address, ty, Some(local), &[]);
    }

    /// Drops the value of type `ty` at `address`. `local` says whose cells
    /// guard it, and `skip` which parts it no longer has.
    pub(super) fn drop_at(
        &mut self,
        address: Option<ValueId>,
        ty: Ty,
        local: Option<LocalId>,
        skip: &[Path],
    ) {
        self.drop_part(address, ty, local, &mut Vec::new(), skip);
    }

    /// [`Self::drop_at`] of the part of an owner at `path`. The owner no
    /// longer has that part, or any inside it.
    pub(super) fn drop_part(
        &mut self,
        address: Option<ValueId>,
        ty: Ty,
        local: Option<LocalId>,
        path: &mut Path,
        skip: &[Path],
    ) {
        self.drop_walk(address, ty, local, path, skip);
        if let Some(local) = local {
            self.mark_cells(local, false, |p| p.starts_with(path));
        }
    }

    fn drop_walk(
        &mut self,
        address: Option<ValueId>,
        ty: Ty,
        local: Option<LocalId>,
        path: &mut Path,
        skip: &[Path],
    ) {
        if !needs_drop(self.cx, &self.map, ty) || skip.contains(path) {
            return;
        }
        let cell = local.and_then(|local| self.cell(local, path));
        self.guarded(cell, |this| {
            this.call_drop(address, ty);
            this.drop_held(address, ty, local, path, skip);
        });
    }

    /// Goes on only where the number in `slot` compares to `value` as `pred`
    /// says, and gives the block where that ends.
    fn only_if(&mut self, slot: ValueId, ty: Type, value: u128, pred: IntPred) -> BlockId {
        let held = self.b.emit1(
            Op::Load {
                ptr: slot,
                align: 1,
            },
            ty,
            None,
        );
        let value = self.b.iconst(ty, value);
        let cond = self.b.icmp(pred, held, value);
        let run = self.b.create_block();
        let done = self.b.create_block();
        self.b.cond_br(cond, run, done);
        self.b.seal(run);
        self.b.switch_to(run);
        done
    }

    /// Comes back from [`Self::only_if`].
    fn join(&mut self, done: Option<BlockId>) {
        if let Some(done) = done {
            self.b.br(done, &[]);
            self.b.seal(done);
            self.b.switch_to(done);
        }
    }

    /// Gives the value of type `ty` at `address` references of its own.
    pub(super) fn retain_at(&mut self, address: Option<ValueId>, ty: Ty) {
        let was = std::mem::replace(&mut self.retaining, true);
        self.drop_walk(address, ty, None, &mut Vec::new(), &[]);
        self.retaining = was;
    }

    /// Whether class objects and arenas are registered.
    pub(super) fn tracks_leaks(&self) -> bool {
        self.refs.is_none() && build_config(self.cx).tracks_leaks()
    }

    /// Calls a function of `std`, giving its result when it has one.
    pub(super) fn call_runtime(
        &mut self,
        module: &str,
        name: &str,
        types: &[Ty],
        args: Vec<ValueId>,
    ) -> Option<ValueId> {
        let Some(function) = self.map.std_item(module, name) else {
            mote_base::ice!("`std.{module}` has no `{name}`");
        };
        let signature = item_signature(self.cx, function);
        let SigKind::Fn(sig) = &signature.kind else {
            mote_base::ice!("`{name}` is not a function");
        };
        let types = TyList::new(types);
        let sig = concrete(self.cx, sig.substitute(types.as_slice()));
        let ret = self.value_type(sig.ret);
        let ir_sig = self.ir_signature(&sig);
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, function, types);
        self.refer(name.clone(), Ref::Function((function, types)));
        let callee = Callee::Direct(CalleeRef {
            name,
            sig: ir_sig,
            suspends: false,
        });
        let op = Op::Call { callee, args };
        match ret {
            Some(ret) => Some(self.b.emit1(op, ret, None)),
            None => {
                self.b.emit(op, &[], None);
                None
            }
        }
    }

    /// States the references of the value of type `ty` at `address`.
    pub(super) fn trace_at(&mut self, address: Option<ValueId>, ty: Ty) {
        let was = std::mem::replace(&mut self.tracing, true);
        self.drop_walk(address, ty, None, &mut Vec::new(), &[]);
        self.tracing = was;
    }

    /// What a trace does at a counted value: names the object of a class, or
    /// goes into a buffer.
    fn call_trace(&mut self, address: Option<ValueId>, ty: Ty) {
        // The data word of a `dyn` value refers to an object. Only that of a
        // class is registered, so the others state nothing.
        if let (Some(address), Ty::Dyn(..)) = (address, ty) {
            let word = u128::from(self.types.spec().pointer_width / 8);
            let data = self.offset_address(address, word);
            if let Some(object) = self.load_from(data, Ty::Int(IntTy::USize)) {
                self.call_runtime("rt.leaks", "edge", &[], vec![object]);
            }
            return;
        }
        let (Some(address), Ty::Adt(def, args)) = (address, ty) else {
            return;
        };
        let held = args.as_slice().first().copied();
        let (module, name, types) = if self.map.is_class(def) {
            ("rt.leaks", "edge", None)
        } else if is_box(&self.map, def) {
            ("mem", "box_trace", held)
        } else if is_list(&self.map, def) {
            ("list", "list_trace", held)
        } else {
            return;
        };
        let Some(object) = self.load_from(address, Ty::Int(IntTy::USize)) else {
            return;
        };
        let types: Vec<Ty> = types.into_iter().collect();
        self.call_runtime(module, name, &types, vec![object]);
    }

    fn call_drop(&mut self, address: Option<ValueId>, ty: Ty) {
        if matches!(ty, Ty::Dyn(..)) && !self.tracing {
            let name = if self.retaining {
                "dyn_retain"
            } else {
                "dyn_release"
            };
            if let Some(function) = self.map.std_item("mem", name) {
                self.call_glue(address, (function, TyList::EMPTY));
            }
            return;
        }
        // A function value is a code address, then its object.
        let object = match ty {
            Ty::Fn(..) => Some(u128::from(self.types.spec().pointer_width / 8)),
            _ => callable::closure(ty).filter(|c| c.owning).map(|_| 0),
        };
        if let (Some(offset), Some(at)) = (object, address) {
            let name = if self.retaining {
                "closure_retain"
            } else {
                "closure_release"
            };
            if !self.tracing
                && let Some(function) = self.map.std_item("mem", name)
            {
                let at = self.offset_address(at, offset);
                self.call_glue(Some(at), (function, TyList::EMPTY));
            }
            return;
        }
        if self.tracing {
            self.call_trace(address, ty);
            return;
        }
        let found = if self.retaining {
            // A copy of a counted value adds the reference that its drop
            // releases.
            match ty {
                Ty::String => string_glue(&self.map, "string_retain"),
                Ty::Adt(def, args) => counted(&self.map, def)
                    .and_then(|g| Some((g.retain?, glue_args(&self.map, def, args, ty)))),
                _ => None,
            }
        } else {
            drop_method(self.cx, &self.map, ty)
        };
        if let Some(method) = found {
            self.call_glue(address, method);
        }
    }

    /// Calls a method that takes the value at `address` by `var`.
    fn call_glue(&mut self, address: Option<ValueId>, (method, args): Instance) {
        let signature = item_signature(self.cx, method);
        let SigKind::Fn(sig) = &signature.kind else {
            return;
        };
        let sig = concrete(self.cx, sig.substitute(args.as_slice()));
        let ir_sig = self.ir_signature(&sig);
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, method, args);
        self.refer(name.clone(), Ref::Function((method, args)));
        let address = address.unwrap_or_else(|| self.b.emit1(Op::Null, Type::Ptr, None));
        let glue = CalleeRef {
            name,
            sig: ir_sig,
            suspends: false,
        };
        if self.retaining {
            let op = Op::Retain { ptr: address, glue };
            self.b.emit(op, &[], None);
            return;
        }
        let cells = self.drops.as_ref().map(|d| d.guards.clone());
        let op = Op::DropValue {
            ptr: address,
            glue,
            cells: cells.unwrap_or_default(),
        };
        self.b.emit(op, &[], None);
    }

    fn drop_held(
        &mut self,
        address: Option<ValueId>,
        ty: Ty,
        local: Option<LocalId>,
        path: &mut Path,
        skip: &[Path],
    ) {
        if let Some((element, length)) = self.types.array(ty) {
            self.drop_elements(address, element, length);
            return;
        }
        // The fields of a class drop with the object, not with a reference.
        if matches!(ty, Ty::Adt(def, _) if self.map.is_class(def)) {
            return;
        }
        let Ty::Adt(def, args) = ty else {
            return;
        };
        let Some(sig) = adt_instance(self.cx, (def, args)) else {
            return;
        };
        let types: Vec<Vec<Ty>> = sig
            .variants
            .iter()
            .map(|v| {
                let fields = v.fields.iter();
                fields.map(|f| normalize_concrete(self.cx, f.ty)).collect()
            })
            .collect();
        if !sig.is_enum {
            for (field, &inner) in types.first().into_iter().flatten().enumerate() {
                let at = self.part_address(address, ty, 0, field as u32);
                path.push(field as u32);
                mote_base::stack_guard(|| self.drop_walk(at, inner, local, path, skip));
                path.pop();
            }
            return;
        }
        let Some(address) = address else {
            return;
        };
        let done = self.b.create_block();
        for (variant, fields) in types.iter().enumerate() {
            if !fields.iter().any(|&t| needs_drop(self.cx, &self.map, t)) {
                continue;
            }
            let Some(value) = self.load_from(address, ty) else {
                break;
            };
            let tag = self.b.emit1(Op::TagOf(value), Type::I32, None);
            let want = self.b.iconst(Type::I32, variant as u128);
            let cond = self.b.icmp(IntPred::Eq, tag, want);
            let run = self.b.create_block();
            let next = self.b.create_block();
            self.b.cond_br(cond, run, next);
            self.b.seal(run);
            self.b.switch_to(run);
            for (field, &inner) in fields.iter().enumerate() {
                let at = self.part_address(Some(address), ty, variant as u32, field as u32);
                mote_base::stack_guard(|| self.drop_at(at, inner, None, &[]));
            }
            self.b.br(done, &[]);
            self.b.seal(next);
            self.b.switch_to(next);
        }
        self.b.br(done, &[]);
        self.b.seal(done);
        self.b.switch_to(done);
    }

    /// A new object of the class with the values of its fields, as a reference.
    pub(super) fn class_make(&mut self, class: Ty, values: &[Val]) -> Val {
        let Some(function) = self.map.std_item("mem", "class_new") else {
            mote_base::ice!("`std.mem` has no `class_new`");
        };
        let signature = item_signature(self.cx, function);
        let SigKind::Fn(sig) = &signature.kind else {
            mote_base::ice!("`class_new` is not a function");
        };
        let args = TyList::new(&[class]);
        let sig = concrete(self.cx, sig.substitute(args.as_slice()));
        let ir_sig = self.ir_signature(&sig);
        let map = self.map.clone();
        let name = instance_name(self.cx, &map, function, args);
        self.refer(name.clone(), Ref::Function((function, args)));
        let callee = Callee::Direct(CalleeRef {
            name,
            sig: ir_sig,
            suspends: false,
        });
        let op = Op::Call {
            callee,
            args: Vec::new(),
        };
        let address = self.address_type();
        let object = self.b.emit1(op, address, None);
        let slot = self.new_slot(Ty::Int(IntTy::USize));
        self.store_to(slot, Ty::Int(IntTy::USize), object);
        let reference = self.load_from(slot, class)?;
        let Ty::Adt(def, type_args) = class else {
            mote_base::ice!("{class:?} is not a class");
        };
        let sig = adt_instance(self.cx, (def, type_args))?;
        let fields = sig.variants.iter().flat_map(|v| &v.fields);
        let fields: Vec<Ty> = fields.map(|f| normalize_concrete(self.cx, f.ty)).collect();
        for (field, (&value, inner)) in values.iter().zip(fields).enumerate() {
            if let Some(value) = value
                && let Some(at) = self.class_field(class, reference, field as u32)
            {
                self.store_at(at, inner, value, true);
            }
        }
        Some(reference)
    }

    /// The body of `class_drop`: the `drop` of the program, then the fields.
    pub(super) fn class_drop(&mut self, class: Ty, object: ValueId) {
        let slot = self.new_slot(Ty::Int(IntTy::USize));
        self.store_to(slot, Ty::Int(IntTy::USize), object);
        if let Some(method) = own_drop(self.cx, &self.map, class) {
            self.call_glue(Some(slot), method);
        }
        let Ty::Adt(def, args) = class else {
            mote_base::ice!("the drop of {class:?} is not that of a class");
        };
        let Some(sig) = adt_instance(self.cx, (def, args)) else {
            return;
        };
        // The class value in the slot is the address of the object.
        let Some(reference) = self.load_from(slot, class) else {
            mote_base::ice!("a class value without bytes");
        };
        let fields = sig.variants.iter().flat_map(|v| &v.fields);
        let fields: Vec<Ty> = fields.map(|f| normalize_concrete(self.cx, f.ty)).collect();
        for (field, inner) in fields.into_iter().enumerate() {
            let Some(at) = self.class_field(class, reference, field as u32) else {
                continue;
            };
            self.drop_at(Some(at), inner, None, &[]);
        }
    }

    /// A `USize` as an address.
    pub(super) fn pointer_of(&mut self, number: ValueId) -> ValueId {
        let width = Ty::Int(IntTy::USize);
        let slot = self.new_slot(width);
        self.store_to(slot, width, number);
        let load = Op::Load {
            ptr: slot,
            align: 1,
        };
        self.b.emit1(load, Type::Ptr, None)
    }

    /// Registers the object `made` of a class, with where it was made.
    pub(super) fn note_object(&mut self, class: Ty, made: Val, span: Span) -> Result<(), Diverged> {
        let Some(reference) = made else {
            return Ok(());
        };
        let width = Ty::Int(IntTy::USize);
        let slot = self.new_slot(width);
        self.store_to(slot, class, reference);
        let Some(object) = self.load_from(slot, width) else {
            return Ok(());
        };
        let at = self.offset + span.lo();
        let position = source_position(self.cx, FileId::from_u32(self.file), at);
        let site = format!("{}:{}:{}", position.file, position.line, position.column);
        let site = ConstValue::Str(site.into());
        let site = self.materialize(&site, Ty::StrSlice, span)?;
        let name = match class {
            Ty::Adt(def, _) => self.map.def(def).map_or("", |d| d.name.as_str()),
            _ => "",
        };
        let name = ConstValue::Str(name.into());
        let name = self.materialize(&name, Ty::StrSlice, span)?;
        let mut args = vec![object];
        args.extend(name);
        args.extend(site);
        self.call_runtime("mem", "note_object", &[class], args);
        Ok(())
    }

    /// The body of `class_trace`: the references of each field of the object,
    /// after the name of the field.
    pub(super) fn class_trace(&mut self, class: Ty, object: ValueId) {
        let Ty::Adt(def, args) = class else {
            mote_base::ice!("the trace of {class:?} is not that of a class");
        };
        let Some(sig) = adt_instance(self.cx, (def, args)) else {
            return;
        };
        let slot = self.new_slot(Ty::Int(IntTy::USize));
        self.store_to(slot, Ty::Int(IntTy::USize), object);
        let Some(reference) = self.load_from(slot, class) else {
            mote_base::ice!("a class value without bytes");
        };
        let owner = self
            .map
            .def(def)
            .map_or("", |d| d.name.as_str())
            .to_string();
        let fields = sig.variants.iter().flat_map(|v| &v.fields);
        let fields: Vec<(String, Ty)> = fields
            .map(|f| {
                let label = format!("{owner}.{}", f.name.as_str());
                (label, normalize_concrete(self.cx, f.ty))
            })
            .collect();
        let at = self.body.typed.expr(self.body.typed.root).span;
        for (field, (label, inner)) in fields.into_iter().enumerate() {
            if !needs_drop(self.cx, &self.map, inner) {
                continue;
            }
            let Some(address) = self.class_field(class, reference, field as u32) else {
                continue;
            };
            let label = ConstValue::Str(label.into());
            let Ok(label) = self.materialize(&label, Ty::StrSlice, at) else {
                return;
            };
            self.call_runtime("rt.leaks", "label", &[], label.into_iter().collect());
            self.trace_at(Some(address), inner);
        }
    }

    /// The address of a field of the object that `reference` names; `None` for
    /// one that takes no bytes.
    pub(super) fn class_field(
        &mut self,
        class: Ty,
        reference: ValueId,
        field: u32,
    ) -> Option<ValueId> {
        let (agg, start) = self.types.payload(&mut self.b.f, class);
        let agg = agg?;
        if self.b.f.agg(agg).variants[0].fields[field as usize].kind == FieldKind::Zst {
            return None;
        }
        let offset = self.pointer_offset(start);
        let fields = self.b.emit1(
            Op::PtrAdd {
                ptr: reference,
                offset,
                inbounds: true,
            },
            Type::Ptr,
            None,
        );
        let op = Op::FieldAddr {
            agg,
            ptr: fields,
            variant: 0,
            field,
        };
        Some(self.b.emit1(op, Type::Ptr, None))
    }

    /// The elements drop in index order.
    fn drop_elements(&mut self, address: Option<ValueId>, element: Ty, length: u64) {
        if length == 0 {
            return;
        }
        let counter = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(counter, zero);
        let header = self.b.create_block();
        let exit = self.b.create_block();
        self.b.br(header, &[]);
        self.b.switch_to(header);
        let at = self.b.use_var(counter);
        let inner = address.map(|address| self.element_address(address, element, at));
        self.drop_at(inner, element, None, &[]);
        let at = self.b.use_var(counter);
        let one = self.b.iconst(Type::I64, 1);
        let next = self
            .b
            .emit1(Op::Binary(BinOp::Add, at, one), Type::I64, None);
        self.b.def_var(counter, next);
        let end = self.b.iconst(Type::I64, u128::from(length));
        let more = self.b.icmp(IntPred::Ult, next, end);
        self.b.cond_br(more, header, exit);
        self.b.seal(header);
        self.b.seal(exit);
        self.b.switch_to(exit);
    }

    /// The bindings of a pattern that matched `value` own what they name.
    pub(super) fn own_bindings(&mut self, pat: PatId, value: Option<(ExprId, Val)>) {
        let Some(drops) = &self.drops else {
            return;
        };
        let typed = self.typed();
        let mut bound = Vec::new();
        bindings_of(&typed.typed, pat, &mut bound);
        bound.retain(|l| !drops.facts.borrowed.contains(l));
        let takes = bound
            .iter()
            .any(|&l| needs_drop(self.cx, &self.map, typed.typed.local(l).ty));
        if !takes {
            return;
        }
        if let Some((from, value)) = value {
            match moved_part(&typed.typed, from) {
                Some((local, path)) => {
                    if !drops.facts.taking.contains(&pat) {
                        self.copy_bindings(&bound);
                        return;
                    }
                    self.set_flag(local, &path, false);
                }
                // The value stays where it was read, as an element does.
                None if self.temp_slot(from).is_none() && self.is_place(from) => {
                    self.copy_bindings(&bound);
                    return;
                }
                None => self.take(from),
            }
            let ty = typed.typed.expr(from).ty;
            let address = value.map(|value| {
                let slot = self.new_slot(ty);
                self.store_to(slot, ty, value);
                slot
            });
            let kept = self.kept();
            self.leftovers(pat, address, ty, &mut Vec::new());
            // A scope is left from its end, and the parts of a value are
            // dropped in the order of its fields.
            if let Some(scope) = self.drops.as_mut().and_then(|d| d.scopes.last_mut()) {
                scope[kept..].reverse();
            }
        }
        for local in bound {
            self.own(local, true);
        }
    }

    /// Makes owners of the bindings that hold copies of what a place keeps.
    fn copy_bindings(&mut self, bound: &[LocalId]) {
        let params = &mote_types::generics_of(self.cx, self.body_instance.0).params;
        for &local in bound {
            let ty = self.body.typed.local(local).ty;
            if !needs_drop(self.cx, &self.map, ty) || is_move_only(self.cx, &self.map, params, ty) {
                continue;
            }
            let address = self.local_slot(local);
            self.retain_at(address, ty);
            self.own(local, true);
        }
    }

    /// How many cleanups the innermost scope has.
    fn kept(&self) -> usize {
        let scope = self.drops.as_ref().and_then(|d| d.scopes.last());
        scope.map_or(0, Vec::len)
    }

    /// Keeps for the end of the scope what a taking pattern does not name.
    fn leftovers(
        &mut self,
        pat: PatId,
        address: Option<ValueId>,
        ty: Ty,
        when: &mut Vec<(ValueId, usize)>,
    ) {
        if !needs_drop(self.cx, &self.map, ty) {
            return;
        }
        let typed = self.typed();
        match &typed.typed.pat(pat).kind {
            PatKind::Binding { .. } => {}
            PatKind::Variant {
                variant, fields, ..
            } => {
                for (field, &inner) in fields.iter().enumerate() {
                    let at = self.part_address(address, ty, *variant, field as u32);
                    let ty = typed.typed.pat(inner).ty;
                    mote_base::stack_guard(|| self.leftovers(inner, at, ty, when));
                }
            }
            PatKind::Array {
                prefix,
                rest,
                suffix,
                ..
            } => {
                let Some((element, length)) = self.types.array(ty) else {
                    return;
                };
                let after = length.saturating_sub(suffix.len() as u64);
                for index in 0..length {
                    let number = self.b.iconst(Type::I64, u128::from(index));
                    let at = address.map(|a| self.element_address(a, element, number));
                    let inner = if index >= after && *rest {
                        suffix.get((index - after) as usize)
                    } else {
                        prefix.get(index as usize)
                    };
                    match inner {
                        Some(&inner) => self.leftovers(inner, at, element, when),
                        None => self.keep(at, element, when),
                    }
                }
            }
            PatKind::Or(alternatives) => {
                let chosen = self.drops.as_ref().and_then(|d| d.matched.get(&pat));
                let Some(&chosen) = chosen else {
                    return;
                };
                for (index, &alternative) in alternatives.iter().enumerate() {
                    when.push((chosen, index));
                    mote_base::stack_guard(|| self.leftovers(alternative, address, ty, when));
                    when.pop();
                }
            }
            _ => self.keep(address, ty, when),
        }
    }

    /// Whether a taking pattern names every part that is dropped.
    fn leaves_nothing(&self, pat: PatId, ty: Ty) -> bool {
        if !needs_drop(self.cx, &self.map, ty) {
            return true;
        }
        let typed = self.typed();
        let named = |pat: &PatId| {
            mote_base::stack_guard(|| self.leaves_nothing(*pat, typed.typed.pat(*pat).ty))
        };
        match &typed.typed.pat(pat).kind {
            PatKind::Binding { .. } => true,
            PatKind::Variant { fields, .. } => fields.iter().all(named),
            PatKind::Or(alternatives) => alternatives.iter().all(named),
            _ => false,
        }
    }

    /// The body of `mem.replace`: the old value goes to the caller, undropped.
    pub(super) fn replace(&mut self, declared: &[(mote_types::sig::Convention, Ty)]) {
        let typed = self.typed();
        let &[dest, value] = typed.typed.params.as_slice() else {
            mote_base::ice!("`mem.replace` takes two parameters");
        };
        let ty = declared[1].1;
        let old = self.read_local(dest);
        let new = self.read_local(value);
        self.write_local(dest, new);
        // The parameter's value has moved on.
        self.set_flag(value, &[], false);
        self.clean_scopes(0);
        if self.value_type(ty).is_some() {
            self.b.emit(Op::Ret(old.into_iter().collect()), &[], None);
        } else {
            self.b.emit(Op::Ret(Vec::new()), &[], None);
        }
    }

    /// The address of a field of the value at `address`.
    fn part_address(
        &mut self,
        address: Option<ValueId>,
        ty: Ty,
        variant: u32,
        field: u32,
    ) -> Option<ValueId> {
        self.field_address(ty, address?, variant, field)
    }

    /// The address of a local that drops.
    fn local_slot(&mut self, local: LocalId) -> Option<ValueId> {
        match self.locals[local as usize] {
            Storage::Slot(address) | Storage::Indirect(address) => Some(address),
            Storage::Ref(var) => Some(self.b.use_var(var)),
            Storage::Zst => None,
            Storage::Var(_) => mote_base::ice!("a local that drops lives in a register"),
        }
    }

    /// Records a value that no expression owns, such as a default.
    pub(super) fn own_temp(&mut self, ty: Ty, value: Val) {
        if !self.droppable(ty) {
            return;
        }
        let slot = value.map(|value| {
            let slot = self.new_slot(ty);
            self.store_to(slot, ty, value);
            slot
        });
        if let Some(drops) = &mut self.drops {
            drops.temps.push(Temp {
                expr: ExprId::MAX,
                slot,
                ty,
                skip: Vec::new(),
            });
        }
    }

    /// The temporaries from `from` on, to put back after an arm.
    pub(super) fn save_temps(&self, from: usize) -> Vec<Temp> {
        let found = self.drops.as_ref().map(|d| &d.temps[from..]);
        found.unwrap_or_default().to_vec()
    }

    pub(super) fn restore_temps(&mut self, from: usize, saved: Vec<Temp>) {
        if let Some(drops) = &mut self.drops {
            drops.temps.truncate(from);
            drops.temps.extend(saved);
        }
    }

    /// Forgets the scopes opened since `mark`.
    pub(super) fn end_scopes(&mut self, mark: Mark) {
        if let Some(drops) = &mut self.drops {
            drops.scopes.truncate(mark.scopes);
        }
    }

    /// The part at `path` of the temporary `id` went to something else.
    pub(super) fn skip_part(&mut self, id: ExprId, path: Path) {
        if let Some(drops) = &mut self.drops
            && let Some(temp) = drops.temps.iter_mut().rev().find(|t| t.expr == id)
        {
            temp.skip.push(path);
        }
    }

    /// A block that cleans what was made since `mark` and goes to `to`.
    pub(super) fn leaving(&mut self, mark: Mark, to: BlockId) -> BlockId {
        let Some(drops) = &self.drops else {
            return to;
        };
        let nothing = drops.temps.len() == mark.temps
            && drops.scopes[mark.scopes..].iter().all(Vec::is_empty);
        let Some(saved) = self.b.current() else {
            return to;
        };
        if nothing {
            return to;
        }
        let block = self.b.create_block();
        self.b.switch_to(block);
        self.drop_temps(mark.temps);
        self.clean_scopes(mark.scopes);
        self.b.br(to, &[]);
        self.b.seal(block);
        self.b.switch_to(saved);
        block
    }

    /// The local and fields that a place names, if it has no elements.
    pub(super) fn moved_part_of(&self, place: ExprId) -> Option<(LocalId, Path)> {
        moved_part(&self.body.typed, place)
    }

    /// `with`: each binding is closed and dropped where the block is left.
    pub(super) fn with_expr(&mut self, bindings: &[WithBinding], body: ExprId) -> Lowered {
        let mark = self.mark();
        self.open_scope();
        for binding in bindings {
            let value = self.lower_expr(binding.init)?;
            self.take(binding.init);
            self.write_local(binding.local, value);
            self.own(binding.local, true);
            self.close_later(binding.close);
        }
        let result = self.lower_expr(body);
        let result = result.inspect(|_| {
            self.take(body);
            self.close_scope();
        });
        self.end_scopes(mark);
        result
    }

    fn keep(&mut self, address: Option<ValueId>, ty: Ty, when: &[(ValueId, usize)]) {
        let address = address.unwrap_or_else(|| self.b.emit1(Op::Null, Type::Ptr, None));
        let cell = (!when.is_empty()).then(|| {
            let cell = self.new_cell();
            self.mark_cell(cell, false);
            let ends: Vec<BlockId> = when
                .iter()
                .map(|&(chosen, index)| self.only_if(chosen, Type::I32, index as u128, IntPred::Eq))
                .collect();
            self.mark_cell(cell, true);
            for &done in ends.iter().rev() {
                self.join(Some(done));
            }
            cell
        });
        if let Some(scope) = self.drops.as_mut().and_then(|d| d.scopes.last_mut()) {
            scope.push(Cleanup::Part(address, ty, cell));
        }
    }

    /// Says that alternative `index` of the `|` pattern `pat` matched, where
    /// taking the value leaves a part that is dropped.
    pub(super) fn chose(&mut self, pat: PatId, index: usize) {
        let ty = self.typed().typed.pat(pat).ty;
        if self.drops.is_none() || self.leaves_nothing(pat, ty) {
            return;
        }
        let known = self
            .drops
            .as_ref()
            .and_then(|d| d.matched.get(&pat).copied());
        let slot = known.unwrap_or_else(|| self.new_slot(Ty::Int(IntTy::I32)));
        let value = self.b.iconst(Type::I32, index as u128);
        let store = Op::Store {
            value,
            ptr: slot,
            align: 4,
        };
        self.b.emit(store, &[], None);
        if let Some(drops) = &mut self.drops {
            drops.matched.insert(pat, slot);
        }
    }
}

fn bindings_of(body: &TypedBody, pat: PatId, found: &mut Vec<LocalId>) {
    match &body.pat(pat).kind {
        PatKind::Binding { local, sub } => {
            found.push(*local);
            for &sub in sub.iter() {
                bindings_of(body, sub, found);
            }
        }
        PatKind::Variant { fields, .. } => {
            for &field in fields {
                bindings_of(body, field, found);
            }
        }
        PatKind::Array {
            prefix,
            named,
            suffix,
            ..
        } => {
            for &element in prefix.iter().chain(named.iter()).chain(suffix) {
                bindings_of(body, element, found);
            }
        }
        PatKind::Deref(inner) => bindings_of(body, *inner, found),
        PatKind::Or(alternatives) => {
            if let Some(&first) = alternatives.first() {
                bindings_of(body, first, found);
            }
        }
        _ => {}
    }
}
