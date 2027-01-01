//! What the `main` of a program may return.

use mote_base::intern;
use mote_db::Cx;

use crate::config::build_config;
use crate::defs::{DefMap, def_map};
use crate::sig::{SigKind, declaration, item_signature};
use crate::solve::holds;
use crate::traits::Predicate;
use crate::ty::{DefId, DefKind, Ty};
use crate::when;

/// What a program does with what `main` gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MainForm {
    /// `fn main()`.
    Unit,
    /// `fn main() -> Result<Null, E>`: `finish` reports an `Err` of `error`.
    Reports { finish: DefId, error: Ty },
    /// Parameters, or a return type a program cannot end with.
    Invalid,
}

/// The function named `main` in the root module.
pub fn main_function(map: &DefMap) -> Option<DefId> {
    let name = intern("main");
    let found = map.defs.iter().find(|d| {
        d.kind == DefKind::Function && d.module == 0 && d.owner.is_none() && d.name == name
    });
    found.map(|d| d.def)
}

/// The functions declared `@test`, in module order and then source order.
pub fn test_functions(cx: &Cx<'_>) -> Vec<DefId> {
    let map = def_map(cx, ());
    let functions = map.defs.iter().filter(|d| d.kind == DefKind::Function);
    functions
        .filter(|d| !map.is_std(d.module))
        .filter(|d| declaration(cx, &map, d.def).is_some_and(|(_, node)| when::is_test(&node)))
        .map(|d| d.def)
        .collect()
}

/// The function that reports the blocks a checked program did not free.
pub fn leak_report(cx: &Cx<'_>) -> Option<DefId> {
    let config = build_config(cx);
    if !config.checks_unsafe() && !config.tracks_leaks() {
        return None;
    }
    def_map(cx, ()).std_item("rt.alloc", "report_leaks")
}

/// The form of `main`, which has no type parameters.
pub fn main_form(cx: &Cx<'_>, main: DefId) -> MainForm {
    let map = def_map(cx, ());
    let signature = item_signature(cx, main);
    let SigKind::Fn(sig) = &signature.kind else {
        return MainForm::Invalid;
    };
    if !sig.params.is_empty() {
        return MainForm::Invalid;
    }
    match sig.ret {
        Ty::Null | Ty::Error => MainForm::Unit,
        Ty::Adt(def, args) if map.std_item("result", "Result") == Some(def) => {
            let [Ty::Null, error] = *args.as_slice() else {
                return MainForm::Invalid;
            };
            let (Some(trait_), Some(finish)) = (
                map.std_item("error", "Error"),
                map.std_item("fmt", "finish"),
            ) else {
                return MainForm::Invalid;
            };
            if holds(cx, &[], &Predicate::new(trait_, &[error])) {
                MainForm::Reports { finish, error }
            } else {
                MainForm::Invalid
            }
        }
        _ => MainForm::Invalid,
    }
}
