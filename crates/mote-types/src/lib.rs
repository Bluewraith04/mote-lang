//! Names and types: the module tree, imports and visibility, the signatures
//! of declarations and the checking of function bodies.
//!
//! The driver sets the sources with [`set_package`] and collects what is
//! wrong with them through [`check`].

pub mod body;
pub mod borrow;
pub mod callable;
mod check;
mod classify;
mod coherence;
mod collect;
pub mod comptime;
pub mod config;
mod constcode;
mod constexpr;
pub mod copy;
pub mod defs;
mod derive;
pub mod dyns;
pub mod entry;
mod exhaustive;
mod flow;
pub mod generics;
mod infer;
pub mod lang;
mod list;
mod lower;
pub mod markers;
pub mod modules;
mod package;
pub mod reflect;
mod report;
pub mod sig;
mod solve;
pub mod traits;
pub mod ty;
pub mod typecheck;
mod when;

use mote_base::{Level, LintLevels, Report};
use mote_db::{Cx, Root};

pub use defs::{DefMap, def_map};
pub use derive::{DeriveStore, asking_module, set_derive_store};
pub use generics::{
    AdtInstance, Generics, GenericsOf, adt_instance, argument_names, generics_of, symbol_arguments,
    type_name,
};
/// The files of `std` built into the compiler, by path.
pub use lang::SOURCES as STD_SOURCES;
pub use modules::{PackageSources, module_tree, package, set_package};
pub use sig::{AliasType, ItemSignature, alias_type, item_signature};
pub use solve::{holds, normalize_concrete, resolve};
pub use traits::Predicate;
pub use ty::{DefId, Ty, TyList};
pub use typecheck::{CheckedBody, InstanceBody, defaults_of, instance_body, typecheck_body};

use comptime::{ComptimeDiagnostics, ConstDiagnostics, DefaultDiagnostics};
use defs::DefMapQuery;
use package::{PackageChecks, StdChecks};
use ty::DefKind;
use typecheck::BodyDiagnostics;

/// What is wrong with the declarations of `std`, which [`check`] leaves out.
pub fn check_std(cx: &Cx<'_>, mut levels: LintLevels, deny_warnings: bool) -> Report {
    levels
        .set_manifest("undocumented-unsafe", Level::Warn)
        .expect("a lint");
    cx.all_diagnostics(&[Root::new::<StdChecks>(())], levels, deny_warnings)
}

/// Every diagnostic of the package, from its files to its bodies.
pub fn check(cx: &Cx<'_>, levels: LintLevels, deny_warnings: bool) -> Report {
    let map = def_map(cx, ());
    let mut roots = vec![Root::new::<DefMapQuery>(())];
    for data in &map.defs {
        match data.kind {
            DefKind::Alias => roots.push(Root::new::<AliasType>(data.def)),
            DefKind::Struct | DefKind::Class | DefKind::Enum => {
                roots.push(Root::new::<ItemSignature>(data.def));
                if !map.is_std(data.module) {
                    roots.push(Root::new::<DefaultDiagnostics>(data.def));
                }
            }
            DefKind::Function | DefKind::Const => {
                if data.kind == DefKind::Const
                    && !map.is_std(data.module)
                    && generics_of(cx, data.def).params.is_empty()
                {
                    roots.push(Root::new::<ConstDiagnostics>(data.def));
                }
                roots.push(Root::new::<ItemSignature>(data.def));
                // The bodies of `std` are the same in every package.
                if !map.is_std(data.module) {
                    roots.push(Root::new::<BodyDiagnostics>(data.def));
                    if data.kind == DefKind::Function && generics_of(cx, data.def).params.is_empty()
                    {
                        roots.push(Root::new::<ComptimeDiagnostics>(data.def));
                    }
                }
            }
            DefKind::Module
            | DefKind::Trait
            | DefKind::Extend
            | DefKind::AssocType
            | DefKind::Closure
            | DefKind::Entry => {}
        }
    }
    roots.push(Root::new::<PackageChecks>(()));
    let mut report = cx.all_diagnostics(&roots, levels, deny_warnings);
    derive::relocate(cx, &mut report);
    report
}
