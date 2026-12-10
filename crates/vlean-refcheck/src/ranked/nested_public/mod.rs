//! Replay of the ranked rules of the nested public certificate, one file per family. A row ranked
//! at `first` (R@first) checks its ranked premises here; the unranked fact it gives comes from
//! the family's `structural::nested_public` conclusion. A seal row ranked at `q` (R@q) may
//! return a ranked fact.
//!
//! A family's `replay(r)` takes `r: &Replay<'_, '_>`, or `cx: &mut Context<'_, '_, '_, '_>` for the
//! digests as well; a `Context` derefs to the `Replay`, so the narrower signature still compiles.

mod apart;
mod apps;
mod classes;
mod compare;
mod generator;
mod header;
mod infer;
mod iota;
mod level;
mod occur;
mod recursor;
mod seal;
mod select;
mod shift;
mod tables;
mod tele;
mod view;
mod walk;

use super::{Fact, Replay};
use crate::digest::Digests;
use crate::Result;

/// What a family's ranked replay reads besides the row's `Replay`: the digests for slot
/// addresses and address-derived columns (`cx.hashes.address(cx.stores, slot)`).
// Read by the families that need the digests.
#[allow(dead_code)]
struct Context<'r, 'a, 'c, 'd> {
    replay: &'r Replay<'a, 'c>,
    hashes: &'r mut Digests<'d>,
}

impl<'a, 'c> std::ops::Deref for Context<'_, 'a, 'c, '_> {
    type Target = Replay<'a, 'c>;

    fn deref(&self) -> &Replay<'a, 'c> {
        self.replay
    }
}

impl Replay<'_, '_> {
    /// Check a ranked `family` row; return the ranked fact it concludes, if any.
    pub(super) fn nested_public(
        &self,
        family: &str,
        hashes: &mut Digests<'_>,
    ) -> Result<Option<Fact>> {
        let cx = &mut Context {
            replay: self,
            hashes,
        };
        match family {
            "shift" => shift::replay(cx),
            "apps" => apps::replay(cx),
            "occur" => occur::replay(cx),
            "tele" => tele::replay(cx),
            "level" => level::replay(cx),
            "header" => header::replay(cx),
            "view" => view::replay(cx),
            "infer" => infer::replay(cx),
            "compare" => compare::replay(cx),
            "walk" => walk::replay(cx),
            "classes" => classes::replay(cx),
            "generator" => generator::replay(cx),
            "select" => select::replay(cx),
            "apart" => apart::replay(cx),
            "recursor" => recursor::replay(cx),
            "iota" => iota::replay(cx),
            "tables" => tables::replay(cx),
            "seal" => seal::replay(cx),
            _ => unreachable!("unknown nested public family {family}"),
        }
    }
}
