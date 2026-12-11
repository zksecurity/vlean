//! Replay of the ranked rules of the nested public certificate, one file per family. A row ranked
//! at `first` (R@first) checks its ranked premises here; the unranked fact it gives comes from
//! the family's `structural::nested_public` conclusion. A seal row ranked at `q` (R@q) may
//! return a ranked fact.
//!
//! A family's `replay` returns `Option<Fact>`, `Vec<Fact>` (several ranked facts, as a
//! publication row gives) or `Vec<Given>` (ranked facts and recursor rule items). It takes
//! `r: &Replay<'_, '_>`, or `cx: &mut Context<'_, '_, '_, '_>` for the digests as well; a
//! `Context` derefs to the `Replay`, so the narrower signature still compiles.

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

/// What a ranked row gives besides ranked facts: a recursor rule item (`RecItem(r, j, item)`,
/// kept apart from the ranked facts, as `family-ctor` gives it).
// `RecItem` is given by the seal family's publication rows.
#[allow(dead_code)]
pub(crate) enum Given {
    Ranked(Fact),
    RecItem(vlean_cert::Id, u64, vlean_hash::Digest),
}

/// The facts a family's `replay` gives: one optional ranked fact, several, or several `Given`.
trait IntoRanked {
    fn into_ranked(self) -> Vec<Given>;
}

impl IntoRanked for Option<Fact> {
    fn into_ranked(self) -> Vec<Given> {
        self.into_iter().map(Given::Ranked).collect()
    }
}

impl IntoRanked for Vec<Fact> {
    fn into_ranked(self) -> Vec<Given> {
        self.into_iter().map(Given::Ranked).collect()
    }
}

impl IntoRanked for Vec<Given> {
    fn into_ranked(self) -> Vec<Given> {
        self
    }
}

impl Replay<'_, '_> {
    /// Check a ranked `family` row; return what it gives.
    pub(super) fn nested_public(
        &self,
        family: &str,
        hashes: &mut Digests<'_>,
    ) -> Result<Vec<Given>> {
        let cx = &mut Context {
            replay: self,
            hashes,
        };
        match family {
            "shift" => shift::replay(cx).map(IntoRanked::into_ranked),
            "apps" => apps::replay(cx).map(IntoRanked::into_ranked),
            "occur" => occur::replay(cx).map(IntoRanked::into_ranked),
            "tele" => tele::replay(cx).map(IntoRanked::into_ranked),
            "level" => level::replay(cx).map(IntoRanked::into_ranked),
            "header" => header::replay(cx).map(IntoRanked::into_ranked),
            "view" => view::replay(cx).map(IntoRanked::into_ranked),
            "infer" => infer::replay(cx).map(IntoRanked::into_ranked),
            "compare" => compare::replay(cx).map(IntoRanked::into_ranked),
            "walk" => walk::replay(cx).map(IntoRanked::into_ranked),
            "classes" => classes::replay(cx).map(IntoRanked::into_ranked),
            "generator" => generator::replay(cx).map(IntoRanked::into_ranked),
            "select" => select::replay(cx).map(IntoRanked::into_ranked),
            "apart" => apart::replay(cx).map(IntoRanked::into_ranked),
            "recursor" => recursor::replay(cx).map(IntoRanked::into_ranked),
            "iota" => iota::replay(cx).map(IntoRanked::into_ranked),
            "tables" => tables::replay(cx).map(IntoRanked::into_ranked),
            "seal" => seal::replay(cx).map(IntoRanked::into_ranked),
            _ => unreachable!("unknown nested public family {family}"),
        }
    }
}
