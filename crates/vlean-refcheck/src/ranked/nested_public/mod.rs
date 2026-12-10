//! Replay of the ranked rules of the nested public certificate, one file per family. A row ranked
//! at `first` (R@first) checks its ranked premises here; the unranked fact it gives comes from
//! the family's `structural::nested_public` conclusion. A seal row ranked at `q` (R@q) may
//! return a ranked fact.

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
use crate::Result;

impl Replay<'_, '_> {
    /// Check a ranked `family` row; return the ranked fact it concludes, if any.
    pub(super) fn nested_public(&self, family: &str) -> Result<Option<Fact>> {
        match family {
            "shift" => shift::replay(self),
            "apps" => apps::replay(self),
            "occur" => occur::replay(self),
            "tele" => tele::replay(self),
            "level" => level::replay(self),
            "header" => header::replay(self),
            "view" => view::replay(self),
            "infer" => infer::replay(self),
            "compare" => compare::replay(self),
            "walk" => walk::replay(self),
            "classes" => classes::replay(self),
            "generator" => generator::replay(self),
            "select" => select::replay(self),
            "apart" => apart::replay(self),
            "recursor" => recursor::replay(self),
            "iota" => iota::replay(self),
            "tables" => tables::replay(self),
            "seal" => seal::replay(self),
            _ => unreachable!("unknown nested public family {family}"),
        }
    }
}
