//! Replay of the nested public certificate, one file per family (`docs/nested-public/<family>.json`).
//! Every family concludes facts of the one contract enum [`NpFact`] (`contract.rs`, generated
//! with the circuit's bus contract), which reaches the shared structural fact set through
//! `structural::Fact::NestedPublic`. A rule ranked at `first` (N2 §0, R@first) concludes an
//! unranked fact too: `conclusion` is read for every row of the family, ranked or not.

mod apart;
mod apps;
mod classes;
mod compare;
pub(crate) mod contract;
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

pub(crate) use contract::NpFact;
use vlean_cert::RuleInstance;

use super::Structural;
use crate::{Result, Stores};

/// The family of a nested public rule, from the catalog.
pub(crate) fn family(rule: &str) -> Option<&'static str> {
    if !rule.starts_with("np-") {
        return None;
    }
    vlean_cert::schema::catalog()
        .rule(rule)
        .and_then(|schema| schema.family)
}

impl From<NpFact> for super::Fact {
    fn from(fact: NpFact) -> Self {
        super::Fact::NestedPublic(fact)
    }
}

/// The unranked fact a `family` row concludes, ranked or not.
pub(crate) fn conclusion(family: &str, row: &RuleInstance) -> Option<NpFact> {
    match family {
        "shift" => shift::conclusion(row),
        "apps" => apps::conclusion(row),
        "occur" => occur::conclusion(row),
        "tele" => tele::conclusion(row),
        "level" => level::conclusion(row),
        "header" => header::conclusion(row),
        "view" => view::conclusion(row),
        "infer" => infer::conclusion(row),
        "compare" => compare::conclusion(row),
        "walk" => walk::conclusion(row),
        "classes" => classes::conclusion(row),
        "generator" => generator::conclusion(row),
        "select" => select::conclusion(row),
        "apart" => apart::conclusion(row),
        "recursor" => recursor::conclusion(row),
        "iota" => iota::conclusion(row),
        "tables" => tables::conclusion(row),
        "seal" => seal::conclusion(row),
        _ => None,
    }
}

impl Structural {
    /// Check an unranked `family` row against the stores and the structural facts.
    pub(crate) fn validate_nested_public(
        &self,
        family: &str,
        row: &RuleInstance,
        stores: &Stores<'_>,
    ) -> Result<()> {
        match family {
            "shift" => shift::validate(self, row, stores),
            "apps" => apps::validate(self, row, stores),
            "occur" => occur::validate(self, row, stores),
            "tele" => tele::validate(self, row, stores),
            "level" => level::validate(self, row, stores),
            "header" => header::validate(self, row, stores),
            "view" => view::validate(self, row, stores),
            "infer" => infer::validate(self, row, stores),
            "compare" => compare::validate(self, row, stores),
            "walk" => walk::validate(self, row, stores),
            "classes" => classes::validate(self, row, stores),
            "generator" => generator::validate(self, row, stores),
            "select" => select::validate(self, row, stores),
            "apart" => apart::validate(self, row, stores),
            "recursor" => recursor::validate(self, row, stores),
            "iota" => iota::validate(self, row, stores),
            "tables" => tables::validate(self, row, stores),
            "seal" => seal::validate(self, row, stores),
            _ => unreachable!("unknown nested public family {family}"),
        }
    }

    /// Read the nested public premise `fact`.
    pub(crate) fn np(&self, fact: NpFact) -> Result<()> {
        self.premise(fact.into())
    }
}
