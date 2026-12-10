//! Replay of the unranked rules of the nested public certificate, one file per family
//! (`docs/nested-public/<family>.json`). A family's facts are its own `Fact` enum; they reach the
//! shared structural fact set through `structural::Fact::NestedPublic`.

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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Fact {
    Shift(shift::Fact),
    Apps(apps::Fact),
    Occur(occur::Fact),
    Tele(tele::Fact),
    Level(level::Fact),
    Header(header::Fact),
    View(view::Fact),
    Infer(infer::Fact),
    Compare(compare::Fact),
    Walk(walk::Fact),
    Classes(classes::Fact),
    Generator(generator::Fact),
    Select(select::Fact),
    Apart(apart::Fact),
    Recursor(recursor::Fact),
    Iota(iota::Fact),
    Tables(tables::Fact),
    Seal(seal::Fact),
}

macro_rules! lift_facts {
    ($($variant:ident: $family:ident,)*) => {
        $(impl From<$family::Fact> for super::Fact {
            fn from(fact: $family::Fact) -> Self {
                super::Fact::NestedPublic(Fact::$variant(fact))
            }
        })*
    };
}

lift_facts! {
    Shift: shift,
    Apps: apps,
    Occur: occur,
    Tele: tele,
    Level: level,
    Header: header,
    View: view,
    Infer: infer,
    Compare: compare,
    Walk: walk,
    Classes: classes,
    Generator: generator,
    Select: select,
    Apart: apart,
    Recursor: recursor,
    Iota: iota,
    Tables: tables,
    Seal: seal,
}

/// The fact an unranked `family` row concludes.
pub(crate) fn conclusion(family: &str, row: &RuleInstance) -> Option<Fact> {
    match family {
        "shift" => shift::conclusion(row).map(Fact::Shift),
        "apps" => apps::conclusion(row).map(Fact::Apps),
        "occur" => occur::conclusion(row).map(Fact::Occur),
        "tele" => tele::conclusion(row).map(Fact::Tele),
        "level" => level::conclusion(row).map(Fact::Level),
        "header" => header::conclusion(row).map(Fact::Header),
        "view" => view::conclusion(row).map(Fact::View),
        "infer" => infer::conclusion(row).map(Fact::Infer),
        "compare" => compare::conclusion(row).map(Fact::Compare),
        "walk" => walk::conclusion(row).map(Fact::Walk),
        "classes" => classes::conclusion(row).map(Fact::Classes),
        "generator" => generator::conclusion(row).map(Fact::Generator),
        "select" => select::conclusion(row).map(Fact::Select),
        "apart" => apart::conclusion(row).map(Fact::Apart),
        "recursor" => recursor::conclusion(row).map(Fact::Recursor),
        "iota" => iota::conclusion(row).map(Fact::Iota),
        "tables" => tables::conclusion(row).map(Fact::Tables),
        "seal" => seal::conclusion(row).map(Fact::Seal),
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
}
