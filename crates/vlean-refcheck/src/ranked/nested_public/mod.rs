//! Replay of the ranked rules of the nested public certificate, one file per family
//! (`docs/nested-public/<family>.json`). A family's ranked facts are its own `Fact` enum; they
//! reach the shared ranked fact set through `ranked::Fact::NestedPublic`.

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

use super::Replay;
use crate::Result;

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

impl Replay<'_, '_> {
    /// Check a ranked `family` row and return the fact it concludes at its rank.
    pub(super) fn nested_public(&self, family: &str) -> Result<super::Fact> {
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
