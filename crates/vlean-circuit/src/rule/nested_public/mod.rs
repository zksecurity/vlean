//! The nested public certificate (`fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean`):
//! one file per rule family. A family's rules are declared in `docs/nested-public/<family>.json`,
//! which names the family of every `np-` rule, so this dispatch and the family's selector group
//! (`groups::NESTED_PUBLIC_GROUPS`) pick a new rule up without an edit outside the family's file.

mod apart;
mod apps;
mod classes;
mod compare;
pub mod contract;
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

use self::contract::Fact;
use super::Rule;
use crate::air::E;

// The fact helpers are used as the families' rules arrive.
#[allow(dead_code)]
impl Rule<'_> {
    /// Constrain the row of the `family` rule `rule`. The common columns (store records of the
    /// typed fields, the range check of naturals and of the rank) are already in place.
    pub(super) fn nested_public(&mut self, family: &str, rule: &str) {
        match family {
            "shift" => shift::build(self, rule),
            "apps" => apps::build(self, rule),
            "occur" => occur::build(self, rule),
            "tele" => tele::build(self, rule),
            "level" => level::build(self, rule),
            "header" => header::build(self, rule),
            "view" => view::build(self, rule),
            "infer" => infer::build(self, rule),
            "compare" => compare::build(self, rule),
            "walk" => walk::build(self, rule),
            "classes" => classes::build(self, rule),
            "generator" => generator::build(self, rule),
            "select" => select::build(self, rule),
            "apart" => apart::build(self, rule),
            "recursor" => recursor::build(self, rule),
            "iota" => iota::build(self, rule),
            "tables" => tables::build(self, rule),
            "seal" => seal::build(self, rule),
            _ => unreachable!("unknown nested public family {family}"),
        }
    }

    /// Look up `fact` on a valid row (an unranked premise).
    pub(super) fn need_fact<const N: usize>(&mut self, fact: Fact<N>) {
        self.need(fact.0, fact.1);
    }

    /// Look up `fact` where `gate` is 1 (a premise of one case of the row).
    pub(super) fn need_fact_when<const N: usize>(&mut self, fact: Fact<N>, gate: E) {
        self.s.lookup(fact.0, fact.1, gate);
    }

    /// Provide `fact` on a valid row, for any number of readers.
    pub(super) fn give_fact<const N: usize>(&mut self, fact: Fact<N>) {
        self.give(fact.0, fact.1);
    }

    /// Provide `fact` for exactly one reader (a counted chain, `docs/nested-public/contract.md`
    /// §0).
    pub(super) fn give_fact_once<const N: usize>(&mut self, fact: Fact<N>) {
        self.s.provide_once(fact.0, fact.1, self.g.clone());
    }

    /// Read `fact` as ranked premise `index` (rank below the row's rank; R@first rows).
    pub(super) fn premise_fact<const N: usize>(&mut self, index: usize, fact: Fact<N>) -> E {
        self.premise(index, fact.0, fact.1)
    }
}
