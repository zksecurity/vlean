//! The nested public certificate (`fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean`):
//! one file per rule family. A family's rules are declared in `docs/nested-public/<family>.json`,
//! which names the family of every `np-` rule, so this dispatch and the family's selector group
//! (`groups::NESTED_PUBLIC_GROUPS`) pick a new rule up without an edit outside the family's file.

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

use super::Rule;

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
}
