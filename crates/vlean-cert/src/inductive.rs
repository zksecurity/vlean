//! Index staged inductive rows by block, sealing rank, and member position.

use std::collections::BTreeMap;

use crate::{schema::SchemaError, Field, Id, RuleInstance};

#[derive(Default)]
pub struct Families<'a> {
    members: BTreeMap<(Id, u64), Vec<&'a RuleInstance>>,
    constructors: BTreeMap<(Id, u64, u64), Vec<&'a RuleInstance>>,
}

impl<'a> Families<'a> {
    pub fn new(rules: &'a [RuleInstance]) -> Result<Self, SchemaError> {
        let mut index = Self::default();
        for row in rules {
            if !matches!(row.rule.as_str(), "adm-family" | "family-ctor") {
                continue;
            }
            let block = integer(row, "block")?;
            let rank = row
                .rank
                .ok_or_else(|| SchemaError("missing block rank".into()))?;
            let i = integer(row, "i")?;
            if row.rule == "adm-family" {
                index.members.entry((block, rank)).or_default().push(row);
            } else {
                integer(row, "j")?;
                index
                    .constructors
                    .entry((block, rank, i))
                    .or_default()
                    .push(row);
            }
        }
        for members in index.members.values_mut() {
            members.sort_unstable_by_key(|row| integer(row, "i").unwrap());
        }
        for constructors in index.constructors.values_mut() {
            constructors.sort_unstable_by_key(|row| integer(row, "j").unwrap());
        }
        Ok(index)
    }

    pub fn members(&self, block: Id, rank: u64) -> &[&'a RuleInstance] {
        self.members.get(&(block, rank)).map_or(&[], Vec::as_slice)
    }

    pub fn constructors(&self, block: Id, rank: u64, i: u64) -> &[&'a RuleInstance] {
        self.constructors
            .get(&(block, rank, i))
            .map_or(&[], Vec::as_slice)
    }
}

fn integer(row: &RuleInstance, field: &str) -> Result<u64, SchemaError> {
    match row.fields.get(field) {
        Some(Field::Integer(value)) => Ok(*value),
        _ => Err(SchemaError(format!("invalid inductive field {field}"))),
    }
}

/// Lean's binder annotation constants and their exact application arities.
pub const BINDER_ANNOTATIONS: [(&str, u64); 4] = [
    ("optParam", 2),
    ("autoParam", 2),
    ("outParam", 1),
    ("semiOutParam", 1),
];
