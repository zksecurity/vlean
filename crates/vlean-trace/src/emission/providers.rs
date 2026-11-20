use super::identity::{Identities, Inputs, Sort};
use super::*;
use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;
use vlean_cert::schema::FieldType;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Fact(&'static str, Vec<u64>);

/// Resolve each field into the caller's identifier space. Tests also use
/// this projection with the certificate's already materialized identifiers.
pub(crate) fn conclusion(
    row: &RuleInstance,
    mut id: impl FnMut(&str, Sort, u64) -> R<u64>,
) -> R<Option<Fact>> {
    let Some((bus, fields)) = super::projection_key::projection(&row.rule) else {
        return Ok(None);
    };
    let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
    let mut args = Vec::with_capacity(fields.len());
    for &field in fields {
        match row.fields.get(field) {
            Some(Field::Integer(n)) => {
                let sort = match schema.fields[field] {
                    FieldType::Expression => Some(Sort::Expr),
                    FieldType::Level => Some(Sort::Level),
                    FieldType::ExpressionArray => Some(Sort::ExprArray),
                    FieldType::LevelArray => Some(Sort::LevelArray),
                    _ => None,
                };
                args.push(match sort {
                    Some(sort) => id(field, sort, *n)?,
                    None => *n,
                });
            }
            Some(Field::Digest(d)) => args.extend(d.iter().copied().map(u64::from)),
            Some(Field::Digests(ds)) => args.extend(ds.iter().flatten().copied().map(u64::from)),
            None => {
                let value = |term: &str| match row.fields.get(term) {
                    Some(Field::Integer(n)) => *n,
                    _ => term.parse().expect("integer in fact projection"),
                };
                let n = match field.split_once('+') {
                    Some((a, b)) => value(a)
                        .checked_add(value(b))
                        .ok_or_else(|| KernelError::operational("fact index overflow".into()))?,
                    None => value(field),
                };
                args.push(n);
            }
        }
    }
    Ok(Some(Fact(bus, args)))
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Providers {
    ids: Identities,
    facts: IndexMap<Fact, u64, FxBuildHasher>,
}

impl Providers {
    pub(super) fn mark(&self) -> ([usize; 3], usize) {
        (self.ids.mark(), self.facts.len())
    }
    pub(super) fn rollback(&mut self, mark: ([usize; 3], usize)) {
        self.ids.rollback(mark.0);
        self.facts.truncate(mark.1);
    }
    pub(super) fn record(&mut self, event: &RecordedRule, data: &Inputs<'_>) -> R<Option<u64>> {
        let fact = conclusion(&event.instance, |name, sort, raw| {
            self.ids.id(sort, raw, event.field_scope(name)?, data)
        })?;
        if let Some(fact) = fact {
            match self.facts.entry(fact) {
                indexmap::map::Entry::Occupied(e) => return Ok(Some(*e.get())),
                indexmap::map::Entry::Vacant(e) => {
                    e.insert(event.instance.rank.unwrap_or(0));
                }
            }
        }
        Ok(None)
    }
}
