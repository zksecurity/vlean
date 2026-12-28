//! Count a single simple admission. The search still uses the ordinary fact,
//! rank and judgment indexes. Only field references needed for scope checks
//! and materialization openings survive a successful row insertion.
use super::*;
use indexmap::IndexSet;
use rustc_hash::FxBuildHasher;
use vlean_cert::schema::{catalog, FieldType};

type Set<T> = IndexSet<T, FxBuildHasher>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Counts {
    // Two bytes per row suffice to undo counts at any enclosing checkpoint.
    kinds: Vec<u16>,
    totals: Vec<usize>,
    pub peak_live_rows: usize,
    pub checking: Option<Set<usize>>,
    pub scopes: Set<Vec<N>>,
    pub fields: Set<(identity::Sort, u64, usize)>,
    pub slots: Set<N>,
    pub unfolded: Set<N>,
    pub rhs: Set<(E, usize)>,
    pub parents: Set<(N, N)>,
}

impl Counts {
    pub fn mark(&self) -> ([usize; 7], Option<usize>) {
        (
            [
                self.kinds.len(),
                self.scopes.len(),
                self.fields.len(),
                self.slots.len(),
                self.unfolded.len(),
                self.rhs.len(),
                self.parents.len(),
            ],
            self.checking.as_ref().map(Set::len),
        )
    }

    pub fn rollback(
        &mut self,
        ([rows, scopes, fields, slots, unfolded, rhs, parents], checked): (
            [usize; 7],
            Option<usize>,
        ),
    ) -> usize {
        let discarded = self.kinds.len() - rows;
        for kind in self.kinds.drain(rows..) {
            self.totals[usize::from(kind)] -= 1;
        }
        if let Some(len) = checked {
            self.checking
                .as_mut()
                .expect("scope validation is active")
                .truncate(len);
        } else {
            self.checking = None;
        }
        self.scopes.truncate(scopes);
        self.fields.truncate(fields);
        self.slots.truncate(slots);
        self.unfolded.truncate(unfolded);
        self.rhs.truncate(rhs);
        self.parents.truncate(parents);
        discarded
    }

    pub fn histogram(&self) -> std::collections::BTreeMap<String, usize> {
        let catalog = catalog();

        catalog
            .rules
            .iter()
            .zip(self.totals.iter().copied())
            .filter(|(_, n)| *n != 0)
            .map(|(schema, n)| (schema.rule.clone(), n))
            .collect()
    }

    pub fn push(&mut self, event: &RecordedRule) -> R<()> {
        use identity::Sort;
        let row = &event.instance;
        let (kind, schema) = catalog()
            .rules
            .iter()
            .enumerate()
            .find(|(_, s)| s.rule == row.rule)
            .expect("validated schema");
        if self.totals.is_empty() {
            self.totals.resize(catalog().rules.len(), 0);
        }
        self.totals[kind] += 1;
        self.kinds.push(kind.try_into().expect("catalog fits u16"));
        self.peak_live_rows = self.peak_live_rows.max(self.kinds.len());
        for (name, ty) in &schema.fields {
            let Field::Integer(id) = row.fields[name] else {
                continue;
            };
            let sort = match ty {
                FieldType::Expression => Sort::Expr,
                FieldType::Level => Sort::Level,
                FieldType::ExpressionArray => Sort::ExprArray,
                FieldType::LevelArray => Sort::LevelArray,
                FieldType::Slot => {
                    self.slots.insert(id as N);
                    continue;
                }
                _ => continue,
            };
            let scope = event.field_scope(name)?;
            let scope_id = self
                .scopes
                .get_index_of(scope)
                .unwrap_or_else(|| self.scopes.insert_full(scope.to_vec()).0);
            let (field, _) = self.fields.insert_full((sort, id, scope_id));
            if let Some(checking) = &mut self.checking {
                checking.insert(field);
            }
            if name == "rhs" && row.rule.starts_with("red-iota") {
                self.rhs.insert((id as E, scope_id));
            }
        }
        let slot = |name: &str| match row.fields[name] {
            Field::Integer(n) => n as N,
            _ => unreachable!("slot field"),
        };
        if crate::certificate::unfolds(&row.rule) {
            self.unfolded.insert(slot("c"));
        }
        if let Some(parent) = crate::certificate::parent_field(&row.rule) {
            self.parents.insert((slot(parent), slot("k")));
        }
        Ok(())
    }
}
