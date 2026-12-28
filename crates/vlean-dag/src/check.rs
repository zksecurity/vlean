//! A full pass over a file. Reading by ID performs the same checks one record
//! at a time, so this is only needed to accept or reject a file as a whole.
use crate::{Reader, Source, StoreKind, Table};
use eyre::{ensure, OptionExt, Result, WrapErr};
use std::collections::{HashMap, HashSet};

impl Reader {
    /// Check every reference, and that each unit is closed under premises and
    /// reachable from its roots. Needs memory for the largest unit.
    pub fn check(&mut self) -> Result<()> {
        use Table::*;
        let dag = self.dag().clone();
        for i in 0..dag.table(Texts).count - 1 {
            self.text(i)?;
        }
        for i in 0..dag.table(Lists).count - 1 {
            self.list(i)?;
        }
        for table in [
            Digests,
            AxiomSets,
            Symbols,
            Levels,
            LevelArrays,
            Expressions,
            ExpressionArrays,
            Openings,
            Imports,
        ] {
            for i in 0..dag.table(table).count {
                self.object(table, i)?;
            }
        }
        for i in 0..dag.table(Symbols).count {
            self.symbol_unit(i)?;
        }
        for i in 0..dag.rows() {
            self.row(i)?;
        }
        for i in 0..dag.nodes() {
            self.premises(i)?;
        }
        let mut end = 0;
        for i in 0..dag.table(Groups).count {
            let [first, count] = self.record(Groups, i)?;
            ensure!(first >= end && count > 0, "invalid group {i}");
            end = first
                .checked_add(count)
                .filter(|&end| end <= dag.nodes())
                .ok_or_eyre("group outside the graph")?;
        }
        for i in 0..dag.units() {
            self.check_unit(i)
                .wrap_err_with(|| format!("invalid unit {i}"))?;
        }
        Ok(())
    }

    fn check_unit(&mut self, i: u64) -> Result<()> {
        self.unit_names(i)?;
        let unit = self.unit(i)?;
        let nodes: HashSet<_> = self.unit_nodes(i)?.into_iter().collect();
        let mut named = HashSet::new();
        // The first member of each group met so far.
        let mut groups = HashMap::new();
        for &node in &nodes {
            let group = self.group(node)?;
            for premise in self.premises(node)? {
                if let Some(id) = premise.source.node() {
                    ensure!(nodes.contains(&id), "premise {id} is not in the unit");
                }
                if let Source::Node(id) = premise.source {
                    named.insert(id);
                }
            }
            if let Some(group) = group {
                ensure!(
                    group.clone().all(|id| nodes.contains(&id)),
                    "the group of node {node} is not in the unit"
                );
                groups.insert(group.start, group);
            }
        }
        for group in groups.into_values() {
            let used = group.clone().any(|id| named.contains(&id));
            named.extend(group.skip(usize::from(!used)));
        }
        let roots = self.unit_roots(i)?;
        let distinct: HashSet<_> = roots.iter().copied().collect();
        ensure!(
            distinct.len() == roots.len()
                && distinct == nodes.difference(&named).copied().collect(),
            "wrong roots"
        );
        for id in self.values(Table::UnitImports, unit.imports)? {
            self.object(Table::Imports, id)?;
        }
        for id in self.values(Table::UnitExports, unit.exports)? {
            self.object(Table::Symbols, id)?;
        }
        for &kind in StoreKind::ALL {
            for id in self.store(i, kind)?.objects {
                self.object(kind.table(), id)?;
            }
        }
        Ok(())
    }
}
