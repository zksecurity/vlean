//! Post-hoc partitioning of a checked ordinary admission. All returned pieces are replayed.
mod stores;
use crate::{Budget, Words};
use eyre::{ensure, Result, WrapErr};
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use vlean_cert::{Certificate, ExportEntry, Field, ImportEntry, MixedBoundary, SlotRole};
use vlean_refcheck::{
    dependencies::{self, RowDependencies},
    CheckedBatch,
};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Cost {
    pub rows: u64,
    pub padded_cells: u64,
    pub openings: u64,
    pub open_hashes: u64,
    pub closed_hashes: u64,
    pub set_tables: u64,
}

pub struct KernelCosts {
    circuit: vlean_circuit::KernelCircuit,
    vk: vlean_join::Vk,
}

impl KernelCosts {
    pub fn new() -> Self {
        let circuit = vlean_circuit::KernelCircuit::new();
        let (_, vk) = circuit.keygen(&vlean_spike::Engine::new(
            app_params_with_100_bits_security(24),
        ));
        Self { circuit, vk }
    }
    pub fn measure(&self, c: &Certificate) -> Result<Cost> {
        let traces = self.circuit.traces(c, &self.vk)?;
        let mut cost = Cost {
            rows: c.rules.len() as u64,
            ..Default::default()
        };
        for (i, t) in traces.iter().enumerate() {
            let Some(t) = t else { continue };
            let cells = t.matrix.values.len() as u64;
            cost.padded_cells += cells;
            let name = self.circuit.air_name(i).unwrap();
            if name.starts_with("judgment-") {
                cost.openings += cells;
            } else if name.starts_with("open-expression-") {
                cost.open_hashes += cells;
            } else if name.starts_with("axiom-") {
                cost.set_tables += cells;
            } else if name.starts_with("digest-expression-") || name.starts_with("digest-level-") {
                cost.closed_hashes += cells;
            }
        }
        Ok(cost)
    }
}

pub struct Piece {
    pub certificate: Certificate,
    pub checked: CheckedBatch,
    pub cost: Cost,
}
/// Cross-piece declaration binding is stronger than per-piece replay.
pub fn check_import_agreement<'a>(certs: impl IntoIterator<Item = &'a Certificate>) -> Result<()> {
    let mut prior = HashMap::new();
    for c in certs {
        for i in c.declaration_imports() {
            let pair = (i.info, i.axioms);
            ensure!(
                prior.insert(i.address, pair).is_none_or(|old| old == pair),
                "split pieces import different cores for address {:?}",
                i.address
            );
        }
    }
    Ok(())
}

struct Derivation<'a> {
    source: &'a Certificate,
    graph: Vec<RowDependencies>,
    admitted: usize,
    published: BTreeMap<usize, Words>,
}

impl Derivation<'_> {
    fn region(&self, root: usize) -> BTreeSet<usize> {
        let mut stack = vec![root];
        let mut region = BTreeSet::new();
        while let Some(i) = stack.pop() {
            if self.published.contains_key(&i) || !region.insert(i) {
                continue;
            }
            stack.extend(self.graph[i].premises.iter().map(|e| e.provider));
        }
        region
    }
    fn materialize(
        &self,
        root: usize,
        region: &BTreeSet<usize>,
    ) -> Result<(Certificate, CheckedBatch)> {
        let mut c = self.source.clone();
        let mut imported = BTreeSet::new();
        let ranks: BTreeMap<_, _> = region
            .iter()
            .filter_map(|&i| c.rules[i].rank)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .enumerate()
            .map(|(i, r)| (r, i as u64 + 1))
            .collect();
        let original = std::mem::take(&mut c.rules);
        for &i in region {
            let mut r = original[i].clone();
            r.rank = r.rank.map(|rank| ranks[&rank]);
            for (k, f) in &mut r.fields {
                if k.starts_with("premise_") && k.ends_with("_rank") {
                    let Field::Integer(rank) = f else {
                        unreachable!()
                    };
                    *rank = ranks.get(rank).copied().unwrap_or(0);
                }
            }
            for edge in &self.graph[i].premises {
                if self.published.contains_key(&edge.provider) {
                    let j = edge.premise.expect("only ranked premises can be cut");
                    imported.insert(edge.provider);
                    r.fields
                        .insert(format!("premise_{j}_rank"), Field::Integer(0));
                }
            }
            c.rules.push(r);
        }
        let mut imports = std::mem::take(&mut c.imports)
            .into_iter()
            .map(ImportEntry::Declaration)
            .collect::<Vec<_>>();
        imports.extend(imported.into_iter().map(|i| ImportEntry::Judgment {
            opening: self.graph[i].judgment.unwrap(),
            core: self.published[&i],
        }));
        let mut exports = std::mem::take(&mut c.exports)
            .into_iter()
            .map(ExportEntry::Declaration)
            .collect::<Vec<_>>();
        if root != self.admitted {
            exports = vec![ExportEntry::Judgment {
                opening: self.graph[root].judgment.unwrap(),
                provider_rank: ranks[&original[root].rank.unwrap()],
            }];
        }
        c.boundary = Some(MixedBoundary { imports, exports });
        stores::restrict(&mut c);
        for r in &mut c.slots.rows {
            if let SlotRole::Admitted { rank } = &mut r.node.role {
                *rank = *ranks
                    .get(rank)
                    .ok_or_else(|| eyre::eyre!("piece references an uncompleted local slot"))?;
            }
        }
        let c = vlean_circuit::repack_stores(c)?;
        let checked = vlean_refcheck::check(&c)?;
        Ok((c, checked))
    }
}

pub fn split(source: &Certificate, budget: Budget, costs: &KernelCosts) -> Result<Vec<Piece>> {
    let expected = vlean_refcheck::check(source)?;
    let graph = dependencies::replay(source)?;
    let admitted = source
        .rules
        .iter()
        .position(|r| r.rule.starts_with("adm-"))
        .unwrap();
    let mut d = Derivation {
        source,
        graph,
        admitted,
        published: BTreeMap::new(),
    };
    let mut pieces = vec![];
    loop {
        let remaining = d.region(admitted);
        let (c, checked) = d.materialize(admitted, &remaining)?;
        let fits = |cost: &Cost| {
            cost.rows <= budget.rows && Budget::padded_mib(cost.padded_cells) <= budget.memory_mib
        };
        if remaining.len() as u64 <= budget.rows {
            let cost = costs.measure(&c)?;
            if fits(&cost) && (!pieces.is_empty() || source.rules.len() as u64 <= budget.rows) {
                ensure!(
                    checked.exports == expected.exports,
                    "cut changed declaration core"
                );
                pieces.push(Piece {
                    certificate: c,
                    checked,
                    cost,
                });
                break;
            }
        }
        // Sample across the surviving topological order, then consider all other candidates
        // if the sample yields no feasible producer. Exact padded cells charge duplicate work.
        let candidates: Vec<_> = remaining
            .iter()
            .copied()
            .filter(|&i| d.graph[i].judgment.is_some())
            .collect();
        let stride = candidates.len().div_ceil(32).max(1);
        let mut best = None;
        let mut last_size = None;
        for sample in [true, false] {
            for (ix, &i) in candidates.iter().enumerate() {
                if (ix % stride == 0) != sample {
                    continue;
                }
                let region = d.region(i);
                if region.len() as u64 > budget.rows {
                    continue;
                }
                let (candidate, checked) = d.materialize(i, &region)?;
                let cost = costs
                    .measure(&candidate)
                    .wrap_err_with(|| format!("costing provider row {i}"))?;
                last_size = Some((i, cost.clone()));
                if !fits(&cost) {
                    continue;
                }
                let core = vlean_hash::to_u32s(&checked.exports[0].digest());
                d.published.insert(i, core);
                let saved = remaining.len() - d.region(admitted).len();
                d.published.remove(&i);
                let score = (saved as u128 * 1_000_000_000) / u128::from(cost.padded_cells.max(1));
                if best.as_ref().is_none_or(|(s, _, _, _)| score > *s) {
                    best = Some((
                        score,
                        i,
                        core,
                        Piece {
                            certificate: candidate,
                            checked,
                            cost,
                        },
                    ));
                }
            }
            if best.is_some() {
                break;
            }
        }
        let Some((_, i, core, piece)) = best else {
            let cost = costs.measure(&c)?;
            eyre::bail!("no feasible cut for {}: remaining {} rule rows, {} padded cells; last costed provider {:?}, budget {} rows / {} MiB",source.rules[admitted].rule,remaining.len(),cost.padded_cells,last_size,budget.rows,budget.memory_mib);
        };
        pieces.push(piece);
        d.published.insert(i, core);
    }
    check_import_agreement(pieces.iter().map(|p| &p.certificate))?;
    Ok(pieces)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::select::Source;
    #[test]
    fn cut_recorded_phase_a_derivations() -> Result<()> {
        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut s = Source::new(&path)?;
        let costs = KernelCosts::new();
        for (i, rows) in [(0, 1), (2, 12), (5, 12), (6, 4)] {
            let c = s.emit(&[i], 100_000)?;
            let pieces = split(
                &c,
                Budget {
                    rows,
                    memory_mib: 10240,
                },
                &costs,
            )?;
            ensure!(pieces.len() > 1, "expected split {i}");
            for piece in &pieces {
                println!(
                    "unit {i}: {:?}, imports {:?}, exports {:?}",
                    piece.cost, piece.checked.import_openings, piece.checked.export_openings
                );
            }
        }
        Ok(())
    }
}
