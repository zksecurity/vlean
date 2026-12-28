use super::{
    jobs::{BatchJob, Id, Index, JoinJob, LinkData},
    load,
};
use crate::{
    pieces, tree::Arena, Batch, Budget, ImportPath, Inventory, LayoutPolicy, Manifest, Plan,
    ProofNode, Refusal, Step,
};
use eyre::{ensure, OptionExt, Result};
use serde::{Deserialize, Serialize};
use std::path::Path;
use vlean_hash as h;

/// Scheduling and publication metadata. Witnesses and proof inputs live in the job files.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoredPlan {
    pub(crate) budget: Budget,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) layout: Option<LayoutPolicy>,
    #[serde(default)]
    pub(crate) estimated_singleton_rows: u64,
    pub manifest: Manifest,
    pub batches: Vec<BatchInfo>,
    pub(crate) nodes: Vec<ProofNode>,
    pub inventory: Inventory,
    pub(crate) assumed: Vec<Refusal>,
    excluded: Vec<Refusal>,
    cycle_splits: Vec<Vec<String>>,
    pub(super) jobs: Index,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BatchInfo {
    pub units: Vec<String>,
    pub(crate) indices: Vec<usize>,
    pub rows: u64,
    pub estimate_mib: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) kernel_shape: Option<crate::cut::KernelShape>,
    pub(super) key: String,
    pub(super) piece: Option<PieceInfo>,
}

#[derive(Serialize, Deserialize)]
pub(super) struct PieceInfo {
    logical_batch: usize,
    cost: crate::cut::Cost,
    pub(super) source: Id,
}

impl BatchInfo {
    pub(super) fn certificate_key(&self) -> &str {
        self.piece.as_ref().map_or(&self.key, |p| &p.source.0)
    }
}

impl StoredPlan {
    pub(super) fn from_plan(plan: &Plan, jobs: Index, keys: Vec<(String, Option<Id>)>) -> Self {
        let batches = plan
            .batches
            .iter()
            .zip(keys)
            .enumerate()
            .map(|(i, (batch, (key, source)))| BatchInfo {
                units: batch.units.clone(),
                indices: batch.indices.clone(),
                rows: batch.rows,
                estimate_mib: batch.estimate_mib,
                kernel_shape: batch.kernel_shape,
                key,
                piece: plan.pieces.get(&i).map(|p| PieceInfo {
                    logical_batch: p.logical_batch,
                    cost: p.cost.clone(),
                    source: source.expect("saved cut job"),
                }),
            })
            .collect();
        Self {
            budget: plan.budget,
            layout: plan.layout,
            estimated_singleton_rows: plan.estimated_singleton_rows,
            manifest: plan.manifest.clone(),
            batches,
            nodes: plan.nodes.clone(),
            inventory: plan.inventory.clone(),
            assumed: plan.assumed.clone(),
            excluded: plan.excluded.clone(),
            cycle_splits: plan.cycle_splits.clone(),
            jobs,
        }
    }

    pub(super) fn validate(&self) -> Result<()> {
        self.budget.validate()?;
        if let Some(policy) = self.layout {
            policy.validate(self.budget)?;
        }
        let final_node = self
            .nodes
            .last()
            .ok_or_eyre("zero batches: no proof to execute")?;
        ensure!(
            final_node.layer != 0
                && final_node.before == self.manifest.before_root
                && final_node.after == self.manifest.after_root,
            "planned proof and published roots disagree"
        );
        Arena::default().read(&self.manifest)?;
        ensure!(
            self.jobs.batches.len() == self.batches.len(),
            "batch job count"
        );
        for (i, node) in self.nodes.iter().enumerate() {
            ensure!(
                node.children.iter().all(|&child| child < i),
                "invalid join order"
            );
            if node.layer != 0 {
                ensure!(self.jobs.joins.contains_key(&i), "missing join job");
            }
        }
        Ok(())
    }

    pub(super) fn batch_job(&self, index: usize) -> &[Id] {
        &self.jobs.batches[index..=index]
    }
}

/// Read the complete planner representation for inspection. Execution reads only scheduling
/// metadata and each worker opens its own job file.
pub fn read_plan(run: &Path) -> Result<Plan> {
    let StoredPlan {
        budget,
        layout,
        estimated_singleton_rows,
        manifest,
        batches,
        nodes,
        inventory,
        assumed,
        excluded,
        cycle_splits,
        jobs,
    } = load(run)?;
    ensure!(jobs.batches.len() == batches.len(), "batch job count");
    let mut pieces = std::collections::BTreeMap::new();
    let mut prunes = std::collections::BTreeMap::new();
    for (i, id) in jobs.joins {
        let job: JoinJob = id.read(run)?;
        if let Some(prune) = job.prune {
            prunes.insert(i, prune.read(run)?);
        }
    }
    let batches = batches
        .into_iter()
        .zip(jobs.batches)
        .enumerate()
        .map(|(i, (batch, id))| {
            let job: BatchJob = id.read(run)?;
            job.check_layout(budget, layout)?;
            let link: LinkData<Vec<ImportPath>, Vec<Step>> = job.link.openings(run)?;
            ensure!(
                batch.piece.is_some() == job.piece.is_some()
                    && batch.kernel_shape == job.kernel_shape,
                "cut job metadata"
            );
            if let (Some(info), Some(piece)) = (batch.piece, job.piece) {
                pieces.insert(
                    i,
                    pieces::Materialized {
                        archive: None,
                        certificate: Some(piece.source.certificate(run)?),
                        cost: info.cost,
                        logical_batch: info.logical_batch,
                        imports: piece.imports,
                        exports: piece.exports,
                    },
                );
            }
            let leaves = job
                .export_payloads
                .iter()
                .map(|&[a, b, c]| {
                    h::leaf(&h::core(
                        &h::from_u32s(a),
                        &h::from_u32s(b),
                        &h::from_u32s(c),
                    ))
                })
                .collect::<Vec<_>>();
            let export_tree = h::to_u32s(&h::leaf_tree(&leaves));
            Ok(Batch {
                units: batch.units,
                indices: batch.indices,
                rows: batch.rows,
                estimate_mib: batch.estimate_mib,
                kernel_shape: batch.kernel_shape,
                extended_recording: job.extended_recording,
                export_leaves: leaves.iter().map(h::to_u32s).collect(),
                export_tree,
                export_payloads: job.export_payloads,
                before: job.before,
                after: job.after,
                anchor: link.anchor,
                anchor_path: link.anchor_path,
                append: link.append,
                imports: link.imports,
            })
        })
        .collect::<Result<_>>()?;
    Ok(Plan {
        budget,
        layout,
        estimated_singleton_rows,
        manifest,
        batches,
        nodes,
        inventory,
        assumed,
        excluded,
        pieces,
        prunes,
        cycle_splits,
    })
}
