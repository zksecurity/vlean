//! Run a frozen plan's recursive proof tree with one set of host keys.
use super::{
    certificates, join_proof, link_proof, scope_directory, stark, Job, JoinJob, KernelRun,
};
use eyre::{ensure, Result, WrapErr};
use openvm_stark_backend::{proof::Proof, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use std::{path::Path, sync::Arc, time::Instant};
use vlean_circuit::{Engine, KernelCircuit, SC};
use vlean_join::JoinKey;
use vlean_link::LinkKey;
use vlean_prove::{Boundary, Mode};

/// A device backend returns unverified proofs. The caller owns statement checks,
/// CPU verification, file naming and atomic publication.
pub trait RecursiveProver {
    fn link(
        &mut self,
        index: usize,
        key: &LinkKey,
        child: &Proof<SC>,
        boundary: &Boundary<'_>,
        timings: &Job,
    ) -> Result<Proof<SC>>;
    fn join(
        &mut self,
        index: usize,
        key: &JoinKey,
        children: &[Proof<SC>],
        mode: Mode<'_>,
        timings: &Job,
    ) -> Result<Proof<SC>>;
}

fn regular(path: &Path) -> Result<()> {
    match path.symlink_metadata() {
        Ok(meta) => ensure!(meta.is_file(), "expected a regular proof file at {path:?}"),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.into()),
    }
    Ok(())
}

impl KernelRun {
    fn join_job(&self, index: usize) -> Result<JoinJob> {
        let n = &self.plan.nodes[index];
        let job: JoinJob = self.plan.jobs.joins[&index].read(&self.run)?;
        ensure!(
            job.index == index
                && job.layer == n.layer
                && n.batch.is_none()
                && job.before == n.before
                && job.after == n.after
                && (1..=2).contains(&job.children.len())
                && job.children.len() == n.children.len(),
            "join {index} differs from plan"
        );
        for (c, &i) in job.children.iter().zip(&n.children) {
            let child = &self.plan.nodes[i];
            ensure!(
                c.index == child.batch.unwrap_or(i)
                    && c.layer == child.layer
                    && c.after == child.after
                    && c.preview_before.is_none()
                    && job.layer == child.layer.saturating_add(1).min(2),
                "join {index} child differs from plan"
            );
        }
        Ok(job)
    }

    /// Build all Link and Join proofs in dependency order. A coordinator can run
    /// this after collecting K proofs from multiple shards.
    pub fn prove_recursion(&self, prover: &mut impl RecursiveProver) -> Result<()> {
        ensure!(
            self.assigned().len() == self.batches(),
            "recursion requires the complete plan"
        );
        let run = &self.run;
        for dir in ["links", "joins"] {
            certificates::cache_directory_exists(&run.join(dir))?;
        }
        let start = Instant::now();
        let (link, joins) = rayon::join(
            || {
                let (_, vk) = KernelCircuit::new()
                    .keygen(&Engine::new(app_params_with_100_bits_security(24)));
                LinkKey::new(Arc::new(vk))
            },
            vlean_join::generate_keys,
        );
        let (link, joins) = (link?, joins?);
        println!(
            "{}",
            serde_json::json!({"event":"recursive_keys","seconds":start.elapsed().as_secs_f64()})
        );
        let scope = scope_directory().unwrap_or_else(|_| "/sys/fs/cgroup".into());
        let mut seen = vec![false; self.batches()];
        for (i, node) in self.plan.nodes.iter().enumerate() {
            let timing = Job::start();
            let (stage, index, result) = if node.layer == 0 {
                let index = node
                    .batch
                    .filter(|&b| b < self.batches())
                    .ok_or_else(|| eyre::eyre!("invalid link {i}"))?;
                let job = timing.measure("descriptor_read", || self.job(index))?;
                ensure!(
                    !seen[index]
                        && node.children.is_empty()
                        && job.before == node.before
                        && job.after == node.after,
                    "link {index} differs from plan"
                );
                seen[index] = true;
                regular(&run.join("links").join(format!("{index}.proof")))?;
                let result = link_proof(run, &job, &timing, &link, |child, boundary| {
                    timing.measure("native_check", || stark(link.kernel(), child))?;
                    prover.link(index, &link, child, boundary, &timing)
                });
                ("link", index, result)
            } else {
                let job = timing.measure("descriptor_read", || self.join_job(i))?;
                regular(&run.join("joins").join(format!("{i}.proof")))?;
                let result = join_proof(
                    run,
                    &job,
                    "offline",
                    &timing,
                    &joins,
                    |key, children, mode, prune| {
                        let proof = prover.join(i, key, children, mode, &timing)?;
                        if let Some(prune) = prune {
                            let mut cells = 0usize;
                            for air in [43, 44] {
                                if let Some(Some(t)) = proof.trace_vdata.get(air) {
                                    ensure!(t.log_height <= 21, "prune table height");
                                    cells += (1usize << t.log_height)
                                        * key.proving_key().per_air[air]
                                            .vk
                                            .params
                                            .width
                                            .total_width();
                                }
                            }
                            ensure!(
                                cells == prune.padded_item_and_path_cells,
                                "planned prune table cost differs from proof"
                            );
                        }
                        Ok(proof)
                    },
                );
                ("join", i, result)
            };
            let mut report = timing.summary(stage, index, result.as_ref().ok().copied(), &scope);
            report["layer"] = node.layer.into();
            println!("{report}");
            result.wrap_err_with(|| format!("{stage} {index}"))?;
        }
        ensure!(seen.iter().all(|&x| x), "missing link in proof tree");
        Ok(())
    }
}
