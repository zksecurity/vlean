//! Prove a saved plan in this process, one job at a time. Parallelism stays inside each proof.
use super::{
    certificate, certificate_path, certificates, join, kernel, link, prune_certificates, BatchJob,
    CertificateFailure, JoinJob, StoredPlan,
};
use crate::{
    timing::{Job, RunTimings},
    Budget,
};
use eyre::{ensure, Result};
use std::{path::Path, time::Instant};

/// The export, work directory and saved plan of a proof run. The caller holds the run lock.
pub(crate) struct Prover<'a> {
    pub(crate) input: &'a Path,
    pub(crate) run: &'a Path,
    pub(crate) plan: &'a StoredPlan,
}

fn job(
    stage: &'static str,
    i: usize,
    timings: &mut RunTimings,
    run: impl FnOnce(&Job) -> Result<bool>,
) -> Result<()> {
    timings.job(stage, || Job::run(stage, i, run)).map(|_| ())
}

impl Prover<'_> {
    fn certificate(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.batches[i];
        job("certificate", i, timings, |job| {
            certificate(self.input, self.run, id, i, job)
        })
    }

    fn kernel(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.batches[i];
        job("kernel", i, timings, |job| kernel(self.run, id, i, job))
    }

    fn link(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.batches[i];
        job("link", i, timings, |job| link(self.run, id, i, job))
    }

    fn join(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.joins[&i];
        job("join", i, timings, |job| join(self.run, id, i, job))
    }

    /// Check every job descriptor before the first proof starts.
    fn check_descriptors(&self) -> Result<()> {
        let plan = self.plan;
        plan.validate()?;
        for (index, (b, id)) in plan.batches.iter().zip(&plan.jobs.batches).enumerate() {
            let descriptor: BatchJob = id.read(self.run)?;
            ensure!(
                descriptor.index == index
                    && descriptor.budget.rows == plan.budget.rows
                    && descriptor.budget.memory_mib == plan.budget.memory_mib
                    && descriptor.rows == b.rows
                    && descriptor.estimate_mib == b.estimate_mib
                    && descriptor.kernel_shape == b.kernel_shape
                    && b.kernel_shape.is_none_or(|shape| {
                        shape.gkr_leaves.is_power_of_two()
                            && Budget::padded_mib(shape.padded_cells) == b.estimate_mib
                    }),
                "invalid batch cost for job {index}"
            );
        }
        for i in plan.joins() {
            let _: JoinJob = plan.jobs.joins[&i].read(self.run)?;
        }
        Ok(())
    }

    /// Prove every batch and then every join of a saved plan, in stored order.
    /// A K failure therefore always names the lowest failing batch.
    pub(crate) fn prove(&self, timings: &mut RunTimings) -> Result<()> {
        let plan = self.plan;
        self.check_descriptors()?;
        if let Err(error) = prune_certificates(plan, self.run) {
            eprintln!("cannot prune unreferenced certificates: {error:#}");
        }
        let binding = certificates::binding(self.run)?;
        let start = Instant::now();
        let progress = |proved: usize, joins: usize| {
            eprintln!(
                "{}",
                serde_json::json!({"event": "prove_progress", "planned": plan.batches.len(),
                    "proved": proved, "joins": joins, "seconds": start.elapsed().as_secs_f64()})
            );
        };
        for (i, b) in plan.batches.iter().enumerate() {
            let path = certificate_path(self.run, b.certificate_key());
            let saved = match &b.piece {
                Some(piece) => piece.source.check_file(&path).is_ok(),
                None => certificates::matches_check(&path, plan.budget.rows, binding),
            };
            if !saved {
                self.certificate(i, timings)?;
            }
            match self.kernel(i, timings) {
                Err(error) if error.is::<CertificateFailure>() => {
                    eprintln!("repairing the certificate of batch {i} after {error:#}");
                    self.certificate(i, timings)?;
                    self.kernel(i, timings)?;
                }
                result => result?,
            }
            self.link(i, timings)?;
            progress(i + 1, 0);
        }
        for (done, i) in plan.joins().enumerate() {
            self.join(i, timings)?;
            progress(plan.batches.len(), done + 1);
        }
        Ok(())
    }

    /// Record and prove one batch again.
    pub(crate) fn retry_kernel(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let batch = &self.plan.batches[i];
        if batch.piece.is_none() {
            certificates::cache_directory_exists(&self.run.join("certificates"))?;
            let dest = certificate_path(self.run, &batch.key);
            certificates::remove_file(&dest)?;
            certificates::remove_file(&dest.with_extension("check"))?;
            self.certificate(i, timings)?;
        }
        self.kernel(i, timings)
    }
}
