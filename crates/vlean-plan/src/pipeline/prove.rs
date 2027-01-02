//! Prove a saved plan in this process, one job at a time. Parallelism stays inside each proof.
use super::{
    certificate, certificate_path, certificates, join, kernel, link, CertificateFailure, StoredPlan,
};
use crate::timing::{Job, RunTimings};
use eyre::Result;
use std::{path::Path, time::Instant};

/// The export, work directory and saved plan of a proof run. The caller holds the run lock and has
/// checked the job descriptors.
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

    /// Prove every batch and then every join of a saved plan, in stored order.
    /// A K failure therefore always names the lowest failing batch. K reads a certificate only
    /// to prove, so a batch with a verified proof does not need one.
    pub(crate) fn prove(&self, timings: &mut RunTimings) -> Result<()> {
        let plan = self.plan;
        plan.validate()?;
        let start = Instant::now();
        let progress = |proved: usize, joins: usize| {
            eprintln!(
                "{}",
                serde_json::json!({"event": "prove_progress", "planned": plan.batches.len(),
                    "proved": proved, "joins": joins, "seconds": start.elapsed().as_secs_f64()})
            );
        };
        for i in 0..plan.batches.len() {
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
