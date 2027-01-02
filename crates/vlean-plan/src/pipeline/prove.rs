//! Prove a saved plan in this process, one job at a time. Parallelism stays inside each proof.
use super::{
    certificate, certificate_path, certificates, join, kernel, link, CertificateFailure, StoredPlan,
};
use crate::progress::RunTimings;
use eyre::Result;
use std::{path::Path, time::Instant};

/// The export, work directory and saved plan of a proof run. The caller holds the run lock and has
/// checked the job descriptors.
pub(crate) struct Prover<'a> {
    pub(crate) input: &'a Path,
    pub(crate) run: &'a Path,
    pub(crate) plan: &'a StoredPlan,
}

impl Prover<'_> {
    fn certificate(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.batches[i];
        timings.job("certificate", Some(i), || {
            certificate(self.input, self.run, id, i)
        })
    }

    fn kernel(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.batches[i];
        timings.job("kernel", Some(i), || kernel(self.run, id, i))
    }

    fn link(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.batches[i];
        timings.job("link", Some(i), || link(self.run, id, i))
    }

    fn join(&self, i: usize, timings: &mut RunTimings) -> Result<()> {
        let id = &self.plan.jobs.joins[&i];
        timings.job("join", Some(i), || join(self.run, id, i))
    }

    /// Prove every batch and then every join of a saved plan, in stored order.
    /// A K failure therefore always names the lowest failing batch. K reads a certificate only
    /// to prove, so a batch with a verified proof does not need one.
    pub(crate) fn prove(&self, timings: &mut RunTimings) -> Result<()> {
        let plan = self.plan;
        plan.validate()?;
        let start = Instant::now();
        let joins: Vec<_> = plan.joins().collect();
        let progress = |batches: usize, joined: usize| {
            eprintln!(
                "Proved {batches} of {} batches and {joined} of {} joins in {:.0} s",
                plan.batches.len(),
                joins.len(),
                start.elapsed().as_secs_f64()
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
        for (done, &i) in joins.iter().enumerate() {
            self.join(i, timings)?;
            progress(plan.batches.len(), done + 1);
        }
        Ok(())
    }

    /// Prove a batch again from a new certificate. A piece of a cut keeps its certificate: the
    /// plan names the archived bytes, and K checks their digest.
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
