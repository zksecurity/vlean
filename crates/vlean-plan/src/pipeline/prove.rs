//! Prove a saved plan one worker at a time. Parallelism stays inside each proof.
use super::{
    certificate_path, certificates, prune_certificates, BatchJob, CertificateFailure, Id, JoinJob,
    Scopes, StoredPlan,
};
use crate::{timing::RunTimings, Budget};
use eyre::{ensure, eyre, Result, WrapErr};
use std::{
    fs,
    sync::atomic::{AtomicBool, Ordering},
    time::Instant,
};

const RECURSION_CAP: u64 = 10_240;

static INTERRUPTED: AtomicBool = AtomicBool::new(false);

extern "C" fn interrupt(_: libc::c_int) {
    INTERRUPTED.store(true, Ordering::Relaxed);
}

pub(super) fn check_interrupted() -> Result<()> {
    ensure!(
        !INTERRUPTED.load(Ordering::Relaxed),
        "proof run interrupted"
    );
    Ok(())
}

pub(super) struct Signals([libc::sigaction; 2], usize);

impl Signals {
    const SIGNALS: [libc::c_int; 2] = [libc::SIGINT, libc::SIGTERM];

    pub(super) fn install() -> Result<Self> {
        INTERRUPTED.store(false, Ordering::Relaxed);
        let mut previous = Self(unsafe { std::mem::zeroed() }, 0);
        for (i, signal) in Self::SIGNALS.into_iter().enumerate() {
            let mut action: libc::sigaction = unsafe { std::mem::zeroed() };
            action.sa_sigaction = interrupt as *const () as usize;
            if unsafe { libc::sigaction(signal, &action, &mut previous.0[i]) } != 0 {
                return Err(std::io::Error::last_os_error().into());
            }
            previous.1 += 1;
        }
        Ok(previous)
    }
}

impl Drop for Signals {
    fn drop(&mut self) {
        for (i, signal) in Self::SIGNALS.into_iter().take(self.1).enumerate() {
            unsafe { libc::sigaction(signal, &self.0[i], std::ptr::null_mut()) };
        }
    }
}

fn override_value<T: std::str::FromStr + Default + PartialEq>(name: &str) -> Result<Option<T>> {
    match std::env::var(name) {
        Ok(value) => Ok(Some(
            value
                .parse::<T>()
                .ok()
                .filter(|v| *v != T::default())
                .ok_or_else(|| eyre!("{name} must be a positive integer"))?,
        )),
        Err(std::env::VarError::NotPresent) => Ok(None),
        Err(error) => Err(error).wrap_err_with(|| format!("read {name}")),
    }
}

impl Scopes<'_> {
    /// Host and slice memory available to one worker.
    fn machine_mib(&self) -> Result<u64> {
        let meminfo = fs::read_to_string("/proc/meminfo")?;
        let available: u64 = meminfo
            .lines()
            .find_map(|line| line.strip_prefix("MemAvailable:"))
            .and_then(|line| line.split_whitespace().next())
            .ok_or_else(|| eyre!("missing MemAvailable"))?
            .parse()?;
        let mib = (available / 1024)
            .saturating_sub(768)
            .min(
                self.slice
                    .as_ref()
                    .map_or(u64::MAX, |(_, m)| m.saturating_sub(1536)),
            )
            .min(override_value::<u64>("VLEAN_MACHINE_MEMORY_MIB")?.unwrap_or(u64::MAX));
        ensure!(mib > 0, "no machine memory available for proof workers");
        Ok(mib)
    }

    /// Run the planner to completion in its own scope.
    pub(crate) fn plan(&self, stage: &str) -> Result<()> {
        let machine = self.machine_mib()?;
        let suggest = (machine.saturating_sub(6144) / 2).saturating_mul(1024) / 25;
        if suggest >= 10_000 {
            eprintln!(
                "Suggested --rows for this machine: {}",
                suggest / 10_000 * 10_000
            );
        }
        self.launch(stage, 0, recording_mib(machine)?)
    }

    fn launch_job(
        &self,
        kind: &str,
        i: usize,
        mib: u64,
        batch_mib: Option<u64>,
        job: &Id,
    ) -> Result<()> {
        eprintln!(
            "{}",
            serde_json::json!({"event": "job_start", "stage": kind, "index": i, "memory_mib": mib})
        );
        self.launch_with(kind, i, mib, batch_mib, Some(job))
    }

    fn repair_certificate(&self, plan: &StoredPlan, i: usize, machine: u64) -> Result<()> {
        let id = &plan.jobs.batches[i];
        let job: BatchJob = id.read(self.run)?;
        let mib = if job.needs_extended_repair() {
            recording_mib(machine)?
        } else {
            plan.budget.memory_mib.min(machine)
        };
        self.launch_job("certificate", i, mib, None, id)
    }

    fn prove_kernel(&self, plan: &StoredPlan, i: usize, machine: u64) -> Result<()> {
        self.launch_job(
            "kernel",
            i,
            plan.budget.memory_mib.min(machine),
            Some(plan.batches[i].estimate_mib),
            &plan.jobs.batches[i],
        )
    }

    /// Check every job descriptor before the first proof starts.
    fn check_descriptors(&self, plan: &StoredPlan) -> Result<()> {
        plan.validate()?;
        for (index, (b, id)) in plan.batches.iter().zip(&plan.jobs.batches).enumerate() {
            let descriptor: BatchJob = id.read(self.run)?;
            ensure!(
                descriptor.index == index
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
    pub(crate) fn prove(&self, plan: &StoredPlan, timings: &mut RunTimings) -> Result<()> {
        check_interrupted()?;
        let machine = self.machine_mib()?;
        self.check_descriptors(plan)?;
        if let Err(error) = prune_certificates(plan, self.run) {
            eprintln!("cannot prune unreferenced certificates: {error:#}");
        }
        let binding = certificates::binding(self.run)?;
        let recursive = RECURSION_CAP.min(machine);
        let start = Instant::now();
        let progress = |proved: usize, joins: usize| {
            eprintln!(
                "{}",
                serde_json::json!({"event": "prove_progress", "planned": plan.batches.len(),
                    "proved": proved, "joins": joins, "seconds": start.elapsed().as_secs_f64()})
            );
        };
        for (i, b) in plan.batches.iter().enumerate() {
            let certificate = certificate_path(self.run, b.certificate_key());
            let saved = match &b.piece {
                Some(piece) => piece.source.check_file(&certificate).is_ok(),
                None => certificates::matches_check(&certificate, plan.budget.rows, binding),
            };
            if !saved {
                timings.job("certificate", || self.repair_certificate(plan, i, machine))?;
            }
            match timings.job("kernel", || self.prove_kernel(plan, i, machine)) {
                Err(error) if error.is::<CertificateFailure>() => {
                    eprintln!("repairing the certificate of batch {i} after {error:#}");
                    timings.job("certificate", || self.repair_certificate(plan, i, machine))?;
                    timings.job("kernel", || self.prove_kernel(plan, i, machine))?;
                }
                result => result?,
            }
            timings.job("link", || {
                self.launch_job("link", i, recursive, None, &plan.jobs.batches[i])
            })?;
            progress(i + 1, 0);
        }
        for (done, i) in plan.joins().enumerate() {
            timings.job("join", || {
                self.launch_job("join", i, recursive, None, &plan.jobs.joins[&i])
            })?;
            progress(plan.batches.len(), done + 1);
        }
        Ok(())
    }

    /// Record and prove one batch again in fresh workers.
    pub(crate) fn retry_kernel(&self, plan: &StoredPlan, i: usize) -> Result<()> {
        check_interrupted()?;
        let machine = self.machine_mib()?;
        let batch = &plan.batches[i];
        if batch.piece.is_none() {
            certificates::cache_directory_exists(&self.run.join("certificates"))?;
            let dest = certificate_path(self.run, &batch.key);
            certificates::remove_file(&dest)?;
            certificates::remove_file(&dest.with_extension("check"))?;
            self.repair_certificate(plan, i, machine)?;
        }
        self.prove_kernel(plan, i, machine)
    }
}

/// Recording can use the machine allowance independently of the plan's budget.
fn recording_mib(machine: u64) -> Result<u64> {
    Ok(machine.min(override_value::<u64>("VLEAN_RECORD_MEMORY_MIB")?.unwrap_or(u64::MAX)))
}

#[cfg(test)]
mod tests {
    use super::{check_interrupted, Signals, INTERRUPTED};
    use std::sync::atomic::Ordering;

    #[test]
    fn an_interrupt_between_stages_is_sticky() {
        let _signals = Signals::install().unwrap();
        assert!(check_interrupted().is_ok());
        assert_eq!(unsafe { libc::raise(libc::SIGINT) }, 0);
        assert!(check_interrupted().is_err());
        assert!(check_interrupted().is_err());
        INTERRUPTED.store(false, Ordering::Relaxed);
    }
}
