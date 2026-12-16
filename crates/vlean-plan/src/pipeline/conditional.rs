//! Run-local speculation for ordinary kernels. Only placement can adopt a proof.
use super::{certificates, commitments, jobs, BatchJob, Id, Job, KernelProof};
use crate::{cut::KernelShape, Budget, Words};
use eyre::{ensure, Result};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf},
};
use vlean_hash as h;

pub(super) const STAGE: &str = "conditional-kernel";
pub(super) const SLOTS: usize = 8;
pub(super) const STAGED_BYTES: u64 = 1 << 30;
const PROOF_BYTES: u64 = 64 << 20;
const DISK_HEADROOM: u64 = 2 << 30;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(super) struct Offer {
    pub(super) recording: String,
    pub(super) job: Descriptor,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(super) struct Descriptor {
    pub(super) key: String,
    pub(super) rows: u64,
    pub(super) shape: KernelShape,
    budget: Budget,
    roots: [Words; 2],
    binding: [u8; 32],
    verifier: Words,
    certificate: [u8; 32],
    bytes: u64,
    // This descriptor supports whole ordinary certificates only. Cut pieces
    // require their own archive and occurrence validation on the placed path.
}

impl Descriptor {
    fn validate(&self, run: &Path) -> Result<()> {
        let [a, b] = [super::digest(self.roots[0])?, super::digest(self.roots[1])?];
        ensure!(
            self.key == certificates::key(&a, &b),
            "conditional certificate key"
        );
        ensure!(
            certificates::binding(run)? == Some(self.binding),
            "conditional run binding"
        );
        ensure!(
            self.rows > 0 && self.rows <= self.budget.rows,
            "conditional row count"
        );
        ensure!(
            self.bytes > 0 && self.bytes <= certificates::CERTIFICATE_LIMIT,
            "conditional certificate size"
        );
        ensure!(
            self.shape.gkr_leaves.is_power_of_two(),
            "conditional trace shape"
        );
        self.budget.check_shape(self.shape)
    }

    pub(super) fn uses_budget(&self, budget: Budget) -> bool {
        self.budget.rows == budget.rows && self.budget.memory_mib == budget.memory_mib
    }

    pub(super) fn reservation(&self) -> u64 {
        self.bytes + PROOF_BYTES
    }

    fn matches_check(&self, check: &certificates::Check) -> bool {
        check.key == self.key
            && check.binding == Some(self.binding)
            && check.digest == self.certificate
            && check.bytes == self.bytes
            && check.rows == self.rows
    }

    pub(super) fn matches_batch(&self, run: &Path, job: &BatchJob) -> bool {
        job.piece.is_none()
            && self.key == job.key
            && self.roots == [job.import_root, job.export_root]
            && self.uses_budget(job.budget)
            && self.rows == job.rows
            && Some(self.shape) == job.kernel_shape
            && certificates::open_check(&job.certificate_path(run))
                .is_ok_and(|check| self.matches_check(&check))
    }
}

fn root(run: &Path) -> PathBuf {
    run.join("conditional-kernels")
}

fn slot(run: &Path, ticket: usize) -> PathBuf {
    root(run).join(ticket.to_string())
}

pub(super) fn clear(run: &Path) -> Result<()> {
    certificates::Candidates::discard(&root(run))
}

pub(super) fn has_disk(run: &Path) -> bool {
    crate::select::storage_headroom(run).is_some_and(|b| b >= DISK_HEADROOM + STAGED_BYTES)
}

pub(super) struct Staged {
    dir: PathBuf,
    pub(super) id: Id,
}

impl Staged {
    pub(super) fn adopt(&self, run: &Path, placed: &BatchJob) -> Result<()> {
        let dest = placed.kernel_path(run);
        fs::create_dir_all(dest.parent().unwrap())?;
        // The worker completed, checked both public commitments and verified
        // the STARK for the pinned key. The link still authenticates its paths
        // and verifies K under the existing recursive key.
        fs::rename(self.dir.join("proof"), dest)?;
        Ok(())
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        if let Err(error) = certificates::Candidates::discard(&self.dir) {
            eprintln!("cannot discard conditional kernel scratch: {error:#}");
        }
    }
}

impl Offer {
    pub(super) fn stage(&self, run: &Path, ticket: usize) -> Result<Staged> {
        self.job.validate(run)?;
        ensure!(
            self.recording.len() == 64 && self.recording.bytes().all(|b| b.is_ascii_hexdigit()),
            "invalid recording checkpoint key"
        );
        let version: String = self
            .job
            .binding
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let source = run
            .join("certificates/recordings")
            .join(version)
            .join(&self.recording)
            .join(format!("{}.bin", self.job.key));
        ensure!(
            self.job.matches_check(&certificates::open_check(&source)?),
            "conditional certificate sidecar changed"
        );
        let dir = slot(run, ticket);
        fs::create_dir_all(root(run))?;
        fs::create_dir(&dir)?;
        let result = (|| {
            let dest = dir.join("certificate.bin");
            // Keep the witness alive while the planner moves on, refills or
            // prunes its checkpoints. A hard-link failure drops this offer.
            fs::hard_link(source, &dest)?;
            let meta = fs::symlink_metadata(&dest)?;
            ensure!(
                meta.is_file() && meta.len() == self.job.bytes,
                "invalid staged witness"
            );
            jobs::json(&dir, &self.job)
        })();
        match result {
            Ok(id) => Ok(Staged { dir, id }),
            Err(error) => {
                certificates::Candidates::discard(&dir)?;
                Err(error)
            }
        }
    }
}

impl certificates::Candidates {
    /// Offer a checked ordinary recording while its eventual placement is
    /// unknown. Invoke at recorder completion, before readiness or refill.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn offer_kernel(
        &self,
        indices: &[usize],
        cap: u64,
        budget: Budget,
        imports: &[Words],
        exports: &[Words],
        rows: u64,
        shape: KernelShape,
        verifier: Words,
    ) {
        let offer = (|| -> Result<Option<Offer>> {
            let (a, b) = commitments(
                &imports
                    .iter()
                    .copied()
                    .map(h::from_u32s)
                    .collect::<Vec<_>>(),
                &exports
                    .iter()
                    .copied()
                    .map(h::from_u32s)
                    .collect::<Vec<_>>(),
            )?;
            let key = certificates::key(&a, &b);
            let dir = self.recording(indices, cap);
            let dest = dir.join(format!("{key}.bin"));
            let Ok(check) = certificates::open_check(&dest) else {
                return Ok(None);
            };
            let Some(binding) = check.binding else {
                return Ok(None);
            };
            if check.key != key || check.rows != rows {
                return Ok(None);
            }
            Ok(Some(Offer {
                recording: dir.file_name().unwrap().to_string_lossy().into_owned(),
                job: Descriptor {
                    key,
                    rows,
                    shape,
                    budget,
                    roots: [h::to_u32s(&a), h::to_u32s(&b)],
                    binding,
                    verifier,
                    certificate: check.digest,
                    bytes: check.bytes,
                },
            }))
        })();
        if let Ok(Some(offer)) = offer {
            println!(
                "{}",
                serde_json::json!({"event": "plan_conditional_kernel", "offer": offer})
            );
        }
    }
}

pub(super) fn worker(run: &Path, ticket: usize, mib: u64, id: &Id, timings: &Job) -> Result<bool> {
    let dir = slot(run, ticket);
    let job: Descriptor = timings.measure("descriptor_read", || id.read(&dir))?;
    job.validate(run)?;
    ensure!(
        mib > 0 && mib <= job.budget.memory_mib,
        "conditional scope outside plan budget"
    );
    let proof = KernelProof {
        roots: job.roots,
        budget: job.budget,
        shape: Some(job.shape),
        verifier: Some(job.verifier),
        max_bytes: PROOF_BYTES,
    };
    proof.prove(&dir.join("proof"), ticket, timings, || {
        let cert = certificates::read_checked(&dir.join("certificate.bin"), |digest, bytes| {
            (digest, bytes) == (job.certificate, job.bytes)
        })?;
        ensure!(
            cert.rules.len() as u64 == job.rows,
            "conditional certificate rows differ"
        );
        Ok(cert)
    })
}
