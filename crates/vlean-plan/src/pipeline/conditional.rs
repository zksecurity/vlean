//! Run-local speculation for whole kernels. Only placement can adopt a proof.
use super::{certificates, commitments, jobs, speculation::Disk, BatchJob, Id, Job, KernelProof};
use crate::{
    cut::KernelShape,
    select::{choose_layout, LayoutTier},
    Budget, LayoutPolicy, Words,
};
use eyre::{ensure, Result};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
};
use vlean_hash as h;

pub(crate) const CONDITIONAL_DIRECTORY: &str = "conditional-kernels";
pub(super) const STAGE: &str = "conditional-kernel";
pub(super) const SLOTS: usize = 8;
pub(super) const PROOF_BYTES: u64 = 64 << 20;
pub(super) const LEGACY_STAGED_BYTES: u64 = 1 << 30;

pub(super) fn legacy_headroom(run: &Path) -> bool {
    crate::select::storage_headroom(run).is_some_and(|b| b >= (1 << 30) + LEGACY_STAGED_BYTES)
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(super) struct Offer {
    pub(super) recording: String,
    pub(super) job: Descriptor,
}

/// Whole certificates only. Cut pieces keep their archive and
/// occurrence validation on the placed path.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub(super) struct Descriptor {
    pub(super) key: String,
    pub(super) rows: u64,
    pub(super) shape: KernelShape,
    budget: Budget,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    layout: Option<LayoutPolicy>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) tier: Option<LayoutTier>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    indices: Vec<usize>,
    roots: [Words; 2],
    binding: [u8; 32],
    verifier: Words,
    certificate: [u8; 32],
    bytes: u64,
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
            self.shape.interaction_slots > 0 && self.shape.gkr_leaves.is_power_of_two(),
            "conditional trace shape"
        );
        self.effective_budget()?.check_shape(self.shape)
    }

    pub(super) fn uses_layout(&self, budget: Budget, layout: Option<LayoutPolicy>) -> bool {
        self.budget == budget && self.layout == layout
    }

    pub(super) fn effective_budget(&self) -> Result<Budget> {
        let Some(policy) = self.layout else {
            ensure!(
                self.tier.is_none() && self.indices.is_empty(),
                "unexpected legacy conditional layout"
            );
            return Ok(self.budget);
        };
        policy.validate(self.budget)?;
        ensure!(
            !self.indices.is_empty(),
            "missing conditional admission units"
        );
        let tier = choose_layout(
            self.indices.len(),
            false,
            self.rows,
            self.shape,
            self.budget,
            self.layout,
        )?;
        ensure!(
            self.tier == Some(tier),
            "conditional tier differs from the measured layout"
        );
        Ok(tier.budget(self.budget, self.layout))
    }

    pub(super) fn legacy_reservation(&self) -> u64 {
        self.bytes.saturating_add(PROOF_BYTES + 4096)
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
            && self.uses_layout(job.budget, job.layout)
            && self.tier == job.tier
            && (self.layout.is_none() || self.indices == job.indices)
            && self.rows == job.rows
            && Some(self.shape) == job.kernel_shape
            && certificates::open_check(&job.certificate_path(run))
                .is_ok_and(|check| self.matches_check(&check))
    }
}

fn root(run: &Path) -> PathBuf {
    run.join(CONDITIONAL_DIRECTORY)
}

fn slot(run: &Path, ticket: usize) -> PathBuf {
    root(run).join(ticket.to_string())
}

pub(super) fn clear(run: &Path) -> Result<()> {
    certificates::Candidates::discard(&root(run))
}

// Do not admit additional work after a scratch cleanup failed.
pub(super) fn scratch_matches(run: &Path, tracked: usize) -> bool {
    match fs::read_dir(root(run)) {
        Ok(entries) => entries.count() == tracked,
        Err(error) => error.kind() == std::io::ErrorKind::NotFound && tracked == 0,
    }
}

pub(super) struct Staged {
    dir: PathBuf,
    pub(super) id: Id,
    witness: fs::Metadata,
}

impl Staged {
    pub(super) fn matches_witness(&self, run: &Path, placed: &BatchJob) -> bool {
        fs::symlink_metadata(placed.certificate_path(run)).is_ok_and(|meta| {
            meta.is_file()
                && meta.dev() == self.witness.dev()
                && meta.ino() == self.witness.ino()
                && meta.len() == self.witness.len()
                && meta.mtime() == self.witness.mtime()
                && meta.mtime_nsec() == self.witness.mtime_nsec()
        })
    }

    pub(super) fn adopt(&self, run: &Path, placed: &BatchJob) -> Result<()> {
        let _disk = Disk::lock(run)?;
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
        let run = self.dir.parent().unwrap().parent().unwrap();
        let _disk = Disk::lock(run);
        if let Err(error) = certificates::Candidates::discard(&self.dir) {
            eprintln!("cannot discard conditional kernel scratch: {error:#}");
        }
    }
}

impl Offer {
    pub(super) fn stage(&self, run: &Path, ticket: usize) -> Result<Option<Staged>> {
        self.stage_with_link(run, ticket, |source, dest| fs::hard_link(source, dest))
    }

    fn stage_with_link(
        &self,
        run: &Path,
        ticket: usize,
        link: impl FnOnce(&Path, &Path) -> std::io::Result<()>,
    ) -> Result<Option<Staged>> {
        self.job.validate(run)?;
        ensure!(
            certificates::is_key(&self.recording),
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
        let disk = Disk::lock(run)?;
        ensure!(
            self.job.matches_check(&certificates::open_check(&source)?),
            "conditional certificate sidecar changed"
        );
        let witness = fs::symlink_metadata(&source)?;
        ensure!(
            witness.is_file() && witness.len() == self.job.bytes,
            "invalid conditional witness"
        );
        let descriptor = serde_json::to_vec(&self.job)?;
        if !disk.can_stage(&witness, descriptor.len() as u64)? {
            return Ok(None);
        }
        let dir = slot(run, ticket);
        fs::create_dir_all(root(run))?;
        fs::create_dir(&dir)?;
        let result = (|| {
            let dest = dir.join("certificate.bin");
            // Keep the witness alive while the planner moves on, refills or
            // prunes its checkpoints. A hard-link failure drops this offer.
            link(&source, &dest)?;
            let meta = fs::symlink_metadata(&dest)?;
            ensure!(
                meta.is_file()
                    && meta.dev() == witness.dev()
                    && meta.ino() == witness.ino()
                    && meta.len() == witness.len(),
                "invalid staged witness"
            );
            Ok((jobs::json(&dir, &self.job)?, meta))
        })();
        match result {
            Ok((id, witness)) => Ok(Some(Staged { dir, id, witness })),
            Err(error) => {
                certificates::Candidates::discard(&dir)?;
                Err(error)
            }
        }
    }
}

impl certificates::Candidates {
    /// Offer a checked whole recording while its eventual placement is
    /// unknown. Invoke at recorder completion, before readiness or refill.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn offer_kernel(
        &self,
        indices: &[usize],
        cap: u64,
        budget: Budget,
        layout: Option<LayoutPolicy>,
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
            let tier = layout
                .map(|_| choose_layout(indices.len(), false, rows, shape, budget, layout))
                .transpose()?;
            Ok(Some(Offer {
                recording: dir.file_name().unwrap().to_string_lossy().into_owned(),
                job: Descriptor {
                    key,
                    rows,
                    shape,
                    budget,
                    layout,
                    tier,
                    indices: layout.map_or_else(Vec::new, |_| indices.to_vec()),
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
    let binding = crate::workflow::read_binding(run)?
        .ok_or_else(|| eyre::eyre!("missing conditional run policy"))?;
    ensure!(
        job.uses_layout(binding.ceiling(), binding.layout),
        "conditional job policy differs from the run"
    );
    let budget = job.effective_budget()?;
    ensure!(
        mib > 0 && mib <= budget.memory_mib,
        "conditional scope outside plan budget"
    );
    ensure!(
        !dir.join("proof").try_exists()?,
        "conditional proof already staged"
    );
    let proof = KernelProof {
        roots: job.roots,
        budget,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{select::Source, timing::Job};
    use sha2::{Digest, Sha256};

    #[test]
    fn exact_recording_is_required_for_adoption() -> Result<()> {
        let run = std::env::temp_dir().join(format!("vlean-conditional-{}", std::process::id()));
        let _ = certificates::Candidates::discard(&run);
        fs::create_dir(&run)?;
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = certificates::Candidates::discard(&self.0);
            }
        }
        let _cleanup = Cleanup(run.clone());

        let budget = Budget {
            rows: 256,
            memory_mib: 4096,
        };
        let binding = serde_json::to_vec(&serde_json::json!({
            "software": "fixture",
            "export": "fixture",
            "initial": vlean_verify::wire::Hex::empty(),
            "rows": budget.rows,
            "memory_mib": budget.memory_mib,
        }))?;
        fs::write(run.join("binding.json"), &binding)?;
        let binding = Sha256::digest(binding).into();
        let cache = certificates::Candidates::new(&run)?;
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let cert = Source::new(&export)?.emit(&[0], 256)?;
        let checked = vlean_refcheck::check(&cert)?;
        let roots = [checked.import_chain, checked.export_root];
        let key = certificates::key(&h::from_u32s(roots[0]), &h::from_u32s(roots[1]));
        let costs = crate::cut::KernelCosts::new();
        let shape = costs.measure(&cert)?.shape().unwrap();
        let rows = cert.rules.len() as u64;
        let checkpoint = cache.recording(&[0], budget.rows);
        cache.write_at(&checkpoint, &key, &cert)?;
        cache.remember_recording(&[0], budget.rows, Some(&key), &"checked fixture");
        let path = checkpoint.join(format!("{key}.bin"));
        let check = certificates::open_check(&path)?;
        let recording_bytes = check.bytes
            + fs::metadata(path.with_extension("check"))?.len()
            + fs::metadata(checkpoint.join("result"))?.len();
        assert_eq!(
            cache.retain_recording(&[0], budget.rows, key.clone(), rows)?,
            Some(recording_bytes)
        );
        let offer = Offer {
            recording: checkpoint
                .file_name()
                .unwrap()
                .to_string_lossy()
                .into_owned(),
            job: Descriptor {
                key: key.clone(),
                rows,
                shape,
                budget,
                layout: None,
                tier: None,
                indices: vec![],
                roots,
                binding,
                verifier: costs.verifier_pin(),
                bytes: check.bytes,
                certificate: check.digest,
            },
        };
        let mut batch = BatchJob {
            index: 0,
            budget,
            layout: None,
            tier: None,
            rows,
            estimate_mib: Budget::padded_mib(shape.padded_cells),
            kernel_shape: Some(shape),
            extended_recording: false,
            key: key.clone(),
            indices: vec![0],
            initial: Id(String::new()),
            source_exports: vec![],
            imports: vec![],
            export_payloads: vec![],
            import_root: roots[0],
            export_root: roots[1],
            before: [0; 8],
            after: [0; 8],
            link: Id(String::new()),
            piece: None,
        };
        assert!(!offer.job.matches_batch(&run, &batch));
        let bytes = || Disk::lock(&run)?.bytes();
        for error in [libc::EXDEV, libc::ENOSPC] {
            let refused = offer.stage_with_link(&run, 0, |_, _| {
                Err(std::io::Error::from_raw_os_error(error))
            });
            assert!(refused.is_err());
            assert!(!slot(&run, 0).exists());
            assert_eq!(bytes()?, recording_bytes);
            assert!(path.exists());
        }

        // Fill the allowance with parked archives while leaving physical
        // space free. The recording still becomes an ordinary batch input.
        let archives: Vec<_> = (0..20).map(|i| format!("{i:064x}")).collect();
        fs::create_dir(run.join("jobs"))?;
        let archive_bytes =
            super::super::speculation::ALLOWANCE - recording_bytes - PROOF_BYTES / 2;
        for archive in &archives {
            let file = fs::File::create(run.join("jobs").join(archive))?;
            file.set_len(archive_bytes / archives.len() as u64)?;
        }
        cache.remember_recording(&[1], budget.rows, None, &"cut fixture");
        assert!(cache.retain_cut(&[1], budget.rows, archives)?.is_some());
        assert!(offer.stage(&run, 0)?.is_none());
        assert!(!slot(&run, 0).exists());
        assert_eq!(certificates::open_check(&path)?.digest, check.digest);
        assert!(cache
            .read_recording::<String>(&[0], budget.rows, budget.rows)?
            .is_some());
        cache.discard_recording(&[1], budget.rows);

        let staged = offer.stage(&run, 0)?.expect("space for the test proof");
        let descriptor_bytes = serde_json::to_vec(&offer.job)?.len() as u64;
        assert_eq!(bytes()?, recording_bytes + descriptor_bytes + PROOF_BYTES);
        // A successful worker's reserved cap reconciles to the proof it writes.
        let proof = staged.dir.join("proof");
        fs::write(&proof, b"artifact")?;
        assert_eq!(bytes()?, recording_bytes + descriptor_bytes + 8);
        fs::remove_file(proof)?;
        assert!(cache.accept_recording(&[0], budget.rows, &key)?);
        assert_eq!(bytes()?, check.bytes + descriptor_bytes + PROOF_BYTES);
        cache.discard_recording(&[0], budget.rows);
        assert!(staged.dir.join("certificate.bin").is_file());
        assert!(offer.job.matches_batch(&run, &batch));
        assert!(staged.matches_witness(&run, &batch));
        assert!(!batch.kernel_path(&run).exists());

        batch.export_root[0] ^= 1;
        assert!(!offer.job.matches_batch(&run, &batch));
        batch.export_root = roots[1];
        batch.rows += 1;
        assert!(!offer.job.matches_batch(&run, &batch));
        batch.rows = rows;
        batch.kernel_shape = None;
        assert!(!offer.job.matches_batch(&run, &batch));
        batch.kernel_shape = Some(shape);
        batch.piece = Some(super::super::jobs::PieceJob {
            source: Id(key.clone()),
            imports: vec![],
            exports: vec![],
        });
        assert!(!offer.job.matches_batch(&run, &batch));
        batch.piece = None;
        let mut different = offer.job.clone();
        different.certificate[0] ^= 1;
        assert!(!different.matches_batch(&run, &batch));
        assert!(worker(&run, 0, budget.memory_mib + 1, &staged.id, &Job::start()).is_err());
        let mut wrong_pin = offer.job.clone();
        wrong_pin.verifier[0] ^= 1;
        let id = jobs::json(&staged.dir, &wrong_pin)?;
        let err = worker(&run, 0, budget.memory_mib, &id, &Job::start()).unwrap_err();
        assert!(err.to_string().contains("verifying key"));
        fs::write(staged.dir.join("certificate.bin"), b"damaged")?;
        assert!(!staged.matches_witness(&run, &batch));
        let err = worker(&run, 0, budget.memory_mib, &staged.id, &Job::start()).unwrap_err();
        assert!(format!("{err:#}").contains("checksum"));
        fs::write(run.join("binding.json"), b"different run")?;
        assert!(offer.job.validate(&run).is_err());
        assert!(!staged.dir.join("proof").exists());
        drop(staged);
        assert!(!slot(&run, 0).exists());
        assert_eq!(bytes()?, 0);

        fs::create_dir_all(slot(&run, 1))?;
        fs::write(slot(&run, 1).join("proof"), b"abandoned")?;
        let _lock = super::super::lock_run(&run)?;
        assert!(!root(&run).exists());
        Ok(())
    }
}
