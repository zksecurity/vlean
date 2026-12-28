//! The planner and supervisor share a disk allowance for optional work.
use super::{certificates, conditional};
use eyre::{ensure, Result};
use serde::{Deserialize, Serialize};
use std::{
    collections::HashSet,
    fs::{self, File, Metadata},
    io,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
};

const HEADROOM: u64 = 1 << 30;
const RECORDING_RESERVE: u64 = certificates::CERTIFICATE_LIMIT
    + certificates::CHECK_LIMIT
    + certificates::RECORDING_RESULT_LIMIT as u64
    + 32;
// Cover two proactive singletons and two speculative groups even when each
// reaches the file cap. Free space is checked separately before dispatch.
pub(super) const ALLOWANCE: u64 = 4 * RECORDING_RESERVE + (2 << 30);
const DIRECTORY: &str = "certificates/speculation";
const RECORDINGS: &str = "recordings";

// A marker names the files the planner still needs. Conditional references
// are represented by their scratch directories, which the supervisor owns.
#[derive(Deserialize, Serialize)]
pub(super) enum Recording {
    Pending,
    Certificate(String),
    Cut(Vec<String>),
}

#[derive(Deserialize, Serialize)]
pub(super) struct Lease {
    pub(super) units: Vec<usize>,
    pub(super) cap: u64,
    pub(super) recording: Recording,
}

pub(super) struct Disk<'a> {
    run: &'a Path,
    _lock: File,
}

impl<'a> Disk<'a> {
    pub(super) fn lock(run: &'a Path) -> Result<Self> {
        let lock = Self::open_lock(run)?;
        lock.lock()?;
        Ok(Self { run, _lock: lock })
    }

    pub(super) fn try_lock(run: &'a Path) -> Result<Self> {
        let lock = Self::open_lock(run)?;
        lock.try_lock()?;
        Ok(Self { run, _lock: lock })
    }

    fn open_lock(run: &Path) -> Result<File> {
        // Open a separate file description each time, including after fork.
        let certificates = run.join("certificates");
        certificates::cache_directory_exists(&certificates)?;
        let directory = run.join(DIRECTORY);
        if !certificates::cache_directory_exists(&directory)? {
            fs::create_dir_all(&directory)?;
        }
        Ok(File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .read(true)
            .open(directory.join("lock"))?)
    }

    pub(super) fn markers(run: &Path, version: &Path) -> PathBuf {
        run.join(DIRECTORY).join(RECORDINGS).join(version)
    }

    pub(super) fn marker_path(run: &Path, checkpoint: &Path) -> PathBuf {
        let version = Path::new(checkpoint.parent().unwrap().file_name().unwrap());
        Self::markers(run, version).join(checkpoint.file_name().unwrap())
    }

    pub(super) fn reserve(&self, checkpoint: &Path, lease: &Lease) -> Result<bool> {
        if Self::marker_path(self.run, checkpoint).try_exists()?
            || checkpoint.try_exists()?
            || !self
                .usage(None)?
                .permits(self.run, RECORDING_RESERVE, RECORDING_RESERVE)
        {
            return Ok(false);
        }
        self.mark(checkpoint, lease)?;
        Ok(true)
    }

    pub(super) fn retain(&self, checkpoint: &Path, lease: &Lease) -> Result<Option<u64>> {
        let marker = Self::marker_path(self.run, checkpoint);
        let mut usage = self.usage(Some(&marker))?;
        let bytes = usage.recording(self.run, checkpoint, &lease.recording)?;
        // Already written. The free-space guard covered the write when we
        // reserved a slot, and normal readiness can also discover a wait.
        if usage.bytes > ALLOWANCE || (!marker.try_exists()? && !usage.permits(self.run, 0, 0)) {
            return Ok(None);
        }
        self.mark(checkpoint, lease)?;
        Ok(Some(bytes))
    }

    pub(super) fn mark(&self, checkpoint: &Path, lease: &Lease) -> Result<()> {
        super::publish(&Self::marker_path(self.run, checkpoint), |w| {
            Ok(serde_json::to_writer(w, lease)?)
        })
    }

    pub(super) fn release(&self, checkpoint: &Path) -> Result<()> {
        certificates::remove_file(&Self::marker_path(self.run, checkpoint))
    }

    pub(super) fn can_stage(&self, witness: &Metadata, descriptor: u64) -> Result<bool> {
        let usage = self.usage(None)?;
        let extra = conditional::PROOF_BYTES + descriptor;
        let certificate = if usage.files.contains(&(witness.dev(), witness.ino())) {
            0
        } else {
            witness.len()
        };
        Ok(usage.permits(self.run, extra + certificate, extra))
    }

    pub(super) fn can_launch(&self) -> Result<bool> {
        Ok(self.usage(None)?.permits(self.run, 0, 0))
    }

    #[cfg(test)]
    pub(super) fn bytes(&self) -> Result<u64> {
        Ok(self.totals()?.0)
    }

    pub(super) fn totals(&self) -> Result<(u64, u64)> {
        let usage = self.usage(None)?;
        Ok((usage.bytes, usage.conditional_bytes))
    }

    fn usage(&self, except: Option<&Path>) -> Result<Usage> {
        let mut usage = Usage::default();
        visit_dir(
            &self.run.join(conditional::CONDITIONAL_DIRECTORY),
            |entry| {
                let dir = entry.path();
                usage.file_if_present(&dir.join("certificate.bin"))?;
                visit_dir(&dir.join("jobs"), |job| usage.file(&job.path()))?;
                let proof = dir.join("proof");
                // The worker verifies before atomically publishing this file.
                if proof.try_exists()? {
                    usage.file(&proof)?;
                } else {
                    usage.reserve(conditional::PROOF_BYTES);
                }
                Ok(())
            },
        )?;
        usage.conditional_bytes = usage.bytes;
        visit_dir(&self.run.join(DIRECTORY).join(RECORDINGS), |version| {
            let checkpoints = self
                .run
                .join("certificates/recordings")
                .join(version.file_name());
            visit_dir(&version.path(), |entry| {
                let path = entry.path();
                // publish() can leave an uncommitted marker after a kill.
                if except == Some(path.as_path()) || path.extension().is_some() {
                    return Ok(());
                }
                let lease: Lease = serde_json::from_reader(File::open(path)?)?;
                usage.recording(
                    self.run,
                    &checkpoints.join(entry.file_name()),
                    &lease.recording,
                )?;
                Ok(())
            })
        })?;
        Ok(usage)
    }
}

pub(super) fn visit_dir(
    dir: &Path,
    mut visit: impl FnMut(fs::DirEntry) -> Result<()>,
) -> Result<()> {
    match fs::read_dir(dir) {
        Ok(entries) => {
            for entry in entries {
                visit(entry?)?;
            }
            Ok(())
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error.into()),
    }
}

#[derive(Default)]
struct Usage {
    bytes: u64,
    conditional_bytes: u64,
    unwritten: u64,
    files: HashSet<(u64, u64)>,
}

impl Usage {
    fn add(&mut self, file: &Metadata) {
        if self.files.insert((file.dev(), file.ino())) {
            self.bytes = self.bytes.saturating_add(file.len());
        }
    }

    fn file(&mut self, path: &Path) -> Result<()> {
        let file = path.symlink_metadata()?;
        ensure!(file.is_file(), "expected speculative artifact at {path:?}");
        self.add(&file);
        Ok(())
    }

    fn file_if_present(&mut self, path: &Path) -> Result<()> {
        match path.symlink_metadata() {
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
            metadata => {
                let file = metadata?;
                ensure!(file.is_file(), "expected speculative artifact at {path:?}");
                self.add(&file);
                Ok(())
            }
        }
    }

    fn reserve(&mut self, bytes: u64) {
        self.bytes = self.bytes.saturating_add(bytes);
        self.unwritten = self.unwritten.saturating_add(bytes);
    }

    fn permits(&self, run: &Path, bytes: u64, unwritten: u64) -> bool {
        self.fits(
            crate::select::storage_headroom(run).unwrap_or(0),
            bytes,
            unwritten,
        )
    }

    fn fits(&self, free: u64, bytes: u64, unwritten: u64) -> bool {
        self.bytes.saturating_add(bytes) <= ALLOWANCE
            && free
                >= HEADROOM
                    .saturating_add(self.unwritten)
                    .saturating_add(unwritten)
    }

    fn recording(&mut self, run: &Path, dir: &Path, recording: &Recording) -> Result<u64> {
        let before = self.bytes;
        match recording {
            Recording::Pending => self.reserve(RECORDING_RESERVE),
            Recording::Certificate(key) => {
                ensure!(
                    certificates::is_key(key),
                    "invalid speculative certificate key"
                );
                let bin = dir.join(format!("{key}.bin"));
                self.file_if_present(&bin)?;
                self.file_if_present(&dir.join(format!("{key}.check")))?;
                self.file_if_present(&dir.join("result"))?;
            }
            Recording::Cut(archives) => {
                for archive in archives {
                    ensure!(
                        certificates::is_key(archive),
                        "invalid speculative cut archive"
                    );
                    self.file_if_present(&run.join("jobs").join(archive))?;
                }
                self.file_if_present(&dir.join("result"))?;
            }
        }
        Ok(self.bytes - before)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn free_space_covers_outstanding_writes_and_headroom() {
        let mut usage = Usage::default();
        usage.reserve(RECORDING_RESERVE);
        let proof = conditional::PROOF_BYTES;
        let free = HEADROOM + RECORDING_RESERVE + proof;
        assert!(usage.fits(free, proof, proof));
        assert!(!usage.fits(free - 1, proof, proof));
        assert!(usage.fits(u64::MAX, ALLOWANCE - RECORDING_RESERVE, 0));
        assert!(!usage.fits(u64::MAX, ALLOWANCE - RECORDING_RESERVE + 1, 0));
    }

    #[test]
    fn allowance_holds_four_full_recordings_and_a_conditional_proof() {
        let mut usage = Usage::default();
        for _ in 0..4 {
            usage.reserve(RECORDING_RESERVE);
        }
        let proof = conditional::PROOF_BYTES;
        let free = HEADROOM + 4 * RECORDING_RESERVE + proof;
        assert!(usage.fits(free, proof, proof));
        assert!(!usage.fits(free - 1, proof, proof));
        assert!(!usage.fits(u64::MAX, RECORDING_RESERVE, RECORDING_RESERVE));
    }

    #[test]
    fn links_share_one_charge_and_copies_take_their_full_size() -> Result<()> {
        let run = std::env::temp_dir().join(format!("vlean-spec-links-{}", std::process::id()));
        let _ = fs::remove_dir_all(&run);
        fs::create_dir(&run)?;
        let file = run.join("file");
        let link = run.join("link");
        let copy = run.join("copy");
        fs::write(&file, b"witness")?;
        fs::hard_link(&file, &link)?;
        fs::copy(&file, &copy)?;
        let mut usage = Usage::default();
        usage.file(&file)?;
        usage.file(&link)?;
        assert_eq!(usage.bytes, 7);
        usage.file(&copy)?;
        assert_eq!(usage.bytes, 14);
        fs::remove_dir_all(&run)?;
        Ok(())
    }
}
