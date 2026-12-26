use super::planning_memory::LEASE_ENV;
use super::{certificates, is_worker_control_file, BatchJob, Id};
use crate::{Budget, LayoutPolicy};
use eyre::{ensure, Result, WrapErr};
use std::{
    collections::HashSet,
    fs::{self, File},
    io::{self, BufReader, Read, Write},
    path::{Path, PathBuf},
};
use vlean_verify::wire::open_input;

pub(super) const REPLAY_ENV: &str = "VLEAN_PLANNING_REPLAY";
pub(crate) const REPLAY_DIRECTORY: &str = "stream-replay";

/// A durable scheduling hint. Only the newly emitted planner events can
/// enqueue work. In particular, certificate readiness is never checkpointed.
pub(crate) struct StreamReplay {
    pub(super) expected: Vec<Id>,
    journal: Option<File>,
}

#[derive(Debug)]
pub struct ReplayMismatch;

impl std::fmt::Display for ReplayMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("saved streaming prefix did not replay")
    }
}

impl std::error::Error for ReplayMismatch {}

impl StreamReplay {
    pub(crate) fn has_prefix(&self) -> bool {
        !self.expected.is_empty()
    }

    pub(crate) fn start(
        run: &Path,
        budget: Budget,
        layout: Option<LayoutPolicy>,
        reuse: bool,
    ) -> Option<Self> {
        Self::open(run, budget, layout, reuse)
            .inspect_err(|error| eprintln!("cannot checkpoint streaming prefix: {error:#}"))
            .ok()
    }

    fn open(run: &Path, budget: Budget, layout: Option<LayoutPolicy>, reuse: bool) -> Result<Self> {
        let binding = certificates::binding(run)?
            .ok_or_else(|| eyre::eyre!("missing binding for streaming prefix"))?;
        let directory = run.join(REPLAY_DIRECTORY);
        match fs::create_dir(&directory) {
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            result => result?,
        }
        ensure!(
            directory.symlink_metadata()?.is_dir(),
            "expected replay directory"
        );
        let mut next = 0;
        let mut latest = None;
        for entry in fs::read_dir(&directory)? {
            let entry = entry?;
            let name = entry.file_name();
            let Some(number) = name.to_str().and_then(|name| name.parse::<u64>().ok()) else {
                continue;
            };
            if name != number.to_string().as_str() {
                continue;
            }
            next = next.max(number.saturating_add(1));
            if entry.file_type()?.is_dir() {
                let path = entry.path().join("prefix");
                if path.symlink_metadata().is_ok()
                    && latest
                        .as_ref()
                        .is_none_or(|(previous, _)| number > *previous)
                {
                    latest = Some((number, path));
                }
            }
        }
        let expected = if let Some((_, path)) = latest.filter(|_| reuse) {
            Self::read(run, &path, binding, budget, layout).unwrap_or_else(|error| {
                eprintln!("ignoring saved streaming prefix: {error:#}");
                Vec::new()
            })
        } else {
            Vec::new()
        };
        // Create a new generation even when discarding a stale hint. A crash
        // during initialization leaves the preceding journal available.
        let generation = directory.join(next.to_string());
        fs::create_dir(&generation)?;
        let staged = generation.join("staged");
        let mut journal = File::create_new(&staged)?;
        writeln!(journal, "v1 {}", hex_binding(binding))?;
        for id in &expected {
            writeln!(journal, "{}", id.0)?;
        }
        journal.sync_all()?;
        fs::rename(staged, generation.join("prefix"))?;
        File::open(&generation)?.sync_all()?;
        File::open(&directory)?.sync_all()?;
        File::open(run)?.sync_all()?;
        if !expected.is_empty() {
            eprintln!("Replaying {} published batch descriptors", expected.len());
        }
        Ok(Self {
            expected,
            journal: Some(journal),
        })
    }

    fn read(
        run: &Path,
        path: &Path,
        binding: [u8; 32],
        budget: Budget,
        layout: Option<LayoutPolicy>,
    ) -> Result<Vec<Id>> {
        ensure!(
            path.symlink_metadata()?.is_file(),
            "expected regular replay file"
        );
        let mut reader = BufReader::new(open_input(path)?);
        let header = format!("v1 {}\n", hex_binding(binding));
        let mut bytes = vec![0; header.len()];
        reader.read_exact(&mut bytes)?;
        ensure!(
            bytes == header.as_bytes(),
            "streaming replay binding differs"
        );
        let mut ids = Vec::new();
        let mut groups = ReplayGroups::default();
        let mut line = [0; 65];
        loop {
            match reader.read_exact(&mut line) {
                Ok(()) => {}
                // Only newline-terminated IDs represent journal entries.
                Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => break,
                Err(error) => return Err(error.into()),
            }
            let result = (|| {
                ensure!(line[64] == b'\n', "malformed streaming replay entry");
                let id = Id(std::str::from_utf8(&line[..64])?.to_owned());
                let job = checked_job(run, budget, layout, &id)?;
                groups.push(ids.len(), job)?;
                Ok::<_, eyre::Report>(id)
            })();
            match result {
                Ok(id) => ids.push(id),
                Err(error) => {
                    eprintln!(
                        "ignoring saved streaming prefix from batch {}: {error:#}",
                        ids.len()
                    );
                    break;
                }
            }
        }
        Ok(ids)
    }

    pub(super) fn record(&mut self, run: &Path, index: usize, id: &Id) {
        if let Some(journal) = self
            .journal
            .as_mut()
            .filter(|_| index >= self.expected.len())
        {
            let mut write = || -> io::Result<()> {
                // The worker has already synced the descriptor and its inputs.
                File::open(run.join("jobs"))?.sync_all()?;
                writeln!(journal, "{}", id.0)?;
                journal.sync_data()
            };
            if let Err(error) = write() {
                eprintln!("cannot extend streaming prefix: {error}");
                self.journal = None;
            }
        }
    }
}

fn checked_job(
    run: &Path,
    budget: Budget,
    layout: Option<LayoutPolicy>,
    id: &Id,
) -> Result<BatchJob> {
    ensure!(
        run.join("jobs").symlink_metadata()?.is_dir(),
        "expected replay job directory"
    );
    ensure!(
        id.path(run)?.symlink_metadata()?.is_file(),
        "expected regular replay job"
    );
    let job: BatchJob = id.read(run)?;
    ensure!(job.budget == budget, "streaming replay job budget differs");
    job.check_layout(budget, layout)?;
    // Only the descriptor supplies the grouping hint. The planner
    // regenerates link inputs and validates any reused cut archives.
    Ok(job)
}

fn hex_binding(binding: [u8; 32]) -> String {
    binding.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub(crate) fn replay_prefix(
    run: &Path,
    units: usize,
    budget: Budget,
    layout: Option<LayoutPolicy>,
) -> Result<Vec<(Vec<usize>, bool)>> {
    let Some(file) = std::env::var_os(REPLAY_ENV).map(PathBuf::from) else {
        return Ok(Vec::new());
    };
    ensure!(
        file.parent() == Some(run)
            && file.extension().is_some_and(|ext| ext == "replay")
            && file
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(is_worker_control_file)
            && std::env::var_os(LEASE_ENV)
                .is_some_and(|lease| Path::new(&lease) == file.with_extension("lease")),
        "invalid planner replay path"
    );
    let groups = read_prefix(run, &file, budget, layout).wrap_err(ReplayMismatch)?;
    if groups
        .iter()
        .any(|(indices, _)| indices.iter().any(|&i| i >= units))
    {
        return Err(eyre::eyre!("replay outside export")).wrap_err(ReplayMismatch);
    }
    Ok(groups)
}

fn read_prefix(
    run: &Path,
    file: &Path,
    budget: Budget,
    layout: Option<LayoutPolicy>,
) -> Result<Vec<(Vec<usize>, bool)>> {
    let ids: Vec<Id> = serde_json::from_reader(BufReader::new(open_input(file)?))?;
    ensure!(!ids.is_empty(), "empty planner replay file");
    let mut groups = ReplayGroups::default();
    for (index, id) in ids.iter().enumerate() {
        groups.push(index, checked_job(run, budget, layout, id)?)?;
    }
    Ok(groups.groups)
}

#[derive(Default)]
struct ReplayGroups {
    groups: Vec<(Vec<usize>, bool)>,
    seen: HashSet<usize>,
    previous_piece: bool,
}

impl ReplayGroups {
    fn push(&mut self, index: usize, job: BatchJob) -> Result<()> {
        let piece = job.piece.is_some();
        ensure!(
            job.index == index
                && !job.indices.is_empty()
                && (!piece || job.indices.len() == 1 && !job.extended_recording)
                && (!job.extended_recording || job.indices.len() == 1),
            "invalid planner replay descriptor at batch {index}"
        );
        // A planner can stop between physical pieces of a logical batch.
        // Replay the whole logical admission even when only its first pieces
        // reached the scheduler.
        if !(piece
            && self.previous_piece
            && self
                .groups
                .last()
                .is_some_and(|(units, _)| *units == job.indices))
        {
            ensure!(
                job.indices.iter().all(|&unit| self.seen.insert(unit)),
                "repeated planner replay unit at batch {index}"
            );
            self.groups.push((job.indices, job.extended_recording));
        }
        self.previous_piece = piece;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};
    use std::{fs, time::SystemTime};

    const BUDGET: Budget = Budget {
        rows: 256,
        memory_mib: 1024,
    };

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Result<Self> {
            let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
            let run = std::env::temp_dir().join(format!(
                "vlean-replay-{}-{}",
                std::process::id(),
                now.as_nanos()
            ));
            fs::create_dir(&run)?;
            let scratch = Self(run);
            fs::create_dir(scratch.0.join("jobs"))?;
            fs::write(scratch.0.join("binding.json"), b"fixture binding")?;
            Ok(scratch)
        }

        fn job(&self, data: &[u8]) -> Result<Id> {
            let id = Id(format!("{:x}", Sha256::digest(data)));
            fs::write(self.0.join("jobs").join(&id.0), data)?;
            Ok(id)
        }

        fn batch(&self, index: usize, units: &[usize], piece: bool, extended: bool) -> Result<Id> {
            let initial = self.job(b"[]")?;
            let link = self.job(b"link input")?;
            let source = self.job(b"cut witness")?;
            self.job(&serde_json::to_vec(&serde_json::json!({
                "index": index,
                "indices": units,
                "budget": BUDGET,
                "extended_recording": extended,
                "key": "",
                "initial": initial,
                "source_exports": [],
                "imports": [],
                "export_payloads": [],
                "import_root": ([0; 8]),
                "export_root": ([0; 8]),
                "before": ([0; 8]),
                "after": ([0; 8]),
                "link": link,
                "piece": piece.then(|| serde_json::json!({"source": source, "imports": [], "exports": []})),
            }))?)
        }

        fn read(&self, ids: &[Id]) -> Result<Vec<(Vec<usize>, bool)>> {
            let file = self.0.join("preview.replay");
            fs::write(&file, serde_json::to_vec(ids)?)?;
            read_prefix(&self.0, &file, BUDGET, None)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn replay_keeps_publication_order_and_reassembles_trailing_cut() -> Result<()> {
        let run = Scratch::new()?;
        let ids = [
            run.batch(0, &[3, 5], false, false)?,
            run.batch(1, &[1], false, true)?,
            run.batch(2, &[2], true, false)?,
            run.batch(3, &[2], true, false)?,
        ];
        let groups = vec![(vec![3, 5], false), (vec![1], true), (vec![2], false)];
        assert_eq!(run.read(&ids[..3])?, groups);
        assert_eq!(run.read(&ids)?, groups);
        assert!(run.read(&[ids[0].clone(), ids[2].clone()]).is_err());
        assert!(run
            .read(&[ids[0].clone(), run.batch(1, &[5], false, false)?])
            .is_err());
        Ok(())
    }

    #[test]
    fn replay_recomputes_the_layout_tier_against_the_run_binding() -> Result<()> {
        let run = Scratch::new()?;
        let id = run.batch(0, &[3], false, false)?;
        let mut job: BatchJob = id.read(&run.0)?;
        let budget = Budget {
            memory_mib: 4096,
            ..BUDGET
        };
        let layout = LayoutPolicy::new(budget, Some(1), None)?;
        assert!(checked_job(&run.0, BUDGET, layout, &id).is_err());
        job.budget = budget;
        job.layout = layout;
        job.rows = 2;
        job.estimate_mib = Budget::padded_mib(1024);
        job.kernel_shape = Some(crate::cut::KernelShape {
            padded_cells: 1024,
            gkr_leaves: 16,
            interaction_slots: 10,
            max_air_height: 0,
        });
        job.tier = Some(crate::select::LayoutTier::Ceiling);
        let id = run.job(&serde_json::to_vec(&job)?)?;
        assert!(checked_job(&run.0, budget, layout, &id).is_ok());
        assert!(checked_job(&run.0, budget, None, &id).is_err());
        job.tier = Some(crate::select::LayoutTier::Intermediate);
        let wrong_tier = run.job(&serde_json::to_vec(&job)?)?;
        assert!(checked_job(&run.0, budget, layout, &wrong_tier).is_err());
        job.tier = Some(crate::select::LayoutTier::Ceiling);
        job.indices.push(4);
        let group = run.job(&serde_json::to_vec(&job)?)?;
        assert!(checked_job(&run.0, budget, layout, &group).is_err());
        Ok(())
    }

    #[test]
    fn fresh_checkpoint_retains_complete_entries_and_ignores_missing_jobs() -> Result<()> {
        let run = Scratch::new()?;
        let first = run.batch(0, &[3], false, false)?;
        let cut = run.batch(1, &[1], true, false)?;
        let mut checkpoint = StreamReplay::open(&run.0, BUDGET, None, true)?;
        checkpoint.record(&run.0, 0, &first);
        checkpoint.record(&run.0, 1, &cut);
        drop(checkpoint);

        let path = run.0.join(REPLAY_DIRECTORY).join("0/prefix");
        let mut journal = File::options().append(true).open(&path)?;
        write!(journal, "torn entry")?;
        drop(journal);
        let mut resumed = StreamReplay::open(&run.0, BUDGET, None, true)?;
        assert_eq!(resumed.expected, [first.clone(), cut.clone()]);
        // Confirming replay does not duplicate rows. New pieces can append.
        resumed.record(&run.0, 0, &first);
        resumed.record(&run.0, 1, &cut);
        let next_piece = run.batch(2, &[1], true, false)?;
        resumed.record(&run.0, 2, &next_piece);
        drop(resumed);
        assert_eq!(
            StreamReplay::open(&run.0, BUDGET, None, true)?.expected,
            [first.clone(), cut.clone(), next_piece]
        );
        fs::remove_file(run.job(b"cut witness")?.path(&run.0)?)?;
        assert_eq!(
            StreamReplay::open(&run.0, BUDGET, None, true)?
                .expected
                .len(),
            3
        );
        fs::remove_file(cut.path(&run.0)?)?;
        assert_eq!(
            StreamReplay::open(&run.0, BUDGET, None, true)?.expected,
            [first]
        );
        assert!(fs::read(path)?.ends_with(b"torn entry"));
        Ok(())
    }

    #[test]
    fn stale_bindings_and_user_files_are_skipped() -> Result<()> {
        use std::os::unix::fs::symlink;

        let run = Scratch::new()?;
        let first = run.batch(0, &[1], false, false)?;
        let path = run.0.join(REPLAY_DIRECTORY);
        let foreign = run.0.join("foreign");
        fs::write(&foreign, b"user file")?;
        symlink(&foreign, &path)?;
        assert!(StreamReplay::open(&run.0, BUDGET, None, true).is_err());
        fs::remove_file(&path)?;
        fs::create_dir(&path)?;
        fs::write(path.join("0"), b"user file")?;
        let mut checkpoint = StreamReplay::open(&run.0, BUDGET, None, true)?;
        checkpoint.record(&run.0, 0, &first);
        drop(checkpoint);
        assert_eq!(fs::read(path.join("0"))?, b"user file");
        assert_eq!(fs::read(&foreign)?, b"user file");

        fs::write(run.0.join("binding.json"), b"new binding")?;
        assert!(!StreamReplay::open(&run.0, BUDGET, None, true)?.has_prefix());
        fs::write(run.0.join("binding.json"), b"fixture binding")?;
        fs::create_dir(path.join("3"))?;
        symlink(&foreign, path.join("3/prefix"))?;
        assert!(!StreamReplay::open(&run.0, BUDGET, None, true)?.has_prefix());
        assert_eq!(fs::read(&foreign)?, b"user file");
        Ok(())
    }
}
