use super::planning_memory::LEASE_ENV;
use super::{is_worker_control_file, BatchJob, Id};
use eyre::{ensure, Result};
use std::{
    collections::HashSet,
    io::BufReader,
    path::{Path, PathBuf},
};
use vlean_verify::wire::open_input;

pub(super) const REPLAY_ENV: &str = "VLEAN_PLANNING_REPLAY";

pub(crate) fn replay_prefix(run: &Path) -> Result<Vec<(Vec<usize>, bool)>> {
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
    read_prefix(run, &file)
}

fn read_prefix(run: &Path, file: &Path) -> Result<Vec<(Vec<usize>, bool)>> {
    let ids: Vec<Id> = serde_json::from_reader(BufReader::new(open_input(file)?))?;
    ensure!(!ids.is_empty(), "empty planner replay file");
    let mut groups = Vec::<(Vec<usize>, bool)>::new();
    let mut seen = HashSet::new();
    let mut previous_piece = false;
    for (index, id) in ids.into_iter().enumerate() {
        let job: BatchJob = id.read(run)?;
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
            && previous_piece
            && groups
                .last()
                .is_some_and(|(units, _)| *units == job.indices))
        {
            ensure!(
                job.indices.iter().all(|&unit| seen.insert(unit)),
                "repeated planner replay unit at batch {index}"
            );
            groups.push((job.indices, job.extended_recording));
        }
        previous_piece = piece;
    }
    Ok(groups)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};
    use std::{fs, time::SystemTime};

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
            Ok(scratch)
        }

        fn batch(&self, index: usize, units: &[usize], piece: bool, extended: bool) -> Result<Id> {
            let data = serde_json::to_vec(&serde_json::json!({
                "index": index,
                "indices": units,
                "budget": { "rows": 256, "memory_mib": 1024 },
                "extended_recording": extended,
                "key": "",
                "initial": "",
                "source_exports": [],
                "imports": [],
                "export_payloads": [],
                "import_root": ([0; 8]),
                "export_root": ([0; 8]),
                "before": ([0; 8]),
                "after": ([0; 8]),
                "link": "",
                "piece": piece.then(|| serde_json::json!({"source": "", "imports": [], "exports": []})),
            }))?;
            let id = Id(format!("{:x}", Sha256::digest(&data)));
            fs::write(self.0.join("jobs").join(&id.0), data)?;
            Ok(id)
        }

        fn read(&self, ids: &[Id]) -> Result<Vec<(Vec<usize>, bool)>> {
            let file = self.0.join("preview.replay");
            fs::write(&file, serde_json::to_vec(ids)?)?;
            read_prefix(&self.0, &file)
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
}
