use super::*;
use vlean_record::Recorder;

const BUDGET: Budget = Budget {
    device_mib: 8192,
    host_mib: 16384,
};

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A finished registry of four partitions, and a copy that grows as if it were still recorded.
struct Recording {
    dir: Scratch,
    export: PathBuf,
    bytes: Vec<u8>,
    /// Ends of the partitions in the file.
    ends: Vec<usize>,
}

impl Recording {
    fn whole(&self) -> PathBuf {
        self.dir.0.join("whole.vreg")
    }

    fn live(&self) -> PathBuf {
        self.dir.0.join("live.vreg")
    }

    /// Append `bytes` up to `end` to the copy.
    fn grow(&self, bytes: &[u8], end: usize) -> Result<()> {
        let file = fs::OpenOptions::new().append(true).open(self.live())?;
        let start = file.metadata()?.len() as usize;
        (&file).write_all(&bytes[start..end])?;
        Ok(())
    }

    /// Plan the copy, which has only its first partition at the start. Every further partition of
    /// `bytes` is there only once the batches before it were handed over, and the last checksum
    /// only after the last batch.
    fn follow(&self, name: &str, bytes: &[u8], mode: Mode) -> Result<(PathBuf, usize, Result<()>)> {
        let _ = fs::remove_file(self.live());
        fs::File::create(self.live())?;
        self.grow(bytes, self.ends[0])?;
        let whole = Registry::open(&self.whole(), DIRECTORY_LIMIT)?;
        let (size, units) = (whole.partition_size(), whole.roots().len());
        let mut seen = 0;
        let mut consumer = |accepted: AcceptedBatch| {
            assert_eq!(accepted.index, seen);
            seen += 1;
            let end = accepted.batch.units.end;
            if end == units {
                self.grow(bytes, bytes.len())?;
            } else if end.is_multiple_of(size) {
                self.grow(bytes, self.ends[end / size])?;
            }
            Ok(())
        };
        let (dir, result) = self.fill(name, &self.live(), Some(&mut consumer), mode)?;
        Ok((dir, seen, result.map(|_| ())))
    }

    fn fill(
        &self,
        name: &str,
        registry: &Path,
        consumer: Option<Accept<'_>>,
        mode: Mode,
    ) -> Result<(PathBuf, Result<Phases>)> {
        let mut staged = Unfinished::create(self.dir.0.join(name))?;
        staged.keep = true;
        let dir = staged.dir.clone();
        let certificates = Certificates::Memory;
        let result = match consumer {
            Some(consumer) => {
                let mut accept = |batch| consumer(batch);
                fill(
                    registry,
                    &self.export,
                    &dir,
                    BUDGET,
                    certificates,
                    Some(&mut accept),
                    mode,
                )
            }
            None => fill(
                registry,
                &self.export,
                &dir,
                BUDGET,
                certificates,
                None,
                mode,
            ),
        };
        Ok((dir, result.map(|(_, phases)| phases)))
    }
}

fn with_recording(
    name: &str,
    run: impl FnOnce(&Recording) -> Result<()> + Send + 'static,
) -> Result<()> {
    let dir = std::env::temp_dir().join(format!("vlean-gpu-follow-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    thread::Builder::new()
        .stack_size(crate::STACK)
        .spawn(move || {
            let dir = Scratch(dir);
            let export =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
            let path = dir.0.join("whole.vreg");
            let (recorder, _) = Recorder::load(fs::File::open(&export)?)?;
            recorder.export_partitioned(&path, 2, 3, u64::MAX)?;
            let registry = Registry::open(&path, DIRECTORY_LIMIT)?;
            let mut end = registry.partitions()[0].file_offset() as usize;
            let ends = registry
                .partitions()
                .iter()
                .map(|dag| {
                    end += dag.directory().file_len() as usize;
                    end
                })
                .collect();
            let bytes = fs::read(&path)?;
            assert_eq!(bytes.len(), end + 32);
            run(&Recording {
                dir,
                export,
                bytes,
                ends,
            })
        })?
        .join()
        .unwrap()
}

fn mode(follow: Option<Duration>) -> Mode {
    Mode {
        // The second lane and prefetching must not wait for the recorder.
        jobs: if follow.is_some() { 2 } else { 1 },
        fast: false,
        prefetch: follow.is_some(),
        follow,
    }
}

const TIMEOUT: Option<Duration> = Some(Duration::from_secs(20));

#[test]
fn following_the_recorder_gives_the_same_plan() -> Result<()> {
    with_recording("same", |recording| {
        let (whole, result) = recording.fill("whole", &recording.whole(), None, mode(None))?;
        result?;
        for fast in [false, true] {
            let mode = Mode {
                fast,
                ..mode(TIMEOUT)
            };
            let (live, seen, result) =
                recording.follow(&format!("live-{fast}"), &recording.bytes, mode)?;
            result?;
            assert!(seen >= 4);
            for file in ["plan.json", "layout.json", "plan.sha256"] {
                assert_eq!(fs::read(whole.join(file))?, fs::read(live.join(file))?);
            }
        }
        // A finished registry can be followed as well.
        let (done, result) = recording.fill("done", &recording.whole(), None, mode(TIMEOUT))?;
        result?;
        assert_eq!(
            fs::read(whole.join("plan.json"))?,
            fs::read(done.join("plan.json"))?
        );
        Ok(())
    })
}

#[test]
fn a_registry_with_an_invalid_checksum_is_never_sealed() -> Result<()> {
    with_recording("invalid", |recording| {
        // The checksum over all partitions is wrong, so every batch was handed over.
        let mut bytes = recording.bytes.clone();
        *bytes.last_mut().unwrap() ^= 1;
        let (dir, seen, result) = recording.follow("outer", &bytes, mode(TIMEOUT))?;
        let error = format!("{:#}", result.unwrap_err());
        assert!(error.contains("finish the registry"), "{error}");
        assert!(seen >= 4);
        assert!(!dir.join("plan.sha256").exists() && !dir.join("plan.json").exists());

        // Nothing of an invalid partition is handed over.
        let mut bytes = recording.bytes.clone();
        bytes[recording.ends[1] - 1] ^= 1;
        let (dir, seen, result) =
            recording.follow("inner", &bytes, mode(Some(Duration::from_secs(2))))?;
        let error = format!("{:#}", result.unwrap_err());
        assert!(error.contains("follow registry partition 1"), "{error}");
        assert!(seen >= 1);
        let boundaries = fs::read_dir(dir.join("boundaries"))?.count();
        assert_eq!(boundaries, seen);
        assert!(!dir.join("plan.sha256").exists());
        Ok(())
    })
}

#[test]
fn a_recorder_that_stops_is_an_error() -> Result<()> {
    with_recording("stops", |recording| {
        fs::write(recording.live(), &recording.bytes)?;
        let file = fs::OpenOptions::new().write(true).open(recording.live())?;
        file.set_len(recording.ends[1] as u64 - 1)?;
        let mode = mode(Some(Duration::from_millis(500)));
        let (dir, result) = recording.fill("out", &recording.live(), None, mode)?;
        let error = format!("{:#}", result.err().unwrap());
        assert!(error.contains("follow registry partition 1"), "{error}");
        assert!(!dir.join("plan.sha256").exists());
        Ok(())
    })
}
