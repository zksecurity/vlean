//! The derivation graph that all certificates of a plan are assembled from.
//! It is either supplied by the caller or recorded from the export up front.
//! A recorded graph stays in the run directory, where later plans with the same
//! request and repairs of its certificates use it again.
use super::Source;
use crate::workflow::{self, footer};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs, io,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};
use vlean_record::{members, registry::Unrecorded, Registry};

/// Encoded bytes of the root directory.
pub(crate) const DIRECTORY_LIMIT: u64 = 1 << 30;
pub(crate) const FILE: &str = "planner-graph.vreg";
pub(crate) const INDEX: &str = "planner-graph.json";
pub(crate) const PARTIAL: &str = "planner-graph.partial";

pub(super) struct Graph {
    pub registry: Registry,
    /// What was asked for and what is missing from it, unless the caller
    /// supplied the graph. Such a graph has every unit.
    recording: Option<Recording>,
}

/// Describes the graph in a run directory. It is written after the graph, so
/// its checksum tells whether the two belong together.
#[derive(Serialize, Deserialize)]
struct Recording {
    request: Request,
    #[serde(with = "footer")]
    sha256: [u8; 32],
    unrecorded: BTreeMap<usize, Unrecorded>,
}

/// The same request gives the same graph.
#[derive(PartialEq, Serialize, Deserialize)]
struct Request {
    software: Option<String>,
    #[serde(with = "footer")]
    input: [u8; 32],
    units: Vec<usize>,
    record_rows: Option<u64>,
}

impl Graph {
    /// Open a graph that the caller supplied.
    pub fn open(path: &Path, expected: Option<[u8; 32]>, src: &Source) -> Result<Self> {
        let registry = open(path, expected, src)?;
        for (i, root) in registry.roots().iter().enumerate() {
            ensure!(
                root.rows > 0,
                "registry {} has no derivation of unit {i} ({})",
                path.display(),
                root.names[0]
            );
        }
        Ok(Self {
            registry,
            recording: None,
        })
    }

    /// Record `units` of the export, or use the graph in `run` if it has the
    /// result of this request. Without a run directory nothing is kept.
    pub fn record(
        src: &Source,
        run: Option<&Path>,
        units: Vec<usize>,
        record_rows: Option<u64>,
    ) -> Result<Self> {
        let request = Request {
            software: run
                .map(|_| workflow::checksum(Path::new("/proc/self/exe")))
                .transpose()?,
            input: src.recorder.input_sha256(),
            units,
            record_rows,
        };
        let Some(run) = run else {
            let dir = Temporary::new()?;
            // The open file stays readable after its directory is gone.
            return request.record(src, &dir.0.join(FILE));
        };
        if let Ok(recording) = workflow::read::<Recording>(&run.join(INDEX)) {
            if recording.request == request && !recording.failed() {
                match open(&run.join(FILE), Some(recording.sha256), src) {
                    Ok(registry) => {
                        return Ok(Self {
                            registry,
                            recording: Some(recording),
                        })
                    }
                    Err(error) => eprintln!("Recording the derivation graph again: {error:#}"),
                }
            }
        }
        let graph = request.record_in(src, run, None)?;
        workflow::write(&run.join(INDEX), &graph.recording)?;
        Ok(graph)
    }

    /// The graph of the plan in `run`. If it is lost, the same request has to
    /// give the same graph again.
    pub fn restore(src: &Source, run: &Path) -> Result<Self> {
        if let Some((path, checksum)) = workflow::supplied_graph(run)? {
            return Self::open(&path, Some(checksum), src);
        }
        let index = run.join(INDEX);
        let recording: Recording = workflow::read(&index).wrap_err_with(|| {
            format!(
                "cannot read {index:?}, which describes the plan's derivation graph. Repeat plan"
            )
        })?;
        ensure!(
            recording.request.input == src.recorder.input_sha256(),
            "the plan's derivation graph was recorded from another export"
        );
        match open(&run.join(FILE), Some(recording.sha256), src) {
            Ok(registry) => Ok(Self {
                registry,
                recording: Some(recording),
            }),
            Err(error) => {
                eprintln!("Recording the derivation graph again: {error:#}");
                recording
                    .request
                    .record_in(src, run, Some(recording.sha256))
            }
        }
    }

    /// Whether the caller supplied the graph.
    pub fn supplied(&self) -> bool {
        self.recording.is_none()
    }

    /// Whether unit `i` was to be recorded.
    pub fn requested(&self, i: usize) -> bool {
        self.recording
            .as_ref()
            .is_none_or(|r| r.request.units.binary_search(&i).is_ok())
    }

    /// The units that were to be recorded, for a recorded graph.
    pub fn units(&self) -> &[usize] {
        self.recording.as_ref().map_or(&[], |r| &r.request.units)
    }

    /// Why a requested unit has no derivation. It is an error if that does not
    /// say anything about the unit.
    pub fn refusal(&self, i: usize) -> Result<Option<String>> {
        let Some(recording) = &self.recording else {
            return Ok(None);
        };
        let name = || &self.registry.roots()[i].names[0];
        match recording.unrecorded.get(&i) {
            None => Ok(None),
            Some(Unrecorded::Refused(reason)) => Ok(Some(reason.clone())),
            Some(Unrecorded::RowLimit) => {
                let limit = recording
                    .request
                    .record_rows
                    .ok_or_eyre("unexpected row limit")?;
                Ok(Some(row_limit_refusal(name(), limit)))
            }
            Some(Unrecorded::Failed(error)) => {
                Err(eyre!("recording unit {i} ({}): {error}", name()))
            }
        }
    }
}

pub(super) fn row_limit_refusal(name: &str, limit: u64) -> String {
    format!(
        "certificate: whole derivation of {name} exceeded the --record-rows limit of {limit} live rule rows"
    )
}

impl Recording {
    fn failed(&self) -> bool {
        self.unrecorded
            .values()
            .any(|reason| matches!(reason, Unrecorded::Failed(_)))
    }
}

impl Request {
    /// Write the graph to the new file `path`.
    fn record(self, src: &Source, path: &Path) -> Result<Graph> {
        eprintln!(
            "Recording the derivations of {} of {} units",
            self.units.len(),
            src.recorder.declarations().len()
        );
        let max_rows = self.record_rows.map(usize::try_from).transpose()?;
        let unrecorded = src
            .recorder
            .export_requested(path, &self.units, max_rows, rayon::current_num_threads())
            .wrap_err("recording the derivation graph")?;
        let registry = open(path, None, src)?;
        Ok(Graph {
            recording: Some(Recording {
                request: self,
                sha256: registry.checksum(),
                unrecorded,
            }),
            registry,
        })
    }

    /// Replace the graph in `run`. The caller holds the run lock, so a partial
    /// file is left over from an interrupted recording.
    fn record_in(self, src: &Source, run: &Path, expected: Option<[u8; 32]>) -> Result<Graph> {
        let partial = run.join(PARTIAL);
        remove(&partial)?;
        let result = self.record(src, &partial).and_then(|graph| {
            ensure!(
                expected.is_none_or(|expected| graph.registry.checksum() == expected),
                "the export gives another derivation graph than the plan used. Repeat plan"
            );
            fs::rename(&partial, run.join(FILE))?;
            Ok(graph)
        });
        if result.is_err() {
            let _ = remove(&partial);
        }
        result
    }
}

/// A new directory that is removed again.
struct Temporary(PathBuf);

impl Temporary {
    fn new() -> Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "vlean-graph-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                // Another process left it. It is not ours to remove.
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error).wrap_err_with(|| format!("create {path:?}")),
            }
        }
    }
}

impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn remove(path: &Path) -> Result<()> {
    match fs::remove_file(path) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        result => result.wrap_err_with(|| format!("remove {path:?}")),
    }
}

fn open(path: &Path, expected: Option<[u8; 32]>, src: &Source) -> Result<Registry> {
    let registry = Registry::open(path, DIRECTORY_LIMIT)
        .wrap_err_with(|| format!("open registry {}", path.display()))?;
    ensure!(
        expected.is_none_or(|expected| registry.checksum() == expected),
        "registry {} changed since the plan was requested",
        path.display()
    );
    check(&registry, src).wrap_err_with(|| format!("registry {}", path.display()))?;
    Ok(registry)
}

/// The registry must describe these units in this order.
fn check(registry: &Registry, src: &Source) -> Result<()> {
    ensure!(
        registry.input_sha256() == src.recorder.input_sha256(),
        "registry was recorded from another export"
    );
    let declarations = src.recorder.declarations();
    ensure!(
        registry.roots().len() == declarations.len(),
        "registry has {} units, the export has {}",
        registry.roots().len(),
        declarations.len()
    );
    for (i, (root, d)) in registry.roots().iter().zip(declarations).enumerate() {
        let names = members(d).into_iter().map(|c| src.recorder.name(c));
        ensure!(
            names.eq(root.names.iter().cloned()),
            "registry unit {i} has other members than the export"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{plan_selected_in, Budget, Coverage, Mode, Plan, Selection};

    const BUDGET: Budget = Budget {
        rows: 250_000,
        memory_mib: 2048,
    };

    struct Scratch(PathBuf);
    impl Scratch {
        fn new(name: &str) -> Result<Self> {
            let path =
                std::env::temp_dir().join(format!("vlean-graph-{name}-{}", std::process::id()));
            fs::create_dir(&path)?;
            Ok(Self(path))
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn fixture() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson")
    }

    /// The fixture with a proof of `idProof` that has another type.
    fn bad_proof(dir: &Path) -> Result<PathBuf> {
        let good = fs::read_to_string(fixture())?;
        let bad = good.replace(
            r#""name":10,"type":9,"value":18"#,
            r#""name":10,"type":9,"value":1"#,
        );
        assert_ne!(good, bad);
        let path = dir.join("bad.ndjson");
        fs::write(&path, bad)?;
        Ok(path)
    }

    fn plan_in(input: &Path, run: &Path, selection: &Selection) -> Result<Plan> {
        let coverage = Coverage::default();
        let (plan, _) =
            plan_selected_in(input, run, &coverage, BUDGET, Mode::Strict, None, selection)?;
        Ok(plan)
    }

    fn all(src: &Source) -> Vec<usize> {
        (0..src.unit_count()).collect()
    }

    #[test]
    fn a_run_keeps_its_graph_for_the_same_request() -> Result<()> {
        let tmp = Scratch::new("reuse")?;
        let run = tmp.0.as_path();
        let src = Source::new(&fixture())?;
        let record = |units: Vec<usize>, rows| Graph::record(&src, Some(run), units, rows);
        let stamp = || -> Result<_> { Ok(fs::metadata(run.join(INDEX))?.modified()?) };
        let first = record(all(&src), None)?.registry.checksum();
        let bytes = fs::read(run.join(FILE))?;
        let written = stamp()?;
        assert_eq!(record(all(&src), None)?.registry.checksum(), first);
        assert_eq!(stamp()?, written);

        // A damaged or missing file is recorded again, with the same result.
        for damage in [Some(&b"damaged"[..]), None] {
            match damage {
                Some(bytes) => fs::write(run.join(FILE), bytes)?,
                None => fs::remove_file(run.join(FILE))?,
            }
            assert_eq!(Graph::restore(&src, run)?.registry.checksum(), first);
            assert!(fs::read(run.join(FILE))? == bytes);
        }
        assert_eq!(stamp()?, written);

        // Another request replaces the graph. What it left out is not a refusal.
        let some = record(vec![0, 2], None)?;
        assert_ne!(some.registry.checksum(), first);
        assert!(some.requested(2) && !some.requested(1));
        assert_eq!((some.refusal(1)?, some.refusal(2)?), (None, None));
        let limited = record(vec![0, 2], Some(1))?;
        assert!(limited
            .refusal(2)?
            .unwrap()
            .contains("--record-rows limit of 1 live rule rows"));
        assert_eq!(Graph::restore(&src, run)?.refusal(2)?, limited.refusal(2)?);

        // Another executable can record other derivations.
        let index = run.join(INDEX);
        let mut recording: Recording = workflow::read(&index)?;
        recording.request.software = Some("another".into());
        recording.unrecorded.clear();
        workflow::write(&index, &recording)?;
        assert!(record(vec![0, 2], Some(1))?.refusal(2)?.is_some());
        Ok(())
    }

    #[test]
    fn a_lost_graph_has_to_come_back_unchanged() -> Result<()> {
        let tmp = Scratch::new("restore")?;
        let run = tmp.0.as_path();
        let src = Source::new(&fixture())?;
        let error = |src: &Source| format!("{:#}", Graph::restore(src, run).err().unwrap());
        assert!(error(&src).contains("Repeat plan"));
        Graph::record(&src, Some(run), all(&src), None)?;
        let other = Source::new(&bad_proof(run)?)?;
        assert!(error(&other).contains("another export"));
        let index = run.join(INDEX);
        let mut recording: Recording = workflow::read(&index)?;
        recording.sha256 = [0; 32];
        workflow::write(&index, &recording)?;
        let kept = fs::read(run.join(FILE))?;
        assert!(error(&src).contains("another derivation graph than the plan used"));
        assert!(fs::read(run.join(FILE))? == kept);
        assert!(!run.join(PARTIAL).exists());
        Ok(())
    }

    #[test]
    fn a_failed_recording_is_neither_a_refusal_nor_reused() -> Result<()> {
        let tmp = Scratch::new("failed")?;
        let run = tmp.0.as_path();
        let src = Source::new(&fixture())?;
        Graph::record(&src, Some(run), all(&src), None)?;
        let index = run.join(INDEX);
        let mut recording: Recording = workflow::read(&index)?;
        let failure = Unrecorded::Failed("injected".into());
        recording.unrecorded.insert(1, failure);
        workflow::write(&index, &recording)?;
        let error = Graph::restore(&src, run)?.refusal(1).unwrap_err();
        assert!(error.to_string().starts_with("recording unit 1 ("));
        assert!(error.to_string().ends_with("): injected"));
        let again = Graph::record(&src, Some(run), all(&src), None)?;
        assert_eq!(again.refusal(1)?, None);
        Ok(())
    }

    #[test]
    fn a_supplied_graph_has_to_be_complete() -> Result<()> {
        let tmp = Scratch::new("supplied")?;
        let input = fixture();
        let src = Source::new(&input)?;
        let run = tmp.0.join("run");
        fs::create_dir(&run)?;
        let count = src.unit_count();
        Graph::record(&src, Some(&run), vec![0, count - 1], None)?;
        let partial = tmp.0.join("partial.vreg");
        fs::rename(run.join(FILE), &partial)?;
        let supplied = |path: &Path| Selection {
            registry: Some(path.into()),
            ..Default::default()
        };
        let error = plan_in(&input, &run, &supplied(&partial)).err().unwrap();
        assert!(
            format!("{error:#}").contains("has no derivation of unit 1"),
            "{error:#}"
        );

        // The graph of an earlier plan can be supplied from where it is. The
        // planner then leaves it alone.
        plan_in(&input, &run, &Selection::default())?;
        let own = run.join(FILE);
        let bytes = fs::read(&own)?;
        plan_in(&input, &run, &supplied(&own))?;
        assert!(fs::read(&own)? == bytes);
        assert!(Graph::restore(&src, &run)?.supplied());

        // A supplied graph that is lost is not recorded again.
        let complete = tmp.0.join("complete.vreg");
        fs::rename(&own, &complete)?;
        plan_in(&input, &run, &supplied(&complete))?;
        fs::remove_file(&complete)?;
        assert!(Graph::restore(&src, &run).is_err());
        assert!(!own.exists());
        Ok(())
    }

    #[test]
    fn a_prefix_grows_past_refused_units() -> Result<()> {
        let tmp = Scratch::new("prefix")?;
        let input = bad_proof(&tmp.0)?;
        let src = Source::new(&input)?;
        let bad = src
            .recorder
            .declarations()
            .iter()
            .position(|d| src.recorder.name(members(d)[0]) == "idProof")
            .unwrap();
        let run = tmp.0.join("run");
        let selection = Selection {
            first: Some(bad + 1),
            ..Default::default()
        };
        let plan = plan_in(&input, &run, &selection)?;
        assert_eq!(plan.inventory.covered.len(), bad + 1);
        let units = Graph::restore(&src, &run)?.units().to_vec();
        assert!(units.len() > bad + 1 && units.len() <= src.unit_count());
        let refused = plan.inventory.excluded.iter().find(|e| e.unit == "idProof");
        assert!(refused
            .unwrap()
            .reason
            .starts_with("kernel-reject: native-rejection: "));
        // The first batch was assembled before the request grew. It can also
        // be rebuilt from the final graph, even if the graph itself was lost.
        let bytes = fs::read(run.join(FILE))?;
        fs::remove_file(run.join(FILE))?;
        for entry in fs::read_dir(run.join("certificates"))? {
            let path = entry?.path();
            if path.extension().is_some_and(|ext| ext == "bin") {
                fs::remove_file(path)?;
            }
        }
        assert!(crate::pipeline::record_certificate(&input, &run, 0)?);
        assert_eq!(fs::read(run.join(FILE))?, bytes);
        Ok(())
    }

    #[test]
    fn temporary_directories_are_new_and_removed() -> Result<()> {
        let (a, b) = (Temporary::new()?, Temporary::new()?);
        assert_ne!(a.0, b.0);
        // Take the next name, as a process with this ID could have before.
        let id = b.0.to_str().unwrap().rsplit_once('-').unwrap();
        let next = PathBuf::from(format!("{}-{}", id.0, id.1.parse::<usize>()? + 1));
        let created = fs::create_dir(&next).is_ok();
        let path = Temporary::new()?.0.clone();
        assert!(path != next && !path.exists());
        if created {
            assert!(next.exists());
            fs::remove_dir(&next)?;
        }
        Ok(())
    }

    #[test]
    fn a_plan_without_admissible_units_is_empty() -> Result<()> {
        let tmp = Scratch::new("empty")?;
        let input = bad_proof(&tmp.0)?;
        let run = tmp.0.join("run");
        // Everything is recorded and refused, or nothing has to be recorded.
        for selection in [
            Selection {
                record_rows: Some(0),
                ..Default::default()
            },
            Selection {
                first: Some(0),
                ..Default::default()
            },
        ] {
            let plan = plan_in(&input, &run, &selection)?;
            assert!(plan.batches.is_empty() && plan.inventory.covered.is_empty());
            assert!(!plan.inventory.excluded.is_empty());
        }
        Ok(())
    }
}
