//! Cut a registry into the largest batches that fit, and write the plan.
mod commitments;
mod forecast;
mod lane;
mod read_ahead;
mod window;

use crate::{
    assemble::{assemble, Oversize},
    files,
    input::open_export,
    shape::{Budget, Kernel, Load},
    source::{Following, Source},
    tree::{proof_tree, Accumulator},
    Batch, Entry, Layout, Plan, Shape, Step, StoredBoundary, Words, VERSION,
};
use commitments::Commitments;
use eyre::{bail, ensure, eyre, OptionExt, Result, WrapErr};
use lane::Lane;
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use read_ahead::ReadAhead;
use rustc_hash::FxHashMap;
use serde::Serialize;
use serde_json::json;
use sha2::{Digest as _, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    ops::Range,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
    thread::{self, JoinHandle, Scope},
    time::{Duration, Instant},
};
use vlean_cert::Certificate;
use vlean_dag::{Reader, Table};
use vlean_gpu_witness::kernel::witness::compact::{Dimensions, KernelInputs};
use vlean_hash as h;
use vlean_import::Import;
use vlean_record::Registry;
use vlean_refcheck::CheckedBatch;

/// Encoded bytes of the registry directory.
pub(crate) const DIRECTORY_LIMIT: u64 = 4 << 30;
/// How long to wait for the recorder to finish one partition.
const FOLLOW_TIMEOUT: Duration = Duration::from_secs(30 * 60);
/// Encoded bytes read to list the rows of one unit.
const UNIT_LIMIT: u64 = 4 << 30;
/// Rows listed at a time.
const NODES: usize = 1 << 12;
/// Padded cells for each row before anything is measured. A lower value than usual, so that the
/// first attempt is too large instead of too small.
const FIRST_CELLS: u64 = 200;
/// Stop growing a batch that uses this much of some limit.
const FULL: f64 = 0.85;
/// Once a longer cut is known not to fit, take one that uses this much of some limit. Another
/// attempt costs as much as the batch, and padding makes the gain uncertain.
const ENOUGH: f64 = 0.65;
/// Lower [`ENOUGH`] by this much for each attempt between a cut that fits and one that does not.
const RELAX: f64 = 0.1;
/// Take a cut when the shortest one that does not fit has at most this many times its rows.
const CLOSE: f64 = 1.15;
/// Rows of the item path table in the link circuit.
const PATH_ROWS: usize = 1 << 21;
/// Imports that one task opens. A list that fits in one chunk is opened on the calling thread.
const OPEN_CHUNK: usize = 64;

/// Seconds by planning stage. Stages that run at the same time overlap.
#[derive(Clone, Default, Serialize)]
#[serde(transparent)]
struct Phases(BTreeMap<&'static str, f64>);

impl Phases {
    fn add(&mut self, phase: &'static str, seconds: f64) {
        *self.0.entry(phase).or_default() += seconds;
    }
    fn measure<T>(&mut self, phase: &'static str, f: impl FnOnce() -> T) -> T {
        let (value, seconds) = timed(f);
        self.add(phase, seconds);
        value
    }
    fn merge(&mut self, other: &Self) {
        for (phase, seconds) in &other.0 {
            self.add(phase, *seconds);
        }
    }
}

fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let clock = Instant::now();
    let value = f();
    (value, clock.elapsed().as_secs_f64())
}

/// Where the certificates of accepted batches go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Certificates {
    /// Write every certificate to the plan.
    Persist,
    /// Only hand them to the consumer. [`Batch::certificate`] fails on the finished plan, so a
    /// lost kernel proof cannot be rebuilt from it.
    Memory,
    /// Lower the graph directly into compact rows. Only differential checks need a reference certificate.
    Direct,
}

/// A batch of a plan that may still fail. Its certificate was replayed, unless
/// `VLEAN_GPU_FAST_PLAN=1`: then only the kernel proof shows that it is valid.
pub struct AcceptedBatch {
    /// The index in [`Plan::batches`].
    pub index: usize,
    pub batch: Batch,
    /// Absent when direct lowering supplies the witness.
    pub certificate: Option<Certificate>,
    /// [`Plan::kernel_key`] of the plan.
    pub kernel_key: Words,
    pub budget: Budget,
    /// Estimated host memory for planning the next batch, on top of [`Shape::host_mib`] of the
    /// batches that the consumer holds. With a second lane it covers both. It is the same for the
    /// whole plan and is not taken from `budget.host_mib`, so that a streamed plan equals an offline
    /// one. The consumer has to admit it.
    pub planning_mib: u64,
    /// Rows from the exact shape measurement of the accepted certificate.
    pub measured: vlean_gpu_witness::kernel::witness::compact::KernelInputs,
}

type Accept<'a> = &'a mut dyn FnMut(AcceptedBatch) -> Result<()>;

/// The declarations of an export and which of them are published.
pub(crate) struct Inventory {
    pub(crate) sha256: [u8; 32],
    pub(crate) entries: Vec<Entry>,
    by_core: FxHashMap<Words, usize>,
    published: Vec<bool>,
}

impl Inventory {
    pub(crate) fn read(path: &Path) -> Result<Self> {
        Self::read_inner(path, None)
    }

    pub(crate) fn read_inner(
        path: &Path,
        openings: Option<&mut Vec<vlean_import::openings::Opening>>,
    ) -> Result<Self> {
        let mut hash = Sha256::new();
        let mut import = Import::new();
        vlean_import::stream(
            open_export(path)?,
            |bytes| hash.update(bytes),
            |batches| -> Result<()> {
                for batch in batches {
                    import.add(&batch?);
                }
                if let Some(out) = openings {
                    *out = import.finish_with_openings();
                } else {
                    import.finish();
                }
                Ok(())
            },
        )
        .wrap_err_with(|| format!("read export {}", path.display()))?;
        let skipped = &import.skipped;
        ensure!(
            skipped.units.is_empty()
                && skipped.unresolved.is_empty()
                && skipped.unsafe_or_partial.is_empty(),
            "the export has declarations that cannot be published: {} skipped units, \
             {} unresolved dependencies, unsafe or partial {:?}",
            skipped.units.len(),
            skipped.unresolved.len(),
            skipped.unsafe_or_partial
        );
        let cores = import.cores();
        let entries: Vec<_> = import
            .decls
            .iter()
            .map(|decl| {
                let mut axioms: Vec<_> = import.axiom_sets[decl.axioms as usize]
                    .iter()
                    .map(|&axiom| h::to_u32s(&import.decls[axiom as usize].address))
                    .collect();
                axioms.sort_unstable();
                Entry {
                    name: import.name_string(decl.name),
                    address: h::to_u32s(&decl.address),
                    info: h::to_u32s(&decl.info),
                    axioms,
                }
            })
            .collect();
        ensure!(!entries.is_empty(), "the export has no declarations");
        let by_core: FxHashMap<_, _> = cores.iter().map(h::to_u32s).zip(0..).collect();
        ensure!(
            by_core.len() == entries.len(),
            "the export repeats a declaration"
        );
        Ok(Self {
            sha256: hash.finalize().into(),
            published: vec![false; entries.len()],
            entries,
            by_core,
        })
    }

    /// Initial declarations count towards coverage only on an exact core
    /// match. A matching display name alone cannot satisfy an import.
    pub(crate) fn initial(&mut self) -> Result<(Accumulator, u64)> {
        let Some(path) = std::env::var_os("VLEAN_GPU_INITIAL") else {
            return Ok((Accumulator::default(), 0));
        };
        let (tree, depth) = Accumulator::initial(Path::new(&path))?;
        for (core, &i) in &self.by_core {
            self.published[i] = tree.contains(core);
        }
        Ok((tree, depth))
    }

    /// Catch wrong selections before proving when all roots are available.
    /// Names can repeat. The core checks in publish and open remain authoritative.
    fn check_selection(&self, registry: &dyn Source) -> Result<()> {
        let mut missing = FxHashMap::<&str, usize>::default();
        for (entry, &known) in self.entries.iter().zip(&self.published) {
            if !known {
                *missing.entry(&entry.name).or_default() += 1;
            }
        }
        for partition in 0..registry.partitions() {
            for root in registry.roots(partition)? {
                for name in &root.names {
                    let Some(count) = missing.get_mut(name.as_str()).filter(|n| **n > 0) else {
                        bail!("unexpected declaration {name} in selected registry");
                    };
                    *count -= 1;
                }
            }
        }
        if let Some(name) = missing
            .into_iter()
            .filter_map(|(name, n)| (n > 0).then_some(name))
            .min()
        {
            bail!("selected registry is missing {name}");
        }
        Ok(())
    }

    pub(crate) fn remaining(self) -> impl Iterator<Item = (usize, Entry)> {
        self.entries
            .into_iter()
            .enumerate()
            .zip(self.published)
            .filter_map(|(indexed, known)| (!known).then_some(indexed))
    }

    /// Take the entry of an exported core. Each can be taken once.
    fn publish(&mut self, core: Words) -> Result<Entry> {
        let &i = self
            .by_core
            .get(&core)
            .ok_or_eyre("a certificate exports a declaration that is not in the export")?;
        let entry = &self.entries[i];
        ensure!(
            !std::mem::replace(&mut self.published[i], true),
            "{} is exported twice",
            entry.name
        );
        Ok(entry.clone())
    }

    fn check_complete(&self) -> Result<()> {
        let missing: Vec<_> = (0..self.entries.len())
            .filter(|&i| !self.published[i])
            .collect();
        if let Some(&first) = missing.first() {
            bail!(
                "the registry does not cover {} of {} declarations, the first is {}",
                missing.len(),
                self.entries.len(),
                self.entries[first].name
            );
        }
        Ok(())
    }
}

/// Distinct derivations in the units from `start` on, counted as far as needed.
struct Rows {
    reader: Reader,
    start: usize,
    end: usize,
    /// First unit of the partition.
    base: usize,
    seen: Vec<u64>,
    distinct: u64,
    /// `totals[i]` counts units `start..start + i`.
    totals: Vec<u64>,
}

impl Rows {
    fn new(registry: &dyn Source, start: usize) -> Result<Self> {
        let size = registry.partition_size();
        let partition = start / size;
        let dag = registry.dag(partition)?;
        Ok(Self {
            reader: dag.reader(),
            start,
            end: registry.units().min((partition + 1) * size),
            base: partition * size,
            seen: vec![0; dag.nodes().div_ceil(64) as usize],
            distinct: 0,
            totals: vec![0],
        })
    }

    fn extend(&mut self, mut visit: impl FnMut(usize) -> Result<()>) -> Result<()> {
        let unit = self.start + self.totals.len() - 1 - self.base;
        self.reader.set_budget(UNIT_LIMIT);
        let nodes = self.reader.unit(unit as u64)?.nodes;
        for at in nodes.clone().step_by(NODES) {
            let chunk = at..nodes.end.min(at + NODES as u64);
            for id in self.reader.values(Table::UnitNodes, chunk)? {
                let (word, bit) = ((id / 64) as usize, 1 << (id % 64));
                let word = self.seen.get_mut(word).ok_or_eyre("invalid unit node")?;
                if *word & bit == 0 {
                    visit(id as usize)?;
                    self.distinct += 1;
                }
                *word |= bit;
            }
        }
        self.totals.push(self.distinct);
        Ok(())
    }

    fn get(&self, end: usize) -> u64 {
        self.totals[end - self.start]
    }

    /// The last end whose units have at most `rows` distinct rows, but at least one unit.
    fn last_within(&mut self, rows: u64) -> Result<usize> {
        while self.start + self.totals.len() <= self.end && self.distinct <= rows {
            self.extend(|_| Ok(()))?;
        }
        let count = self.totals.partition_point(|&total| total <= rows) - 1;
        Ok((self.start + count).max(self.start + 1))
    }
}

/// One measured prefix of the remaining units.
struct Attempt {
    end: usize,
    rows: u64,
    load: f64,
}

/// The search for one batch. The cost of a prefix grows with its rows up to the padding, so each
/// measurement predicts where the next cut should be.
struct Search {
    start: usize,
    /// The last possible end.
    end: usize,
    /// The longest prefix known to fit.
    fit: Option<Attempt>,
    /// The shortest prefix known not to fit.
    miss: Option<Attempt>,
    misses: i32,
    /// Attempts since both are known.
    refined: i32,
    /// Rows to try next.
    target: u64,
}

impl Search {
    fn new(start: usize, end: usize, target: u64) -> Self {
        Self {
            start,
            end,
            fit: None,
            miss: None,
            misses: 0,
            refined: 0,
            target,
        }
    }

    /// The next end to try, if `end` is the last one within the target.
    fn clamp(&self, end: usize) -> usize {
        let low = self.fit.as_ref().map_or(self.start, |fit| fit.end);
        let high = self.miss.as_ref().map_or(self.end, |miss| miss.end - 1);
        end.clamp(low + 1, high)
    }

    /// Clamping can force the same giant unit into the next attempt even when it
    /// exceeds the revised target. If that shortest possible extension still has
    /// almost all the rows of a miss, use the same threshold as one more refinement.
    /// For a small fit, stop only if adding one unit doubles the rows and still
    /// predicts a clear miss. The next batch starts with the untried unit.
    fn repeat_miss(&self, end: usize, rows: u64) -> bool {
        let (Some(fit), Some(miss)) = (&self.fit, &self.miss) else {
            return false;
        };
        if end != fit.end + 1 || rows <= self.target || (rows as f64) < 0.9 * miss.rows as f64 {
            return false;
        }
        fit.load >= ENOUGH - RELAX * f64::from(self.refined)
            || (rows >= fit.rows.saturating_mul(2)
                && rows as f64 * miss.load > 1.1 * miss.rows as f64)
    }

    /// Whether the longest prefix that fits should be taken after this attempt.
    fn record(&mut self, attempt: Attempt, fits: bool) -> bool {
        let predicted = attempt.rows as f64 / attempt.load;
        if fits {
            self.target = predicted as u64;
            self.fit = Some(attempt);
        } else {
            self.misses += 1;
            // Repeated misses mean that a large table crossed a power of two.
            self.target = (predicted * 0.98f64.powi(self.misses * self.misses)) as u64;
            self.miss = Some(attempt);
        }
        let Some(fit) = &self.fit else { return false };
        if fit.end == self.end || fit.load >= FULL {
            return true;
        }
        let Some(miss) = &self.miss else { return false };
        if miss.end - fit.end == 1
            || miss.rows as f64 <= fit.rows as f64 * CLOSE
            || fit.load >= ENOUGH - RELAX * f64::from(self.refined)
        {
            return true;
        }
        self.refined += 1;
        // Stay clear of both ends of the range that is left.
        let margin = (miss.rows - fit.rows) / 4;
        self.target = self.target.clamp(fit.rows + margin, miss.rows - margin);
        false
    }
}

/// The result of a replay and its seconds.
type Replayed = (
    std::result::Result<CheckedBatch, vlean_refcheck::Error>,
    f64,
);

enum Replay {
    /// In the background.
    Running(JoinHandle<Replayed>),
    Done(Replayed),
}

impl Replay {
    /// `running` is held until the replay ends, also when nobody waits for it.
    fn start(certificate: &Arc<Certificate>, running: &Arc<()>) -> Result<Self> {
        let (certificate, running) = (certificate.clone(), running.clone());
        let replay = move || {
            let _running = running;
            timed(|| vlean_refcheck::check(&certificate))
        };
        Ok(Self::Running(
            thread::Builder::new()
                .stack_size(crate::STACK)
                .spawn(replay)?,
        ))
    }

    fn is_running(&self) -> bool {
        matches!(self, Self::Running(thread) if !thread.is_finished())
    }

    fn join(self) -> Replayed {
        match self {
            Self::Running(thread) => thread
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            Self::Done(replayed) => replayed,
        }
    }

    fn finish(self) -> Self {
        Self::Done(self.join())
    }
}

/// How far the work on a candidate went.
enum Candidate {
    /// Already lowered by the current planner, a lane or prefetch. Admission still
    /// uses the actual number of earlier declarations when this reaches the queue.
    Direct(Box<Result<(Dimensions, KernelInputs, u64)>>),
    Assembled {
        certificate: Result<Arc<Certificate>>,
        /// The replay of the certificate, if it already started.
        replay: Option<Replay>,
    },
    /// `Err` holds the load of a batch that does not fit.
    Measured(Box<std::result::Result<Cut, Load>>),
}

impl Candidate {
    fn assemble(inputs: Inputs<'_>, units: Range<usize>, phases: &mut Phases) -> Self {
        let registry = inputs.registry;
        if inputs.certificates == Certificates::Direct {
            let mut last = Instant::now();
            let mut mark = |stage| {
                let now = Instant::now();
                let stage = if stage == "rows" {
                    "witness_rows"
                } else {
                    stage
                };
                phases.add(stage, now.duration_since(last).as_secs_f64());
                last = now;
            };
            let result = crate::assemble::direct_marked(
                registry,
                units,
                &inputs.kernel.circuit,
                inputs.programs,
                inputs.kernel.vk(),
                &mut mark,
            );
            mark("direct_finish");
            return Self::Direct(Box::new(result));
        }
        Self::Assembled {
            certificate: phases
                .measure("assemble", || assemble(registry, units))
                .map(Arc::new),
            replay: None,
        }
    }
}

/// Where the first candidate of a batch ends. It depends only on the batches before it.
struct Selection {
    predicted: Option<u64>,
    rows: Rows,
    search: Search,
    end: usize,
    phases: Phases,
}

impl Selection {
    fn initial(inputs: Inputs<'_>, start: usize, target: u64) -> Result<Self> {
        let registry = inputs.registry;
        if let Some(capacity) = inputs.forecast_capacity(start)? {
            let mut rows = Rows::new(registry, start)?;
            let published = inputs.published(start)?;
            let mut phases = Phases::default();
            let (end, cells) = phases.measure("forecast", || {
                forecast::select(&mut rows, inputs.kernel, capacity, published)
            })?;
            Ok(Self {
                predicted: Some(cells),
                end,
                search: Search::new(start, rows.end, target),
                rows,
                phases,
            })
        } else {
            Self::new(registry, start, target)
        }
    }

    fn new(registry: &dyn Source, start: usize, target: u64) -> Result<Self> {
        let mut phases = Phases::default();
        let mut rows = Rows::new(registry, start)?;
        let search = Search::new(start, rows.end, target);
        let last = phases.measure("rows", || rows.last_within(target))?;
        Ok(Self {
            predicted: None,
            end: search.clamp(last),
            rows,
            search,
            phases,
        })
    }
}

/// The first candidate of a batch.
struct First {
    selection: Selection,
    candidate: Candidate,
}

impl First {
    fn new(inputs: Inputs<'_>, start: usize, target: u64) -> Result<Self> {
        let mut selection = Selection::initial(inputs, start, target)?;
        let units = start..selection.end;
        let candidate = Candidate::assemble(inputs, units, &mut selection.phases);
        Ok(Self {
            selection,
            candidate,
        })
    }
}

/// A prefix of the remaining units that fits.
struct Cut {
    end: usize,
    certificate: Option<Arc<Certificate>>,
    rules: u64,
    shape: Shape,
    measured: Option<vlean_gpu_witness::kernel::witness::compact::KernelInputs>,
    load: Load,
    /// The replay of the certificate, if it already started.
    replay: Option<Replay>,
    /// The name of the certificate, if it is already known.
    key: Option<String>,
    /// What the witness commits to. Only set if nothing is replayed.
    commitments: Option<Commitments>,
}

/// What planning a candidate reads. Both lanes share it.
#[derive(Clone, Copy)]
struct Inputs<'i> {
    registry: &'i dyn Source,
    kernel: &'i Kernel,
    programs: &'i vlean_gpu_witness::kernel::witness::compact::Programs,
    budget: Budget,
    /// Capacity for the optional direct DAG estimate.
    forecast: Option<u64>,
    /// Keep the measured rows for the consumer.
    keep_rows: bool,
    /// Intermediate representation and persistence policy.
    certificates: Certificates,
    /// Maximum number of concurrently prepared candidates.
    lanes: usize,
    /// Do not replay certificates. The boundary comes from the witness, and an invalid certificate
    /// is only found when its kernel proof does not verify.
    fast: bool,
}

impl Inputs<'_> {
    fn forecast_capacity(self, start: usize) -> Result<Option<u64>> {
        let Some(capacity) = self.forecast else {
            return Ok(None);
        };
        let partition = self.registry.dag(start / self.registry.partition_size())?;
        Ok(forecast::useful(partition, capacity).then_some(capacity))
    }

    /// Declarations before unit `start`, from the registry alone. It equals
    /// [`Planner::published`] once all batches before `start` are accepted.
    fn published(self, start: usize) -> Result<usize> {
        let unit = start % self.registry.partition_size();
        let first = start - unit;
        let roots = self
            .registry
            .roots(first / self.registry.partition_size())?;
        let within: usize = roots[..unit].iter().map(|root| root.names.len()).sum();
        Ok(self.registry.published_before(first)? + within)
    }

    /// Measure a certificate for the units before `end`. `Err` holds the load of a batch that does
    /// not fit.
    fn measure(
        self,
        certificate: &Arc<Certificate>,
        end: usize,
        published: usize,
        phases: &mut Phases,
    ) -> Result<std::result::Result<Cut, Load>> {
        let copy = phases.measure("copy", || crate::assemble::copy::certificate(certificate));
        let (shape, load, measured) = phases.measure("measure", || {
            self.kernel
                .measure(self.programs, copy, self.budget, published)
        })?;
        if !load.fits() {
            return Ok(Err(load));
        }
        let commitments = self
            .fast
            .then(|| Commitments::of_witness(&measured))
            .transpose()?;
        Ok(Ok(Cut {
            end,
            certificate: Some(certificate.clone()),
            rules: certificate.rules.len() as u64,
            shape,
            measured: self.keep_rows.then_some(measured),
            load,
            replay: None,
            key: None,
            commitments,
        }))
    }

    /// Apply exactly the same shape limits after direct lowering. The cache
    /// identity uses the graph digest and interval instead of serializing all
    /// the intermediate rules. The worker verifies roots and proofs on any hit.
    fn admit_direct(
        self,
        units: Range<usize>,
        published: usize,
        (dims, measured, rules): (Dimensions, KernelInputs, u64),
    ) -> Result<std::result::Result<Cut, Load>> {
        let commitments = Commitments::of_witness(&measured)?;
        let hashes = self.kernel.link_hashes(
            published,
            commitments.imports.len(),
            commitments.exports.len(),
        );
        let (shape, load) =
            self.kernel
                .assess(self.programs, &dims, &measured, self.budget, hashes)?;
        if !load.fits() {
            return Ok(Err(load));
        }
        let dag = self
            .registry
            .dag(units.start / self.registry.partition_size())?;
        let key = Sha256::new_with_prefix(b"vlean-gpu-direct-v1")
            .chain_update(dag.checksum())
            .chain_update((units.start as u64).to_le_bytes())
            .chain_update((units.end as u64).to_le_bytes())
            .finalize();
        Ok(Ok(Cut {
            end: units.end,
            certificate: None,
            rules,
            shape,
            measured: Some(measured),
            load,
            replay: None,
            key: Some(files::hex(key)),
            commitments: Some(commitments),
        }))
    }

    /// As [`Self::measure`], and hash the certificate at the same time if it is not stored.
    fn measure_and_name(
        self,
        certificate: &Arc<Certificate>,
        end: usize,
        published: usize,
        phases: &mut Phases,
    ) -> Result<std::result::Result<Cut, Load>> {
        let (result, key) = thread::scope(|scope| {
            let key = (self.certificates == Certificates::Memory)
                .then(|| scope.spawn(|| timed(|| files::certificate_name(certificate))));
            let result = self.measure(certificate, end, published, phases);
            let key = key.map(|key| {
                key.join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            });
            (result, key)
        });
        let mut result = result?;
        if let (Ok(cut), Some((key, seconds))) = (&mut result, key) {
            phases.add("certificate", seconds);
            cut.key = Some(key?);
        }
        Ok(result)
    }

    fn lane_mib(self) -> u64 {
        self.kernel.lane_mib(self.budget, self.fast)
    }

    /// Host memory for planning in all lanes.
    fn planning_mib(self) -> u64 {
        self.lane_mib() * self.lanes as u64
    }
}

struct Planner<'a, 'i> {
    dir: &'a Path,
    inputs: Inputs<'i>,
    inventory: Inventory,
    tree: Accumulator,
    batches: Vec<Batch>,
    layout: Layout,
    /// Padded cells for each distinct row, from the last measurement.
    cells: u64,
    certificates: Certificates,
    consumer: Option<Accept<'a>>,
    unsynced: files::Unsynced,
    phases: Phases,
    /// Shared with every running replay.
    running: Arc<()>,
    /// Assemble the next first candidate, and start its replay, while a batch is accepted, if the
    /// memory allows it. The plan is the same.
    prefetch: bool,
    /// Ends the plan before the next batch.
    cancel: &'a AtomicBool,
}

impl<'i> Planner<'_, 'i> {
    /// A batch from `start` that is close to the largest one, starting from its `first` candidate.
    fn cut(&mut self, start: usize, first: First) -> Result<Cut> {
        let registry = self.inputs.registry;
        let First {
            selection,
            mut candidate,
        } = first;
        let Selection {
            mut predicted,
            mut rows,
            mut search,
            mut end,
            mut phases,
        } = selection;
        let mut best: Option<Cut> = None;
        loop {
            let count = rows.get(end);
            // Only the first attempt of a plan is meant to be too large.
            let likely =
                end == rows.end || !self.batches.is_empty() || best.is_some() || search.misses > 0;
            let result = match candidate {
                Candidate::Assembled {
                    certificate,
                    replay,
                } => self.attempt(certificate, replay, end, likely, &mut phases)?,
                Candidate::Measured(result) => *result,
                Candidate::Direct(result) => match *result {
                    Ok(packed) => self
                        .inputs
                        .admit_direct(start..end, self.published(), packed)?,
                    Err(error) if error.is::<Oversize>() => Err(Load::oversize()),
                    Err(error) => return Err(error),
                },
            };
            println!(
                "{}",
                json!({"event": "cut", "batch": self.batches.len(), "units": [start, end],
                    "rows": count, "fits": result.is_ok(), "predicted_cells":predicted,
                    "load": result.as_ref().map_or_else(Load::max, |cut| cut.load.max()),
                    "seconds": phases.0.values().sum::<f64>(), "phase_seconds": phases})
            );
            self.phases.merge(&phases);
            phases = Phases::default();
            let (load, fits) = match result {
                Ok(cut) => {
                    self.cells = (cut.shape.padded_cells / count.max(1)).max(1);
                    let load = cut.load.max();
                    best = Some(cut);
                    (load, true)
                }
                Err(load) => {
                    if end == start + 1 {
                        let size = registry.partition_size();
                        bail!(
                            "unit {start} ({}) does not fit in one kernel proof: {load}",
                            registry.roots(start / size)?[start % size].names.join(", ")
                        );
                    }
                    (load.max(), false)
                }
            };
            let attempt = Attempt {
                end,
                rows: count,
                load,
            };
            if (predicted.take().is_some() && fits) || search.record(attempt, fits) {
                break;
            }
            let last = phases.measure("rows", || rows.last_within(search.target))?;
            end = search.clamp(last);
            if search.repeat_miss(end, rows.get(end)) {
                self.phases.merge(&phases);
                break;
            }
            candidate = Candidate::assemble(self.inputs, start..end, &mut phases);
        }
        best.ok_or_eyre("no batch found")
    }

    /// Measure one assembled candidate. `Err` holds the load of a batch that does not fit.
    /// The replay starts at the same time if the candidate is `likely` to be taken, unless one of
    /// an earlier candidate still runs or its own `replay` already started. Nobody waits for the
    /// replay of a candidate that is not taken.
    fn attempt(
        &mut self,
        certificate: Result<Arc<Certificate>>,
        replay: Option<Replay>,
        end: usize,
        likely: bool,
        phases: &mut Phases,
    ) -> Result<std::result::Result<Cut, Load>> {
        let certificate = match certificate {
            Ok(certificate) => certificate,
            Err(error) if error.is::<Oversize>() => return Ok(Err(Load::oversize())),
            Err(error) => return Err(error),
        };
        if self.inputs.fast {
            let published = self.published();
            return if likely {
                self.inputs
                    .measure_and_name(&certificate, end, published, phases)
            } else {
                self.inputs.measure(&certificate, end, published, phases)
            };
        }
        let replay = match replay {
            None if likely && Arc::strong_count(&self.running) == 1 => {
                Some(Replay::start(&certificate, &self.running)?)
            }
            replay => replay,
        };
        let result = self
            .inputs
            .measure(&certificate, end, self.published(), phases)?;
        Ok(result.map(|cut| Cut { replay, ..cut }))
    }

    /// Declarations in the accepted batches.
    fn published(&self) -> usize {
        self.layout.iter().map(Vec::len).sum()
    }

    /// Replay a chosen batch unless planning is fast, place it in the accumulator, write its files
    /// and hand it over.
    fn accept(&mut self, start: usize, cut: Cut) -> Result<()> {
        let index = self.batches.len();
        let clock = Instant::now();
        let mut phases = Phases::default();
        let replay = match cut.replay {
            _ if self.inputs.fast => None,
            Some(replay) => Some(replay),
            None => Some(Replay::start(
                cut.certificate
                    .as_ref()
                    .ok_or_eyre("no replay certificate")?,
                &self.running,
            )?),
        };
        let (commitments, key) = thread::scope(|scope| -> Result<(Commitments, String)> {
            let (dir, unsynced) = (self.dir, &mut self.unsynced);
            let (certificates, certificate) = (self.certificates, cut.certificate.as_deref());
            let key = cut.key;
            let writer = scope.spawn(move || {
                timed(|| match (key, certificates, certificate) {
                    (Some(key), _, _) => Ok(key),
                    (None, Certificates::Persist, Some(certificate)) => {
                        files::store_certificate(dir, certificate, unsynced)
                    }
                    (None, Certificates::Memory, Some(certificate)) => {
                        files::certificate_name(certificate)
                    }
                    _ => bail!("missing batch key or certificate"),
                })
            });
            let commitments = match replay {
                Some(replay) => {
                    let (checked, seconds) = phases.measure("replay_wait", || replay.join());
                    phases.add("replay", seconds);
                    checked
                        .wrap_err_with(|| format!("replay batch {index}"))?
                        .into()
                }
                None => cut
                    .commitments
                    .ok_or_eyre("a fast cut has no commitments")?,
            };
            let (key, seconds) = writer
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            phases.add("certificate", seconds);
            Ok((commitments, key?))
        })?;
        let place = Instant::now();
        // The imports are opened under the root before this batch.
        let imports = open_imports(&self.tree, &commitments.imports)?;
        ensure!(
            imports
                .iter()
                .map(|(_, path)| path.len() + 1)
                .sum::<usize>()
                <= PATH_ROWS,
            "the import paths of batch {index} exceed the link circuit"
        );
        let cores = commitments
            .exports
            .iter()
            .copied()
            .map(commitments::core)
            .collect::<Result<Vec<_>>>()?;
        let entries = cores
            .iter()
            .map(|core| self.inventory.publish(h::to_u32s(core)))
            .collect::<Result<Vec<_>>>()?;
        let placement = self.tree.append(&cores)?;
        let before = h::to_u32s(&placement.before);
        let stored = StoredBoundary {
            before,
            anchor: h::to_u32s(&placement.anchor),
            anchor_path: placement.anchor_path,
            append: placement.append,
            imports,
            export_payloads: commitments.exports,
        };
        phases.add("place", place.elapsed().as_secs_f64());
        let boundary = phases.measure("boundary", || {
            files::store_boundary(self.dir, &stored, &mut self.unsynced)
        })?;
        let batch = Batch {
            key,
            units: start..cut.end,
            rows: cut.rules,
            shape: cut.shape,
            import_root: commitments.import_root,
            export_root: commitments.export_root,
            before,
            after: h::to_u32s(&placement.after),
            boundary,
        };
        println!(
            "{}",
            json!({"event": "batch", "index": index, "units": [start, cut.end],
                "declarations": entries.len(), "imports": commitments.imports.len(),
                "rows": batch.rows, "shape": batch.shape, "load": cut.load, "key": batch.key,
                "seconds": clock.elapsed().as_secs_f64(), "phase_seconds": phases})
        );
        self.batches.push(batch.clone());
        self.layout.push(entries);
        if let Some(consumer) = self.consumer.as_mut() {
            // Only a differential run needs an independent host reference for direct rows.
            let certificate = if self.certificates == Certificates::Direct
                && std::env::var_os("VLEAN_CHECK_DEVICE_TRACE").is_some()
            {
                Some(assemble(self.inputs.registry, start..cut.end)?)
            } else {
                cut.certificate.map(Arc::unwrap_or_clone)
            };
            let accepted = AcceptedBatch {
                measured: cut.measured.expect("streamed rows"),
                index,
                batch,
                certificate,
                kernel_key: h::to_u32s(&self.inputs.kernel.vk().pre_hash),
                budget: self.inputs.budget,
                planning_mib: self.inputs.planning_mib(),
            };
            phases
                .measure("consumer", || consumer(accepted))
                .wrap_err_with(|| format!("consume batch {index}"))?;
        }
        self.phases.merge(&phases);
        Ok(())
    }

    /// Whether one more certificate can be held until the consumer lets the planner continue. Up to
    /// that point it replaces the candidate that `planning_mib` covers, next to the best cut. A
    /// consumer that does not admit planning still prepares the batch, so it needs memory beside
    /// the batch. `planning_mib` covers several certificates and a replay, and half of it is enough.
    /// The replay of a candidate that was not taken holds another certificate, so none may run.
    /// `lane` is the memory of the second lane.
    fn can_prefetch(&self, cut: &Cut, lane: u64) -> bool {
        // At most one replay runs here. Look at the replay of the cut first, because it may end
        // between the two checks.
        let own = cut.replay.as_ref().is_some_and(Replay::is_running);
        let budget = self.inputs.budget;
        self.prefetch
            && (own || Arc::strong_count(&self.running) == 1)
            && cut.shape.host_mib() + lane + self.inputs.lane_mib() / 2 <= budget.host_mib
    }

    /// Whether the prefetched candidate can also be replayed beside the replay of the cut. All of
    /// `planning_mib` must fit beside the batch, and beside the one before it, which the consumer
    /// may still be proving.
    fn can_replay_ahead(&self, cut: &Cut, lane: u64) -> bool {
        if self.inputs.fast {
            return false;
        }
        let budget = self.inputs.budget;
        let planning = lane + self.inputs.lane_mib();
        let previous = self.batches.last().filter(|_| self.consumer.is_some());
        previous
            .map(|batch| batch.shape)
            .into_iter()
            .chain([cut.shape])
            .all(|shape| shape.host_mib() + planning <= budget.host_mib)
    }

    /// Accept a cut and assemble the first candidate after it at the same time. If the memory
    /// allows it, also start the replay that [`Self::attempt`] would start for that candidate.
    fn accept_and_prefetch(&mut self, start: usize, cut: Cut, lane: u64) -> Result<First> {
        let (inputs, next) = (self.inputs, cut.end);
        let target = self.target();
        let replay_ahead = AtomicBool::new(self.can_replay_ahead(&cut, lane));
        let running = self.running.clone();
        let prefetch = || {
            let mut first = First::new(inputs, next, target)?;
            if let Candidate::Assembled {
                certificate: Ok(certificate),
                replay,
            } = &mut first.candidate
            {
                if replay_ahead.load(Ordering::Relaxed) {
                    *replay = Some(Replay::start(certificate, &running)?);
                }
            }
            // Only running replays may hold it once this thread ends.
            drop(running);
            Ok(first)
        };
        thread::scope(|scope| {
            let first = thread::Builder::new()
                .stack_size(crate::STACK)
                .spawn_scoped(scope, prefetch)?;
            let accepted = self.accept(start, cut);
            if accepted.is_err() {
                replay_ahead.store(false, Ordering::Relaxed);
            }
            let first = self
                .phases
                .measure("prefetch_wait", || first.join())
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            if let Err(error) = accepted {
                // No replay outlives a failed batch.
                if let Ok(First {
                    candidate:
                        Candidate::Assembled {
                            replay: Some(replay),
                            ..
                        },
                    ..
                }) = first
                {
                    let _ = replay.join();
                }
                return Err(error);
            }
            first
        })
    }

    /// Rows that should fit in the next batch.
    fn target(&self) -> u64 {
        self.inputs.kernel.rows(self.inputs.budget, self.cells)
    }

    /// Start planning the partition after the one of unit `start`. The first batch has to be
    /// measured before that, because its target is no estimate. An abandoned replay holds memory
    /// that the lane needs, so none may run. A lane never waits for the recorder.
    fn open_lane<'s>(
        &self,
        scope: &'s Scope<'s, 'i>,
        start: usize,
        replay: Option<&Replay>,
    ) -> Result<Option<Lane<'s>>> {
        let size = self.inputs.registry.partition_size();
        let next = (start / size + 1).saturating_mul(size);
        let own = replay.is_some_and(Replay::is_running);
        let open = self.inputs.lanes > 1
            && self.cells != FIRST_CELLS
            && next < self.inputs.registry.units()
            && self.inputs.registry.ready(next / size)
            && (own || Arc::strong_count(&self.running) == 1);
        open.then(|| Lane::start(scope, self.inputs, next, self.target()))
            .transpose()
    }

    /// Make space for the consumer, which prepares this batch while a lane runs. The consumer waits
    /// with the next batch until it has released this one, or both planners fit beside it.
    fn make_room(&mut self, shape: Shape, lane: &mut Option<Lane<'_>>) {
        let budget = self.inputs.budget;
        let planning = self.inputs.lane_mib();
        let fits = |planning| shape.host_mib() + planning <= budget.host_mib;
        if self.consumer.is_none() || fits(planning) {
            return;
        }
        if let Some(running) = lane {
            self.phases.measure("room_wait", || running.wait());
            if !fits(planning / 2) {
                *lane = None;
            }
        }
    }

    fn cut_all<'s>(&mut self, scope: &'s Scope<'s, 'i>) -> Result<()> {
        let registry = self.inputs.registry;
        let (units, size) = (registry.units(), registry.partition_size());
        let mut start = 0;
        let mut prefetched = None;
        // An error drops the lane, which cancels it, and the scope joins it.
        let mut lane: Option<Lane<'s>> = None;
        // The same holds for the partitions that are read ahead.
        let mut ahead = ReadAhead::new();
        // One partition after those that can be planned at the same time.
        let distance = if self.inputs.lanes > 1 { 2 } else { 1 };
        while start < units {
            ensure!(
                !self.cancel.load(Ordering::Relaxed),
                "planning was cancelled"
            );
            let partition = start / size;
            if !registry.ready(partition) {
                self.phases.measure("follow_wait", || {
                    ahead.stop();
                    registry.dag(partition).map(|_| ())
                })?;
            }
            ahead.advance(scope, registry, partition + distance)?;
            let current = lane.take_if(|lane| lane.starts_at(start));
            if lane.is_none() {
                lane = self.open_lane(scope, start, None)?;
            }
            let target = self.target();
            if let Some(current) = current {
                let published = self.published();
                prefetched = self
                    .phases
                    .measure("lane_wait", || current.take(target, published));
                println!(
                    "{}",
                    json!({"event": "lane", "batch": self.batches.len(), "unit": start,
                        "used": prefetched.is_some()})
                );
            }
            let first = match prefetched.take() {
                Some(first) => first,
                None => First::new(self.inputs, start, target)?,
            };
            let cut = self.cut(start, first)?;
            let end = cut.end;
            ahead.advance(scope, registry, partition + distance)?;
            if lane.is_none() {
                lane = self.open_lane(scope, start, cut.replay.as_ref())?;
            }
            self.make_room(cut.shape, &mut lane);
            let planned = lane.as_ref().is_some_and(|lane| lane.starts_at(end));
            let planning = self.inputs.lane_mib();
            let planning = lane.as_mut().map_or(0, |lane| lane.reservation(planning));
            // A partition that is still recorded must not delay the batches before it.
            let ready = end < units && registry.ready(end / size);
            if ready && !planned && self.can_prefetch(&cut, planning) {
                prefetched = Some(self.accept_and_prefetch(start, cut, planning)?);
            } else {
                self.accept(start, cut)?;
            }
            start = end;
        }
        Ok(())
    }

    fn run(mut self) -> Result<(Plan, Phases)> {
        let lanes = self.inputs.lanes;
        thread::scope(|scope| {
            if lanes > 2 {
                self.cut_window(scope, lanes)
            } else {
                self.cut_all(scope)
            }
        })?;
        let registry = self.inputs.registry;
        self.inventory.check_complete()?;
        let checksum = self.phases.measure("registry_seal", || registry.finish());
        let registry_sha256 = files::hex(checksum.wrap_err("finish the registry")?);
        let clock = Instant::now();
        self.unsynced.finish()?;
        let layout = files::store_json(&self.dir.join("layout.json"), &self.layout)?;
        let mut plan = Plan {
            version: VERSION,
            initial: self
                .batches
                .first()
                .map(|b| b.before)
                .filter(|r| *r != h::to_u32s(&h::empty())),
            export_sha256: files::hex(self.inventory.sha256),
            registry_sha256,
            kernel_key: h::to_u32s(&self.inputs.kernel.vk().pre_hash),
            budget: self.inputs.budget,
            batches: self.batches,
            nodes: Vec::new(),
            layout,
        };
        plan.nodes = proof_tree(&plan.roots());
        plan.validate()?;
        let checksum = files::store_json(&self.dir.join("plan.json"), &plan)?;
        let sync = |directory: &str| fs::File::open(self.dir.join(directory))?.sync_all();
        for directory in ["certificates", "boundaries", "."] {
            sync(directory)?;
        }
        // The seal. Everything it covers is durable.
        let mut seal = fs::File::create_new(self.dir.join("plan.sha256"))?;
        writeln!(seal, "{checksum}")?;
        seal.sync_all()?;
        sync(".")?;
        self.phases.add("seal", clock.elapsed().as_secs_f64());
        Ok((plan, self.phases))
    }
}

/// A plan directory, removed on drop unless it is kept.
struct Unfinished {
    dir: PathBuf,
    keep: bool,
}

impl Unfinished {
    fn create(dir: PathBuf) -> Result<Self> {
        fs::create_dir(&dir).wrap_err_with(|| format!("create {}", dir.display()))?;
        let unfinished = Self { dir, keep: false };
        for directory in ["certificates", "boundaries"] {
            fs::create_dir(unfinished.dir.join(directory))?;
        }
        Ok(unfinished)
    }
}

impl Drop for Unfinished {
    fn drop(&mut self) {
        if !self.keep {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }
}

fn check_absent(output: &Path) -> Result<()> {
    ensure!(
        output.symlink_metadata().is_err(),
        "output {} already exists",
        output.display()
    );
    Ok(())
}

fn sync_parent(output: &Path) -> Result<()> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    Ok(fs::File::open(parent)?.sync_all()?)
}

fn report(output: &Path, plan: &Plan, phases: &Phases, clock: Instant) {
    println!(
        "{}",
        json!({"event": "plan", "output": output, "batches": plan.batches.len(),
            "nodes": plan.nodes.len(), "root": plan.batches[plan.batches.len() - 1].after,
            "seconds": clock.elapsed().as_secs_f64(), "phase_seconds": phases})
    );
}

/// Plan the whole export and create the directory `output`. Call it on a thread with a stack of
/// [`crate::STACK`] bytes.
pub fn plan(registry: &Path, export: &Path, output: &Path, budget: Budget) -> Result<Plan> {
    let clock = Instant::now();
    budget.validate()?;
    // Nothing proves these batches yet, so they are always replayed.
    let mode = Mode {
        jobs: jobs()?,
        fast: false,
        prefetch: prefetch(),
        follow: None,
        cancel: &AtomicBool::new(false),
    };
    check_absent(output)?;
    let name = output.file_name().ok_or_eyre("invalid output directory")?;
    let mut staged = name.to_owned();
    staged.push(format!(".partial-{}", std::process::id()));
    let staged = Unfinished::create(output.with_file_name(staged))?;
    let (plan, phases) = fill(
        registry,
        export,
        &staged.dir,
        budget,
        Certificates::Persist,
        None,
        mode,
    )?;
    check_absent(output)?;
    fs::rename(&staged.dir, output).wrap_err_with(|| format!("create {}", output.display()))?;
    sync_parent(output)?;
    report(output, &plan, &phases, clock);
    Ok(plan)
}

/// Plan like [`plan`], and hand every batch to `accept` before the next one is cut. `accept` runs
/// on the calling thread, so no other batch is cut or handed over while it blocks. With
/// `VLEAN_GPU_PREFETCH=1` the first candidate of the next batch can still be assembled and
/// replayed in the background during that time. With `VLEAN_GPU_PLAN_JOBS=2` a second lane plans
/// the next partition, if the host budget is enough for two planners. With [`Certificates::Direct`]
/// and three or four jobs, a window of candidates can span or share partitions. Speculation
/// preserves acceptance order and cuts. An error from `accept` ends the plan.
///
/// With `VLEAN_GPU_FAST_PLAN=1` no certificate is replayed. The plan of valid certificates is the
/// same. An invalid one can be handed over and even sealed, so the consumer must verify a kernel
/// proof of every batch against its roots, as it must before it uses any plan.
///
/// With `VLEAN_GPU_FOLLOW=1` the registry can still be recorded. It must have several partitions.
/// The next partitions are verified in the background. Each one is used, also by the prefetch and
/// the second lane, only once it is complete and verified, and an invalid one is an error only
/// after all batches before it. The checksum of the whole registry is verified before the plan is
/// sealed. The plan is the same.
///
/// `output` is created at its final path, and the files of a batch exist and stay there when the
/// batch is handed over. The plan is sealed last: until then [`Plan::load`] refuses `output`, and
/// the batches say nothing about the whole export. If planning fails after the first call of
/// `accept`, the unsealed directory stays, because a consumer may still be using it.
pub fn plan_stream(
    registry: &Path,
    export: &Path,
    output: &Path,
    budget: Budget,
    certificates: Certificates,
    accept: impl FnMut(AcceptedBatch) -> Result<()>,
) -> Result<Plan> {
    let cancel = AtomicBool::new(false);
    plan_stream_interruptible(
        registry,
        export,
        output,
        budget,
        certificates,
        accept,
        &cancel,
    )
}

/// As [`plan_stream`], but fail soon after `cancel` is set. It ends a wait for the recorder, and
/// otherwise planning stops before the next batch. It does not interrupt `accept`.
pub fn plan_stream_interruptible(
    registry: &Path,
    export: &Path,
    output: &Path,
    budget: Budget,
    certificates: Certificates,
    mut accept: impl FnMut(AcceptedBatch) -> Result<()>,
    cancel: &AtomicBool,
) -> Result<Plan> {
    let clock = Instant::now();
    budget.validate()?;
    let mode = Mode {
        jobs: jobs()?,
        fast: fast(std::env::var_os("VLEAN_GPU_FAST_PLAN"))?,
        prefetch: prefetch(),
        follow: switch("VLEAN_GPU_FOLLOW")?.then_some(FOLLOW_TIMEOUT),
        cancel,
    };
    ensure!(
        certificates != Certificates::Direct || mode.fast,
        "direct lowering requires VLEAN_GPU_FAST_PLAN=1"
    );
    check_absent(output)?;
    let mut unfinished = Unfinished::create(output.to_owned())?;
    // Informational only. This file must never control proof acceptance or cache reuse.
    if mode.fast {
        let mut note = fs::File::create_new(output.join("no-replay.txt"))?;
        writeln!(
            note,
            "The planner derived commitments from the witness without certificate replay."
        )?;
        writeln!(
            note,
            "For diagnostics, repeat the stream in a fresh directory with VLEAN_GPU_FAST_PLAN=0 VLEAN_GPU_DIRECT=0 VLEAN_GPU_PLAN_JOBS=1."
        )?;
        writeln!(
            note,
            "Keep the original registry, budgets and VLEAN_GPU_DAG_SIZING={} to reproduce the cuts.",
            u8::from(dag_sizing()?)
        )?;
        note.sync_all()?;
    }
    let keep = &mut unfinished.keep;
    let (plan, phases) = fill(
        registry,
        export,
        output,
        budget,
        certificates,
        Some(&mut |batch| {
            *keep = true;
            accept(batch)
        }),
        mode,
    )?;
    sync_parent(output)?;
    report(output, &plan, &phases, clock);
    Ok(plan)
}

/// How to plan. Nothing here changes the plan.
#[derive(Clone, Copy)]
struct Mode<'c> {
    /// Maximum number of batches to prepare concurrently.
    jobs: usize,
    /// See [`Inputs::fast`].
    fast: bool,
    /// See [`Planner::prefetch`].
    prefetch: bool,
    /// Read a registry that is still recorded, and wait at most this long for each partition.
    follow: Option<Duration>,
    /// See [`Planner::cancel`]. It also ends every wait for the recorder.
    cancel: &'c AtomicBool,
}

/// Open the declaration of each import under the current root, in order. The error is that of the
/// first import that fails.
fn open_imports(tree: &Accumulator, imports: &[[Words; 3]]) -> Result<Vec<(Words, Vec<Step>)>> {
    let open = |chunk: &[[Words; 3]]| -> Result<Vec<_>> {
        chunk
            .iter()
            .map(|&import| {
                let core = h::to_u32s(&commitments::core(import)?);
                Ok((core, tree.open(core)?))
            })
            .collect()
    };
    if imports.len() <= OPEN_CHUNK {
        return open(imports);
    }
    // A parallel collect into a `Result` could return the error of a later chunk.
    let chunks: Vec<Result<Vec<_>>> = imports.par_chunks(OPEN_CHUNK).map(open).collect();
    let mut opened = Vec::with_capacity(imports.len());
    for chunk in chunks {
        opened.extend(chunk?);
    }
    Ok(opened)
}

fn prefetch() -> bool {
    std::env::var_os("VLEAN_GPU_PREFETCH").is_some_and(|value| value == "1")
}

fn dag_sizing() -> Result<bool> {
    switch("VLEAN_GPU_DAG_SIZING")
}

pub(crate) fn switch(name: &str) -> Result<bool> {
    match std::env::var_os(name) {
        None => Ok(false),
        Some(value) if value == "0" => Ok(false),
        Some(value) if value == "1" => Ok(true),
        Some(value) => bail!("{name} is {value:?}, expected 0 or 1"),
    }
}

fn fast(value: Option<std::ffi::OsString>) -> Result<bool> {
    match value {
        None => Ok(false),
        Some(value) if value == "0" => Ok(false),
        Some(value) if value == "1" => Ok(true),
        Some(value) => bail!("VLEAN_GPU_FAST_PLAN is {value:?}, expected 0 or 1"),
    }
}

/// Maximum number of batches to prepare concurrently.
fn jobs() -> Result<usize> {
    match std::env::var_os("VLEAN_GPU_PLAN_JOBS") {
        None => Ok(1),
        Some(value) if value == "1" => Ok(1),
        Some(value) if value == "2" => Ok(2),
        Some(value) if value == "3" => Ok(3),
        Some(value) if value == "4" => Ok(4),
        Some(value) => bail!("VLEAN_GPU_PLAN_JOBS is {value:?}, expected 1 to 4"),
    }
}

/// Write a sealed plan to the directory `dir`.
fn fill<'a>(
    registry: &Path,
    export: &Path,
    dir: &'a Path,
    budget: Budget,
    certificates: Certificates,
    consumer: Option<Accept<'a>>,
    mode: Mode<'a>,
) -> Result<(Plan, Phases)> {
    let clock = Instant::now();
    let Mode { jobs, fast, .. } = mode;
    let mut phases = Phases::default();
    let (registry, mut inventory, mut kernel) = thread::scope(|scope| {
        let inventory = thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, || timed(|| Inventory::read(export)))?;
        let kernel = scope.spawn(|| timed(Kernel::new));
        let registry = phases
            .measure("registry", || -> Result<Box<dyn Source + 'a>> {
                Ok(match mode.follow {
                    None => Box::new(Registry::open(registry, DIRECTORY_LIMIT)?),
                    Some(timeout) => Box::new(Following::open(
                        registry,
                        DIRECTORY_LIMIT,
                        timeout,
                        mode.cancel,
                    )?),
                })
            })
            .wrap_err_with(|| format!("open registry {}", registry.display()));
        let join = |_| eyre!("an input thread panicked");
        let (inventory, seconds) = inventory.join().map_err(join)?;
        phases.add("inventory", seconds);
        let (kernel, seconds) = kernel.join().map_err(join)?;
        phases.add("kernel_key", seconds);
        Ok::<_, eyre::Report>((registry?, inventory?, kernel))
    })?;
    ensure!(
        registry.input_sha256() == inventory.sha256,
        "the registry was recorded from another export"
    );
    let (tree, depth) = phases.measure("initial", || inventory.initial())?;
    kernel.initial_depth = depth;
    if tree.root() != h::empty() && mode.follow.is_none() {
        inventory.check_selection(&*registry)?;
    }
    let covered = inventory.published.iter().filter(|&&b| b).count();
    let programs = kernel.programs()?;
    ensure!(
        certificates != Certificates::Direct || (fast && consumer.is_some()),
        "direct lowering requires a fast stream"
    );
    ensure!(
        jobs <= 2 || certificates == Certificates::Direct,
        "three or four planning jobs require direct lowering"
    );
    let lanes = (2..=jobs)
        .rev()
        .find(|&n| kernel.lanes_mib(budget, fast, n) <= budget.host_mib)
        .unwrap_or(1);
    let inputs = Inputs {
        registry: &*registry,
        kernel: &kernel,
        programs: &programs,
        budget,
        forecast: dag_sizing()?.then(|| kernel.capacity(budget)),
        keep_rows: consumer.is_some(),
        certificates,
        lanes,
        fast,
    };
    println!(
        "{}",
        json!({"event": "input", "units": registry.units(),
            "partitions": registry.partitions(), "following": mode.follow.is_some(), "direct": certificates == Certificates::Direct,
            "declarations": inventory.entries.len(), "covered_by_initial": covered,
            "budget": budget, "dag_sizing":inputs.forecast.is_some(), "mode": if fast { "fast" } else { "replay" },
            "planning_mib": consumer.is_some().then(|| inputs.planning_mib()),
            "second_lane": inputs.lanes > 1, "planning_jobs":inputs.lanes,
            "second_lane_host_mib": (jobs > 1).then(|| kernel.two_lanes_mib(budget, fast)),
            "seconds": clock.elapsed().as_secs_f64(), "phase_seconds": phases})
    );
    Planner {
        dir,
        inputs,
        inventory,
        tree,
        batches: Vec::new(),
        layout: Vec::new(),
        cells: FIRST_CELLS,
        certificates,
        consumer,
        unsynced: files::Unsynced::default(),
        phases,
        running: Arc::new(()),
        prefetch: mode.prefetch,
        cancel: mode.cancel,
    }
    .run()
}

#[cfg(test)]
static NEVER: AtomicBool = AtomicBool::new(false);

#[cfg(test)]
mod fast_tests;
#[cfg(test)]
mod follow_tests;
#[cfg(test)]
mod lane_tests;

#[cfg(test)]
mod tests {
    use super::*;

    /// Ends tried from unit 0, one unit per row, and the end taken.
    fn search(end: usize, target: u64, load: impl Fn(usize) -> f64) -> (Vec<usize>, usize) {
        let mut search = Search::new(0, end, target);
        let mut tried = Vec::new();
        loop {
            let end = search.clamp(search.target as usize);
            tried.push(end);
            let load = load(end);
            let attempt = Attempt {
                end,
                rows: end as u64,
                load,
            };
            if search.record(attempt, load <= 1.0) {
                return (tried, search.fit.unwrap().end);
            }
        }
    }

    /// Padding doubles the cost at `step`.
    fn padded(step: usize, low: f64) -> impl Fn(usize) -> f64 {
        move |end| if end < step { low } else { 2.0 * low }
    }

    #[test]
    fn parallel_openings_keep_the_order_and_the_first_error() -> Result<()> {
        let import = |i: u32| [[i, 1, 0, 0, 0, 0, 0, 0], [2; 8], [3; 8]];
        let count = 5 * OPEN_CHUNK + 7;
        let published: Vec<_> = (0..count as u32).map(import).collect();
        let cores = published
            .iter()
            .map(|&import| commitments::core(import))
            .collect::<Result<Vec<_>>>()?;
        let mut tree = Accumulator::default();
        for batch in cores.chunks(100) {
            tree.append(batch)?;
        }
        // Another order than that of the leaves, with one import twice.
        let mut imports: Vec<_> = published.into_iter().rev().collect();
        imports.push(imports[3]);
        let serial = |imports: &[[Words; 3]]| {
            imports
                .iter()
                .map(|&import| {
                    let core = h::to_u32s(&commitments::core(import)?);
                    Ok((core, tree.open(core)?))
                })
                .collect::<Result<Vec<_>>>()
        };
        let pairs = |opened: Vec<(Words, Vec<Step>)>| -> Vec<_> {
            let step = |step: Step| (step.sibling, step.current_on_right);
            opened
                .into_iter()
                .map(|(core, path)| (core, path.into_iter().map(step).collect::<Vec<_>>()))
                .collect()
        };
        for len in [0, OPEN_CHUNK, OPEN_CHUNK + 1, imports.len()] {
            let opened = open_imports(&tree, &imports[..len])?;
            assert_eq!(pairs(opened), pairs(serial(&imports[..len])?));
        }

        // One import is not published and the other is not canonical, in both orders.
        let mut messages = Vec::new();
        for (missing, malformed) in [(1, 4), (4, 1)] {
            let mut imports = imports.clone();
            imports[missing * OPEN_CHUNK + 5] = import(u32::from(u16::MAX));
            imports[malformed * OPEN_CHUNK + 5] = [[u32::MAX; 8]; 3];
            let error = open_imports(&tree, &imports).unwrap_err().to_string();
            assert_eq!(error, serial(&imports).unwrap_err().to_string());
            messages.push(error);
        }
        assert_ne!(messages[0], messages[1]);
        Ok(())
    }

    #[test]
    fn a_good_cut_ends_the_search_once_a_longer_one_fails() {
        // It fits first, then one attempt to grow fails.
        assert_eq!(
            search(2000, 1000, padded(1200, 0.67)),
            (vec![1000, 1492], 1000)
        );
        // It fails first.
        let (tried, taken) = search(2000, 1500, padded(1200, 0.67));
        assert_eq!((tried.len(), taken), (2, tried[1]));
    }

    #[test]
    fn avoid_remeasuring_a_clear_miss_when_one_unit_doubles_the_rows() {
        // Full Init. The extension from 48,690 to 48,691 alone adds 4.9M rows.
        let mut search = Search::new(47_104, 49_152, 3_059_111);
        assert!(!search.record(
            Attempt {
                end: 48_690,
                rows: 3_059_111,
                load: 0.359
            },
            true
        ));
        assert!(!search.repeat_miss(48_691, 7_959_674));
        assert!(!search.record(
            Attempt {
                end: 48_934,
                rows: 8_526_529,
                load: 1.236
            },
            false
        ));
        assert_eq!(search.clamp(48_690), 48_691);
        assert!(search.repeat_miss(48_691, 7_959_674));
        // A shorter extension, a divisible prefix or a near miss merits measurement.
        assert!(!search.repeat_miss(48_691, 6_500_000));
        assert!(!search.repeat_miss(48_692, 7_959_674));
        search.miss.as_mut().unwrap().load = 1.02;
        assert!(!search.repeat_miss(48_691, 7_959_674));
    }

    #[test]
    fn a_large_mathlib_unit_bridges_almost_the_entire_gap_to_a_miss() {
        let mut search = Search::new(11_720, 12_288, 5_446_056);
        assert!(!search.record(
            Attempt {
                end: 11_821,
                rows: 5_446_056,
                load: 0.638
            },
            true
        ));
        assert!(!search.record(
            Attempt {
                end: 11_823,
                rows: 8_442_760,
                load: 1.025
            },
            false
        ));
        assert_eq!(search.clamp(11_821), 11_822);
        assert!(search.repeat_miss(11_822, 8_187_529));
        assert!(!search.repeat_miss(11_822, 7_500_000));
        search.fit.as_mut().unwrap().load = 0.4;
        assert!(!search.repeat_miss(11_822, 8_187_529));
    }

    #[test]
    fn small_cuts_still_grow() {
        // Nothing failed yet, so a good cut is not enough.
        assert_eq!(search(2000, 1000, |end| end as f64 / 1400.0).1, 1400);
        // Nothing is left to add.
        assert_eq!(search(1000, 1000, |_| 0.2), (vec![1000], 1000));
        // One attempt between a poor cut and a failure, but not a second.
        let (tried, taken) = search(2000, 1000, padded(1100, 0.6));
        assert_eq!((tried.len(), taken), (3, 1000));
        // A very poor cut is improved for longer.
        let step = |end| if end < 1500 { end as f64 / 5000.0 } else { 1.1 };
        let (tried, taken) = search(4000, 1000, step);
        assert!(tried.len() > 3 && taken > 1300, "{tried:?} {taken}");
    }

    #[test]
    fn every_search_ends_with_a_prefix_that_fits() {
        for step in 2..200 {
            for low in [0.01, 0.3, 0.51, 0.64, 0.7, 0.9] {
                for target in [1, 50, 199, 1000] {
                    let (tried, taken) =
                        search(200, target, |end| if end < step { low } else { 1.3 });
                    assert!(taken < step && tried.len() < 20, "{step} {low} {tried:?}");
                }
            }
        }
    }
}
