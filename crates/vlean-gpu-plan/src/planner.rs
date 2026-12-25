//! Cut a registry into the largest batches that fit, and write the plan.
use crate::{
    assemble::{assemble, Oversize},
    files,
    shape::{Budget, Kernel, Load},
    tree::{proof_tree, Accumulator},
    Batch, Entry, Layout, Plan, Shape, StoredBoundary, Words, VERSION,
};
use eyre::{bail, ensure, eyre, OptionExt, Result, WrapErr};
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
    sync::Arc,
    thread::{self, JoinHandle},
    time::Instant,
};
use vlean_cert::Certificate;
use vlean_hash as h;
use vlean_import::Import;
use vlean_record::Registry;
use vlean_refcheck::CheckedBatch;
use vlean_verify::wire::open_input;

/// Encoded bytes of the registry directory.
const DIRECTORY_LIMIT: u64 = 4 << 30;
/// Encoded bytes read to list the rows of one unit.
const UNIT_LIMIT: u64 = 4 << 30;
/// Padded cells for each row before anything is measured. A lower value than usual, so that the
/// first attempt is too large instead of too small.
const FIRST_CELLS: u64 = 200;
/// Stop growing a batch that uses this much of some limit.
const FULL: f64 = 0.85;
/// Take a cut when the shortest one that does not fit has at most this many times its rows.
const CLOSE: f64 = 1.15;
/// Rows of the item path table in the link circuit.
const PATH_ROWS: usize = 1 << 21;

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
}

/// A replayed batch of a plan that may still fail.
pub struct AcceptedBatch {
    /// The index in [`Plan::batches`].
    pub index: usize,
    pub batch: Batch,
    /// The replayed certificate that `batch.key` names.
    pub certificate: Certificate,
    /// [`Plan::kernel_key`] of the plan.
    pub kernel_key: Words,
    pub budget: Budget,
    /// Rows from the exact shape measurement of the accepted certificate.
    pub measured: vlean_gpu_witness::kernel::witness::Measured,
}

type Accept<'a> = &'a mut dyn FnMut(AcceptedBatch) -> Result<()>;

/// The declarations of an export and which of them are published.
struct Inventory {
    sha256: [u8; 32],
    entries: Vec<Entry>,
    by_core: FxHashMap<Words, usize>,
    published: Vec<bool>,
}

impl Inventory {
    fn read(path: &Path) -> Result<Self> {
        let mut hash = Sha256::new();
        let mut import = Import::new();
        vlean_import::stream(
            open_input(path)?,
            |bytes| hash.update(bytes),
            |batches| -> Result<()> {
                for batch in batches {
                    import.add(&batch?);
                }
                import.finish();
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
    start: usize,
    end: usize,
    /// First node ID of the partition.
    base: u64,
    seen: Vec<u64>,
    distinct: u64,
    /// `totals[i]` counts units `start..start + i`.
    totals: Vec<u64>,
}

impl Rows {
    fn new(registry: &Registry, start: usize) -> Self {
        let size = registry.partition_size();
        let partition = start / size;
        let nodes = |i: usize| registry.partitions()[i].nodes();
        Self {
            start,
            end: registry.roots().len().min((partition + 1) * size),
            base: (0..partition).map(nodes).sum(),
            seen: vec![0; nodes(partition).div_ceil(64) as usize],
            distinct: 0,
            totals: vec![0],
        }
    }

    fn extend(&mut self, registry: &mut Registry) -> Result<()> {
        let unit = self.start + self.totals.len() - 1;
        registry.visit_node_ids(unit, UNIT_LIMIT, |id| {
            let id = id - self.base;
            let (word, bit) = ((id / 64) as usize, 1 << (id % 64));
            self.distinct += u64::from(self.seen[word] & bit == 0);
            self.seen[word] |= bit;
        })?;
        self.totals.push(self.distinct);
        Ok(())
    }

    fn get(&self, end: usize) -> u64 {
        self.totals[end - self.start]
    }

    /// The last end whose units have at most `rows` distinct rows, but at least one unit.
    fn last_within(&mut self, registry: &mut Registry, rows: u64) -> Result<usize> {
        while self.start + self.totals.len() <= self.end && self.distinct <= rows {
            self.extend(registry)?;
        }
        let count = self.totals.partition_point(|&total| total <= rows) - 1;
        Ok((self.start + count).max(self.start + 1))
    }
}

/// A replay in the background and its seconds.
struct Replay(
    JoinHandle<(
        std::result::Result<CheckedBatch, vlean_refcheck::Error>,
        f64,
    )>,
);

impl Replay {
    /// `running` is held until the replay ends, also when nobody waits for it.
    fn start(certificate: &Arc<Certificate>, running: &Arc<()>) -> Result<Self> {
        let (certificate, running) = (certificate.clone(), running.clone());
        let replay = move || {
            let _running = running;
            timed(|| vlean_refcheck::check(&certificate))
        };
        Ok(Self(
            thread::Builder::new()
                .stack_size(crate::STACK)
                .spawn(replay)?,
        ))
    }
}

/// A prefix of the remaining units that fits.
struct Cut {
    end: usize,
    certificate: Arc<Certificate>,
    shape: Shape,
    measured: Option<vlean_gpu_witness::kernel::witness::Measured>,
    load: Load,
    /// The replay of the certificate, if it already started.
    replay: Option<Replay>,
}

struct Planner<'a> {
    dir: &'a Path,
    registry: Registry,
    kernel: Kernel,
    budget: Budget,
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
}

impl Planner<'_> {
    /// A batch from `start` that is close to the largest one. The cost of a prefix grows with
    /// its rows up to the padding, so each measurement predicts where the next cut should be.
    fn cut(&mut self, start: usize) -> Result<Cut> {
        let mut rows = Rows::new(&self.registry, start);
        let mut best: Option<Cut> = None;
        // The shortest prefix known not to fit.
        let mut over = rows.end + 1;
        let mut misses = 0;
        let mut target = self.kernel.rows(self.budget, self.cells);
        loop {
            let low = best.as_ref().map_or(start, |cut| cut.end);
            let mut phases = Phases::default();
            let end = phases
                .measure("rows", || rows.last_within(&mut self.registry, target))?
                .clamp(low + 1, over - 1);
            let count = rows.get(end);
            // Only the first attempt of a plan is meant to be too large.
            let likely =
                end == rows.end || !self.batches.is_empty() || best.is_some() || misses > 0;
            let clock = Instant::now();
            let result = self.attempt(start..end, likely, &mut phases)?;
            println!(
                "{}",
                json!({"event": "cut", "batch": self.batches.len(), "units": [start, end],
                    "rows": count, "fits": result.is_ok(),
                    "load": result.as_ref().map_or_else(Load::max, |cut| cut.load.max()),
                    "seconds": clock.elapsed().as_secs_f64(), "phase_seconds": phases})
            );
            self.phases.merge(&phases);
            match result {
                Ok(cut) => {
                    let load = cut.load.max();
                    self.cells = (cut.shape.padded_cells / count.max(1)).max(1);
                    best = Some(cut);
                    if end == rows.end || load >= FULL {
                        break;
                    }
                    target = (count as f64 / load) as u64;
                }
                Err(load) => {
                    ensure!(
                        end > start + 1,
                        "unit {start} ({}) does not fit in one kernel proof: {load}",
                        self.registry.roots()[start].names.join(", ")
                    );
                    over = end;
                    misses += 1;
                    // Repeated misses mean that a large table crossed a power of two.
                    target = (count as f64 / load.max() * 0.98f64.powi(misses * misses)) as u64;
                }
            }
            if let Some(cut) = best.as_ref().filter(|_| over <= rows.end) {
                let (low, high) = (rows.get(cut.end), rows.get(over));
                if over - cut.end == 1 || high as f64 <= low as f64 * CLOSE {
                    break;
                }
                // Stay clear of both ends of the range that is left.
                let margin = (high - low) / 4;
                target = target.clamp(low + margin, high - margin);
            }
        }
        best.ok_or_eyre("no batch found")
    }

    /// Assemble and measure one candidate. `Err` holds the load of a batch that does not fit.
    /// The replay starts at the same time if the candidate is `likely` to be taken, unless one of
    /// an earlier candidate still runs. Nobody waits for the replay of a candidate that is not.
    fn attempt(
        &mut self,
        units: Range<usize>,
        likely: bool,
        phases: &mut Phases,
    ) -> Result<std::result::Result<Cut, Load>> {
        let end = units.end;
        let certificate = match phases.measure("assemble", || assemble(&mut self.registry, units)) {
            Ok(certificate) => certificate,
            Err(error) if error.is::<Oversize>() => return Ok(Err(Load::oversize())),
            Err(error) => return Err(error),
        };
        let published = self.layout.iter().map(Vec::len).sum();
        let certificate = Arc::new(certificate);
        let replay = (likely && Arc::strong_count(&self.running) == 1)
            .then(|| Replay::start(&certificate, &self.running))
            .transpose()?;
        let copy = phases.measure("copy", || Certificate::clone(&certificate));
        let (shape, load, measured) = phases.measure("measure", || {
            self.kernel.measure(copy, self.budget, published)
        })?;
        if !load.fits() {
            return Ok(Err(load));
        }
        Ok(Ok(Cut {
            end,
            certificate,
            shape,
            measured: self.consumer.is_some().then_some(measured),
            load,
            replay,
        }))
    }

    /// Replay a chosen batch, place it in the accumulator, write its files and hand it over.
    fn accept(&mut self, start: usize, cut: Cut) -> Result<()> {
        let index = self.batches.len();
        let clock = Instant::now();
        let mut phases = Phases::default();
        let replay = match cut.replay {
            Some(replay) => replay,
            None => Replay::start(&cut.certificate, &self.running)?,
        };
        let (checked, key) = thread::scope(|scope| -> Result<(CheckedBatch, String)> {
            let (dir, unsynced) = (self.dir, &mut self.unsynced);
            let (certificates, certificate) = (self.certificates, &cut.certificate);
            let writer = scope.spawn(move || {
                timed(|| match certificates {
                    Certificates::Persist => files::store_certificate(dir, certificate, unsynced),
                    Certificates::Memory => files::certificate_name(certificate),
                })
            });
            let (checked, seconds) = phases
                .measure("replay_wait", || replay.0.join())
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            phases.add("replay", seconds);
            let checked = checked.wrap_err_with(|| format!("replay batch {index}"))?;
            let (key, seconds) = writer
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            phases.add("certificate", seconds);
            Ok((checked, key?))
        })?;
        let core = |core: &vlean_refcheck::Core| -> Result<h::Digest> {
            Ok(h::core(
                &crate::digest(core.address)?,
                &crate::digest(core.info)?,
                &crate::digest(core.axioms)?,
            ))
        };
        let place = Instant::now();
        // The imports are opened under the root before this batch.
        let imports = checked
            .imports
            .iter()
            .map(|import| {
                let core = h::to_u32s(&core(import)?);
                Ok((core, self.tree.open(core)?))
            })
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            imports
                .iter()
                .map(|(_, path)| path.len() + 1)
                .sum::<usize>()
                <= PATH_ROWS,
            "the import paths of batch {index} exceed the link circuit"
        );
        let cores = checked
            .exports
            .iter()
            .map(core)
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
            export_payloads: checked
                .exports
                .iter()
                .map(|core| [core.address, core.info, core.axioms])
                .collect(),
        };
        phases.add("place", place.elapsed().as_secs_f64());
        let boundary = phases.measure("boundary", || {
            files::store_boundary(self.dir, &stored, &mut self.unsynced)
        })?;
        let batch = Batch {
            key,
            units: start..cut.end,
            rows: cut.certificate.rules.len() as u64,
            shape: cut.shape,
            import_root: checked.import_chain,
            export_root: checked.export_root,
            before,
            after: h::to_u32s(&placement.after),
            boundary,
        };
        println!(
            "{}",
            json!({"event": "batch", "index": index, "units": [start, cut.end],
                "declarations": entries.len(), "imports": checked.imports.len(),
                "rows": batch.rows, "shape": batch.shape, "load": cut.load, "key": batch.key,
                "seconds": clock.elapsed().as_secs_f64(), "phase_seconds": phases})
        );
        self.batches.push(batch.clone());
        self.layout.push(entries);
        if let Some(consumer) = self.consumer.as_mut() {
            let accepted = AcceptedBatch {
                measured: cut.measured.expect("streamed rows"),
                index,
                batch,
                // The replay has ended, so this is the only reference.
                certificate: Arc::unwrap_or_clone(cut.certificate),
                kernel_key: h::to_u32s(&self.kernel.vk().pre_hash),
                budget: self.budget,
            };
            phases
                .measure("consumer", || consumer(accepted))
                .wrap_err_with(|| format!("consume batch {index}"))?;
        }
        self.phases.merge(&phases);
        Ok(())
    }

    fn run(mut self) -> Result<(Plan, Phases)> {
        let units = self.registry.roots().len();
        let mut start = 0;
        while start < units {
            let cut = self.cut(start)?;
            let end = cut.end;
            self.accept(start, cut)?;
            start = end;
        }
        self.inventory.check_complete()?;
        let clock = Instant::now();
        self.unsynced.finish()?;
        let layout = files::store_json(&self.dir.join("layout.json"), &self.layout)?;
        let mut plan = Plan {
            version: VERSION,
            export_sha256: files::hex(self.inventory.sha256),
            registry_sha256: files::hex(self.registry.checksum()),
            kernel_key: h::to_u32s(&self.kernel.vk().pre_hash),
            budget: self.budget,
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
    )?;
    check_absent(output)?;
    fs::rename(&staged.dir, output).wrap_err_with(|| format!("create {}", output.display()))?;
    sync_parent(output)?;
    report(output, &plan, &phases, clock);
    Ok(plan)
}

/// Plan like [`plan`], and hand every batch to `accept` before the next one is planned. `accept`
/// runs on the calling thread, so planning waits while it blocks. An error from it ends the plan.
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
    mut accept: impl FnMut(AcceptedBatch) -> Result<()>,
) -> Result<Plan> {
    let clock = Instant::now();
    budget.validate()?;
    check_absent(output)?;
    let mut unfinished = Unfinished::create(output.to_owned())?;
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
    )?;
    sync_parent(output)?;
    report(output, &plan, &phases, clock);
    Ok(plan)
}

/// Write a sealed plan to the directory `dir`.
fn fill<'a>(
    registry: &Path,
    export: &Path,
    dir: &'a Path,
    budget: Budget,
    certificates: Certificates,
    consumer: Option<Accept<'a>>,
) -> Result<(Plan, Phases)> {
    let clock = Instant::now();
    let mut phases = Phases::default();
    let (registry, inventory, kernel) = thread::scope(|scope| {
        let inventory = thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, || timed(|| Inventory::read(export)))?;
        let kernel = scope.spawn(|| timed(Kernel::new));
        let registry = phases
            .measure("registry", || Registry::open(registry, DIRECTORY_LIMIT))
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
    println!(
        "{}",
        json!({"event": "input", "units": registry.roots().len(),
            "partitions": registry.partitions().len(), "declarations": inventory.entries.len(),
            "budget": budget, "seconds": clock.elapsed().as_secs_f64(),
            "phase_seconds": phases})
    );
    Planner {
        dir,
        registry,
        kernel,
        budget,
        inventory,
        tree: Accumulator::default(),
        batches: Vec::new(),
        layout: Vec::new(),
        cells: FIRST_CELLS,
        certificates,
        consumer,
        unsynced: files::Unsynced::default(),
        phases,
        running: Arc::new(()),
    }
    .run()
}
