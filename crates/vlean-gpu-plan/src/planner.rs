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
use serde_json::json;
use sha2::{Digest as _, Sha256};
use std::{
    fs,
    io::Write,
    ops::Range,
    path::{Path, PathBuf},
    thread,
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

/// A prefix of the remaining units that fits.
struct Cut {
    end: usize,
    certificate: Certificate,
    shape: Shape,
    load: Load,
    /// The replay of the certificate, if it already ran.
    checked: Option<CheckedBatch>,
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
            let end = rows
                .last_within(&mut self.registry, target)?
                .clamp(low + 1, over - 1);
            let count = rows.get(end);
            let clock = Instant::now();
            let result = self.attempt(start..end, end == rows.end)?;
            println!(
                "{}",
                json!({"event": "cut", "batch": self.batches.len(), "units": [start, end],
                    "rows": count, "fits": result.is_ok(),
                    "load": result.as_ref().map_or_else(Load::max, |cut| cut.load.max()),
                    "seconds": clock.elapsed().as_secs_f64()})
            );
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
    /// The replay runs at the same time if the candidate is `likely` to be taken.
    fn attempt(
        &mut self,
        units: Range<usize>,
        likely: bool,
    ) -> Result<std::result::Result<Cut, Load>> {
        let end = units.end;
        let certificate = match assemble(&mut self.registry, units) {
            Ok(certificate) => certificate,
            Err(error) if error.is::<Oversize>() => return Ok(Err(Load::oversize())),
            Err(error) => return Err(error),
        };
        let published = self.layout.iter().map(Vec::len).sum();
        let copy = certificate.clone();
        let (measured, checked) = thread::scope(|scope| -> Result<_> {
            let replay = likely
                .then(|| {
                    thread::Builder::new()
                        .stack_size(crate::STACK)
                        .spawn_scoped(scope, || vlean_refcheck::check(&certificate))
                })
                .transpose()?;
            let measured = self.kernel.measure(copy, self.budget, published);
            let checked = replay.map(|replay| {
                replay
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            });
            Ok((measured?, checked))
        })?;
        let (shape, load) = measured;
        if !load.fits() {
            return Ok(Err(load));
        }
        Ok(Ok(Cut {
            end,
            certificate,
            shape,
            load,
            checked: checked
                .transpose()
                .wrap_err_with(|| format!("replay batch {}", self.batches.len()))?,
        }))
    }

    /// Replay a chosen batch, place it in the accumulator and write its files.
    fn accept(&mut self, start: usize, cut: Cut) -> Result<()> {
        let index = self.batches.len();
        let clock = Instant::now();
        let (checked, key) = thread::scope(|scope| -> Result<(CheckedBatch, String)> {
            let writer = scope.spawn(|| files::store_certificate(self.dir, &cut.certificate));
            let checked = match cut.checked {
                Some(checked) => checked,
                None => vlean_refcheck::check(&cut.certificate)
                    .wrap_err_with(|| format!("replay batch {index}"))?,
            };
            let key = writer
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))?;
            Ok((checked, key))
        })?;
        let core = |core: &vlean_refcheck::Core| -> Result<h::Digest> {
            Ok(h::core(
                &crate::digest(core.address)?,
                &crate::digest(core.info)?,
                &crate::digest(core.axioms)?,
            ))
        };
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
        let boundary = files::store_boundary(
            self.dir,
            &StoredBoundary {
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
            },
        )?;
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
                "seconds": clock.elapsed().as_secs_f64()})
        );
        self.batches.push(batch);
        self.layout.push(entries);
        Ok(())
    }

    fn run(mut self) -> Result<Plan> {
        let units = self.registry.roots().len();
        let mut start = 0;
        while start < units {
            let cut = self.cut(start)?;
            let end = cut.end;
            self.accept(start, cut)?;
            start = end;
        }
        self.inventory.check_complete()?;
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
        let mut seal = fs::File::create_new(self.dir.join("plan.sha256"))?;
        writeln!(seal, "{checksum}")?;
        seal.sync_all()?;
        for directory in ["certificates", "boundaries", "."] {
            fs::File::open(self.dir.join(directory))?.sync_all()?;
        }
        Ok(plan)
    }
}

/// Removes an unfinished plan.
struct Staged(PathBuf);
impl Drop for Staged {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Plan the whole export and create the directory `output`. Call it on a thread with a stack of
/// [`crate::STACK`] bytes.
pub fn plan(registry: &Path, export: &Path, output: &Path, budget: Budget) -> Result<Plan> {
    let clock = Instant::now();
    budget.validate()?;
    let exists = || output.symlink_metadata().is_ok();
    ensure!(!exists(), "output {} already exists", output.display());
    let name = output.file_name().ok_or_eyre("invalid output directory")?;
    let mut staged = name.to_owned();
    staged.push(format!(".partial-{}", std::process::id()));
    let staged = Staged(output.with_file_name(staged));
    fs::create_dir(&staged.0).wrap_err_with(|| format!("create {}", staged.0.display()))?;
    for directory in ["certificates", "boundaries"] {
        fs::create_dir(staged.0.join(directory))?;
    }

    let (registry, inventory, kernel) = thread::scope(|scope| {
        let inventory = thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, || Inventory::read(export))?;
        let kernel = scope.spawn(Kernel::new);
        let registry = Registry::open(registry, DIRECTORY_LIMIT)
            .wrap_err_with(|| format!("open registry {}", registry.display()));
        let join = |_| eyre!("an input thread panicked");
        Ok::<_, eyre::Report>((
            registry?,
            inventory.join().map_err(join)??,
            kernel.join().map_err(join)?,
        ))
    })?;
    ensure!(
        registry.input_sha256() == inventory.sha256,
        "the registry was recorded from another export"
    );
    println!(
        "{}",
        json!({"event": "input", "units": registry.roots().len(),
            "partitions": registry.partitions().len(), "declarations": inventory.entries.len(),
            "budget": budget, "seconds": clock.elapsed().as_secs_f64()})
    );
    let plan = Planner {
        dir: &staged.0,
        registry,
        kernel,
        budget,
        inventory,
        tree: Accumulator::default(),
        batches: Vec::new(),
        layout: Vec::new(),
        cells: FIRST_CELLS,
    }
    .run()?;
    ensure!(!exists(), "output {} already exists", output.display());
    fs::rename(&staged.0, output).wrap_err_with(|| format!("create {}", output.display()))?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::File::open(parent)?.sync_all()?;
    println!(
        "{}",
        json!({"event": "plan", "output": output, "batches": plan.batches.len(),
            "nodes": plan.nodes.len(), "root": plan.batches[plan.batches.len() - 1].after,
            "seconds": clock.elapsed().as_secs_f64()})
    );
    Ok(plan)
}
