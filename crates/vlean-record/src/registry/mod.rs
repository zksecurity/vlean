//! The recorder's side of the derivation graph: write one graph per recording
//! partition, and rebuild the certificate of a unit from it. The file itself is
//! described in `vlean_dag`, which consumers can use without this crate.
mod decode;
mod encode;
mod index;
mod intern;
mod order;
mod parallel;
mod requested;
mod schedule;
mod scratch;
mod shared;

use super::{members, Recorder};
use eyre::{ensure, OptionExt, Result, WrapErr};
pub use requested::Unrecorded;
use std::{
    fs::File,
    ops::Range,
    path::Path,
    sync::atomic::{AtomicBool, Ordering::Relaxed},
    time::{Duration, Instant},
};
use vlean_cert::{Certificate, Id};
pub use vlean_dag::Slot;
use vlean_dag::{write_library, Dag, Library, Reader, Table, Writer};
use vlean_refcheck::dependencies::RowDependencies;

/// One root per admission unit, including all members of an inductive block.
#[derive(Debug)]
pub struct Root {
    pub names: Vec<String>,
    /// Zero for a unit that [`Recorder::export_requested`] left out.
    pub rows: u64,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub units: u64,
    /// Rows of all units, counted once per use.
    pub occurrences: u64,
    /// Distinct rule rows.
    pub unique_rules: u64,
    /// Distinct derivations. Equal rows with different providers count apart.
    pub unique_nodes: u64,
    /// Edges between distinct derivations, and from them to imports.
    pub premises: u64,
}

impl Stats {
    fn add(&mut self, other: Self) -> Result<()> {
        let sum = |a: u64, b| a.checked_add(b).ok_or_eyre("registry count overflow");
        self.units = sum(self.units, other.units)?;
        self.occurrences = sum(self.occurrences, other.occurrences)?;
        self.unique_rules = sum(self.unique_rules, other.unique_rules)?;
        self.unique_nodes = sum(self.unique_nodes, other.unique_nodes)?;
        self.premises = sum(self.premises, other.premises)?;
        Ok(())
    }
}

/// Maximum number of whole admission units in a default partition.
pub const DEFAULT_PARTITION_SIZE: usize = 4096;

/// Where a premise of a row comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provider {
    /// The index of a row in the same certificate.
    Row(usize),
    /// A rank-zero fact about a declaration from another unit.
    Import {
        /// The slot in the certificate.
        slot: Id,
        /// Its symbol in this partition.
        symbol: u64,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Premise {
    pub slot: Slot,
    pub provider: Provider,
}

/// The resolved premises of each row of a certificate. Following them leads to
/// a row again only within a group, see [`vlean_dag::Reader::group`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Premises {
    ends: Vec<usize>,
    items: Vec<Premise>,
}

impl Premises {
    fn new(rows: impl IntoIterator<Item = impl IntoIterator<Item = Premise>>) -> Self {
        let mut items = Vec::new();
        let ends = rows
            .into_iter()
            .map(|row| {
                items.extend(row);
                items.len()
            })
            .collect();
        Self { ends, items }
    }

    /// The number of rows.
    pub fn len(&self) -> usize {
        self.ends.len()
    }
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Ranked premises by index, then structural ones in the order in which
    /// the rule reads them. A premise that the rule skips has no entry.
    pub fn row(&self, i: usize) -> &[Premise] {
        let start = i.checked_sub(1).map_or(0, |i| self.ends[i]);
        &self.items[start..self.ends[i]]
    }
}

enum Output<'a> {
    New(&'a Path),
    WithExport(&'a Path, File),
}

impl Recorder {
    /// Record every addressable unit. Multiple workers intern their own units.
    /// Final IDs follow export order regardless of which worker finished first.
    pub fn export(&self, path: &Path, workers: usize) -> Result<Stats> {
        self.export_partitioned(path, workers, DEFAULT_PARTITION_SIZE, u64::MAX)
    }

    /// Deduplicate within each consecutive partition of at most `partition_size`
    /// admission units. Use `usize::MAX` for one graph over the entire input.
    /// `index_bytes` sets an additional limit in bytes on the
    /// anonymous memory used for lookup slots. A limit of zero puts every
    /// slot table in a scratch file. File cache, key buffers, the import and
    /// active certificates are outside this limit.
    pub fn export_partitioned(
        &self,
        path: &Path,
        workers: usize,
        partition_size: usize,
        index_bytes: u64,
    ) -> Result<Stats> {
        let jobs = parallel::jobs()?;
        self.export_with(path, workers, partition_size, index_bytes, jobs)
    }

    /// Append the graph to the recording from which this recorder was loaded
    /// using [`vlean_dag::begin_standalone`]. Scratch files go beside it.
    pub fn append_to_recording(
        &self,
        path: &Path,
        file: File,
        workers: usize,
        partition_size: usize,
        index_bytes: u64,
    ) -> Result<Stats> {
        self.export_units(
            Output::WithExport(path, file),
            Scope::All,
            workers,
            partition_size,
            index_bytes,
            parallel::jobs()?,
        )
    }

    /// Like [`Self::export_partitioned`] for some units of the export only.
    /// `units` are strictly increasing indices of [`Self::declarations`]. The
    /// library numbers them from zero and partitions them by that number. All
    /// earlier declarations remain available as imports, selected or not.
    pub fn export_selected(
        &self,
        path: &Path,
        units: &[usize],
        workers: usize,
        partition_size: usize,
        index_bytes: u64,
    ) -> Result<Stats> {
        check_units(units, self.declarations().len())?;
        let jobs = parallel::jobs()?;
        self.export_units(
            Output::New(path),
            Scope::Selected(units),
            workers,
            partition_size,
            index_bytes,
            jobs,
        )
    }

    /// `jobs` is an upper limit on the partitions that are recorded at a time.
    /// The file does not depend on it.
    fn export_with(
        &self,
        path: &Path,
        workers: usize,
        partition_size: usize,
        index_bytes: u64,
        jobs: usize,
    ) -> Result<Stats> {
        self.export_units(
            Output::New(path),
            Scope::All,
            workers,
            partition_size,
            index_bytes,
            jobs,
        )
    }

    fn export_units(
        &self,
        output: Output<'_>,
        scope: Scope<'_>,
        workers: usize,
        partition_size: usize,
        index_bytes: u64,
        jobs: usize,
    ) -> Result<Stats> {
        let count = match scope {
            Scope::Selected(units) => units.len(),
            Scope::All | Scope::Requested(_) => self.declarations().len(),
        };
        ensure!(
            count > 0 && workers > 0,
            "expected declarations and a positive worker count"
        );
        ensure!(partition_size > 0, "expected a positive partition size");
        let workers = workers.min(count);
        let mut pools = parallel::split(workers, jobs.min(count.div_ceil(partition_size)));
        for size in &mut pools {
            *size = (*size).min(partition_size);
        }
        let share_workers = match std::env::var("VLEAN_RECORD_SHARED_WORKERS").as_deref() {
            Ok("0") | Err(std::env::VarError::NotPresent) => false,
            Ok("1") => pools.len() > 1,
            _ => eyre::bail!("VLEAN_RECORD_SHARED_WORKERS must be 0 or 1"),
        };
        let (path, file) = match output {
            Output::New(path) => (path, Writer::create(path)?),
            Output::WithExport(path, file) => (path, file),
        };
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut totals = Stats::default();
        // Keep the installed declaration prefix. Rebuilding it from the start
        // of the export for every partition would be quadratic.
        let counters = schedule::Counters::split(&pools);
        let mut pools: Vec<_> = pools
            .into_iter()
            .zip(counters)
            .map(|(size, counters)| Pool {
                workers: (0..size).map(|_| self.worker()).collect(),
                counters,
            })
            .collect();
        let shares = pools.len() as u64;
        let setup = Setup {
            input: self.input_sha256,
            shared: share_workers.then(|| shared::Workers::from_pools(&mut pools)),
            dir,
            scope,
            index_bytes: index_bytes / shares,
            shares,
            // A partition starting while another pool holds a large certificate
            // must not subtract those live rows from its allowance twice.
            shared_pressure: (shares > 1).then(|| pressure(headroom_bytes())),
            verbose: std::env::var_os("VLEAN_RECORD_PROGRESS").is_some(),
        };
        let record = |pool: &mut Pool, file, range: Range<usize>, stop: &AtomicBool| {
            if setup.verbose {
                eprintln!("Recording units {}..{} of {count}", range.start, range.end);
            }
            Self::record_partition(pool, file, range, &setup, stop)
        };
        if let [pool] = &mut pools[..] {
            let stop = AtomicBool::new(false);
            write_library(
                file,
                self.input_sha256,
                count,
                partition_size,
                |file, range| {
                    let stats = record(pool, file, range, &stop)?;
                    totals.add(stats.ok_or_eyre("recording stopped")?)
                },
            )?;
            return Ok(totals);
        }
        let window = parallel::window(pools.len());
        parallel::run(
            &mut pools,
            count.div_ceil(partition_size),
            window,
            |pool, partition, stop| {
                let first = partition * partition_size;
                let range = first..count.min(first.saturating_add(partition_size));
                let start = Instant::now();
                let file = scratch::unnamed_file(dir)?;
                let stats = record(pool, file.try_clone()?, range.clone(), stop)?;
                if setup.verbose && stats.is_some() {
                    eprintln!(
                        "Staged units {}..{} in {:.3}s",
                        range.start,
                        range.end,
                        start.elapsed().as_secs_f64()
                    );
                }
                Ok(stats.map(|stats| parallel::Staged { file, stats }))
            },
            |finished| {
                write_library(
                    file,
                    self.input_sha256,
                    count,
                    partition_size,
                    |mut file, range| {
                        finished.commit(|staged| {
                            let start = Instant::now();
                            let (stats, bytes) = staged.append(&mut file)?;
                            if setup.verbose {
                                eprintln!(
                                    "Appended units {}..{}, {bytes} bytes in {:.3}s",
                                    range.start,
                                    range.end,
                                    start.elapsed().as_secs_f64()
                                );
                            }
                            totals.add(stats)
                        })
                    },
                )
            },
        )?;
        Ok(totals)
    }

    /// Returns nothing if `stop` was set before all units were recorded.
    fn record_partition(
        pool: &mut Pool,
        file: std::fs::File,
        units: Range<usize>,
        setup: &Setup<'_>,
        stop: &AtomicBool,
    ) -> Result<Option<Stats>> {
        let count = units.len();
        let workers = pool.counters.len().min(count);
        let counters = pool.counters.clone();
        let pool = &mut pool.workers;
        let input = setup.input;
        // Size the resident index for 40% of available memory. Use one fifth
        // for active certificates at an estimated 2 KiB per live row. This is
        // backpressure between admissions, never a limit on an individual term.
        // Split index space between pools, but count live rows across all pools.
        let bytes = headroom_bytes();
        let interner = intern::Interner::new(
            setup.dir,
            setup.index_bytes.min(bytes / setup.shares / 5 * 2),
        )?;
        // With a single recording worker the calling thread would otherwise
        // sit idle until layout. Let it index the preceding unit, as in the
        // original streaming exporter. Keep a live counter for each queued
        // unit and one each for the producer and consumer. FIFO order makes
        // it safe to reuse the oldest counter once the send completes.
        // Pools must not add a thread each to the requested workers.
        const QUEUED: usize = 8;
        let overlap = workers == 1
            && setup.shares == 1
            && count > 1
            && std::thread::available_parallelism().is_ok_and(|n| n.get() > 1);
        let queue = schedule::Schedule::new(
            count,
            if overlap {
                schedule::Counters::split(&[QUEUED + 2]).remove(0)
            } else if let Some(shared) = &setup.shared {
                shared.counters()
            } else {
                counters
            },
            setup.shared_pressure.unwrap_or_else(|| pressure(bytes)),
            setup.verbose,
        );
        let run = |recorder: &mut Recorder,
                   mut worker,
                   send: Option<std::sync::mpsc::SyncSender<_>>|
         -> Result<()> {
            recorder.release_scratch();
            let mut writer = interner.worker();
            let mut shapes = encode::Shapes::default();
            while let Some(job) = queue.take(worker) {
                if stop.load(Relaxed) {
                    break; // Dropping the job stops the other workers.
                }
                let ready = recorder.prepare(setup.scope, units.start, job, &mut shapes)?;
                if let Some(send) = &send {
                    if send.send(ready).is_err() {
                        break; // The calling thread has the write error.
                    }
                    worker = (worker + 1) % (QUEUED + 2);
                } else {
                    ready.intern(&mut writer)?;
                }
            }
            if setup.shared.is_some() {
                writer.flush()
            } else {
                writer.finish()
            }
        };
        if let Some(shared) = &setup.shared {
            let slot = shared.record(units.start, units.end, stop, |recorder, worker| {
                run(recorder, worker, None)
            })?;
            if stop.load(Relaxed) {
                return Ok(None);
            }
            return slot
                .ok_or_eyre("no recorder for partition layout")?
                .layout(workers, |n| interner.finish(file, input, n))
                .map(Some);
        }
        let pool = &mut pool[..workers];
        std::thread::scope(|scope| -> Result<()> {
            let thread = || std::thread::Builder::new().stack_size(128 << 20);
            if overlap {
                let (send, receive) = std::sync::mpsc::sync_channel(QUEUED);
                let handle =
                    thread().spawn_scoped(scope, move || run(&mut pool[0], 0, Some(send)))?;
                let mut writer = interner.worker();
                for ready in receive {
                    ready.intern(&mut writer)?;
                }
                handle
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e))?;
                return writer.finish();
            }
            let mut handles = Vec::new();
            for (worker, recorder) in pool.iter_mut().enumerate() {
                handles.push(thread().spawn_scoped(scope, move || run(recorder, worker, None))?);
            }
            for handle in handles {
                handle
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e))?;
            }
            Ok(())
        })?;
        if stop.load(Relaxed) {
            return Ok(None);
        }
        interner.finish(file, input, workers).map(Some)
    }

    /// Record one unit of the partition whose first unit in the library is `first`.
    fn prepare<'a>(
        &mut self,
        scope: Scope<'_>,
        first: usize,
        job: schedule::Job<'a>,
        shapes: &mut encode::Shapes,
    ) -> Result<Prepared<'a>> {
        let i = scope.index(first + job.unit);
        let names: Vec<_> = members(&self.declarations()[i])
            .into_iter()
            .map(|c| self.name(c))
            .collect();
        let context = || format!("recording unit {i} ({})", names[0]);
        let requested::Derived {
            cert,
            premises,
            elapsed: [emit, replay],
        } = match scope {
            Scope::Requested(requested) => requested.derive(self, i, job.live),
            Scope::All | Scope::Selected(_) => self
                .derive(i, None, job.live)
                .map_err(eyre::Report::from)
                .wrap_err_with(context)?,
        };
        let replayed = Instant::now();
        let unit = encode::encode(job.unit, &cert, premises, shapes).wrap_err_with(context)?;
        drop(cert);
        Ok(Prepared {
            job,
            names,
            unit,
            elapsed: [emit, replay, replayed.elapsed(), Duration::ZERO],
        })
    }
}

/// The units of a library.
#[derive(Clone, Copy)]
enum Scope<'a> {
    /// Each unit of the export.
    All,
    /// Only these, numbered from zero.
    Selected(&'a [usize]),
    /// Each unit of the export. Those that are not requested are empty.
    Requested(&'a requested::Requested<'a>),
}

impl Scope<'_> {
    /// The index in the export of a unit of the library.
    fn index(self, unit: usize) -> usize {
        match self {
            Self::Selected(units) => units[unit],
            Self::All | Self::Requested(_) => unit,
        }
    }
}

fn check_units(units: &[usize], count: usize) -> Result<()> {
    ensure!(!units.is_empty(), "expected at least one selected unit");
    ensure!(
        units.is_sorted_by(|a, b| a < b),
        "selected units must be strictly increasing"
    );
    let last = units[units.len() - 1];
    ensure!(
        last < count,
        "selected unit {last} is outside the export of {count} units"
    );
    Ok(())
}

fn headroom_bytes() -> u64 {
    crate::memory_headroom_mib()
        .unwrap_or(1024)
        .saturating_mul(1 << 20)
}

fn pressure(bytes: u64) -> usize {
    (bytes / 5 / 2048) as usize
}

struct Pool {
    workers: Vec<Recorder>,
    counters: schedule::Counters,
}

/// What all partitions of an export have in common.
struct Setup<'a> {
    input: [u8; 32],
    shared: Option<shared::Workers<Recorder>>,
    /// The directory for scratch files.
    dir: &'a Path,
    scope: Scope<'a>,
    /// The limit for the lookup slots of one partition.
    index_bytes: u64,
    /// The number of partitions that are recorded at a time.
    shares: u64,
    shared_pressure: Option<usize>,
    verbose: bool,
}

struct Prepared<'a> {
    job: schedule::Job<'a>,
    names: Vec<String>,
    unit: encode::Unit,
    elapsed: [Duration; 4],
}

impl Prepared<'_> {
    fn intern(mut self, writer: &mut intern::Worker<'_>) -> Result<()> {
        let start = Instant::now();
        let i = self.job.unit;
        writer
            .unit(i, &self.names, &self.unit)
            .wrap_err_with(|| format!("interning unit {i} ({})", self.names[0]))?;
        let rows = self.unit.row_shapes.len();
        drop(self.unit);
        self.elapsed[3] = start.elapsed();
        self.job.complete(rows, self.elapsed);
        Ok(())
    }
}

/// Reads units of a graph as certificates.
pub struct Registry {
    roots: Vec<Root>,
    stats: Stats,
    library: Library,
    // Prefix sums make rule and node IDs disjoint across partitions.
    bases: Vec<(u64, u64)>,
    active: usize,
    reader: Reader,
}

/// One unit, rebuilt from the graph without replay.
pub struct Derivation {
    /// Namespace of the object and symbol IDs.
    pub partition: usize,
    pub certificate: Certificate,
    /// Global row ID for each row of the certificate.
    pub rules: Vec<u64>,
    /// Global node ID for each row of the certificate. Rows with the same ID
    /// have the same operands and the same derivation, in any unit.
    pub nodes: Vec<u64>,
    pub premises: Premises,
    pub objects: Objects,
}

/// The partition-local ID of each row of a certificate's stores, in the same order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Objects {
    pub expressions: Vec<u64>,
    pub levels: Vec<u64>,
    pub expression_arrays: Vec<u64>,
    pub level_arrays: Vec<u64>,
    pub axiom_sets: Vec<u64>,
    /// What rows and expressions refer to. Units agree on it even if they
    /// open different parts of the slot.
    pub symbols: Vec<u64>,
    /// The slot as this unit opens it.
    pub openings: Vec<u64>,
}

impl Registry {
    /// Check the version and checksum. The size limit applies to the directory,
    /// including the names of the roots.
    pub fn open(path: &Path, directory_limit: u64) -> Result<Self> {
        let library = Library::open(path, directory_limit)?;
        let mut roots = Vec::new();
        let mut stats = Stats::default();
        let mut bases = Vec::new();
        let mut remaining = directory_limit;
        for dag in library.partitions() {
            bases.push((stats.unique_rules, stats.unique_nodes));
            stats.add(Stats {
                units: dag.units(),
                occurrences: dag.table(Table::UnitNodes).count,
                unique_rules: dag.rows(),
                unique_nodes: dag.nodes(),
                premises: dag.table(Table::Premises).count,
            })?;
            // Zero-width fields can encode many roots in no table bytes.
            ensure!(
                stats.units <= directory_limit / size_of::<Root>() as u64,
                "root directory exceeds the byte limit"
            );
            let mut reader = dag.reader();
            reader.set_budget(remaining);
            for i in 0..dag.units() {
                let nodes = reader.unit(i)?.nodes;
                roots.push(Root {
                    names: reader.unit_names(i)?,
                    rows: nodes.end - nodes.start,
                });
            }
            remaining = reader.remaining_budget();
        }
        let reader = library.partitions()[0].reader();
        Ok(Self {
            roots,
            stats,
            library,
            bases,
            active: 0,
            reader,
        })
    }

    /// The graphs in export order. Raw IDs in each graph start at zero.
    pub fn partitions(&self) -> &[Dag] {
        self.library.partitions()
    }

    /// Number of units in a full partition. The last can be shorter.
    pub fn partition_size(&self) -> usize {
        self.partitions()[0].units() as usize
    }

    pub fn same_partition(&self, indices: &[usize]) -> bool {
        let size = self.partition_size();
        indices.iter().all(|i| i / size == indices[0] / size)
    }

    /// Verified file checksum, including partition order.
    pub fn checksum(&self) -> [u8; 32] {
        self.library.checksum()
    }

    /// The registry's claim about the original NDJSON bytes.
    pub fn input_sha256(&self) -> [u8; 32] {
        self.library.input_sha256()
    }
    pub fn roots(&self) -> &[Root] {
        &self.roots
    }
    pub fn stats(&self) -> &Stats {
        &self.stats
    }

    fn unit(&mut self, i: usize) -> Result<u64> {
        ensure!(i < self.roots.len(), "unit outside registry");
        let size = self.partition_size();
        let partition = i / size;
        if partition != self.active {
            self.reader = self.partitions()[partition].reader();
            self.active = partition;
        }
        Ok((i % size) as u64)
    }

    /// Global row IDs of a unit in recorded order, repetitions included.
    pub fn rule_ids(&mut self, i: usize, byte_limit: u64) -> Result<Vec<u64>> {
        let mut ids = Vec::new();
        self.visit_rule_ids(i, byte_limit, |id| ids.push(id))?;
        Ok(ids)
    }

    /// Stream the row IDs of a unit. Within a partition, equal rows share IDs whatever their
    /// premises, so only use them as hints about what units can share.
    pub fn visit_rule_ids(
        &mut self,
        i: usize,
        byte_limit: u64,
        mut visit: impl FnMut(u64),
    ) -> Result<()> {
        self.visit_nodes(i, byte_limit, |reader, node, (rows, _)| {
            visit(rows + reader.node(node)?.row);
            Ok(())
        })
    }

    /// Stream the node IDs of a unit in recorded order, repetitions included.
    /// This reads a contiguous part of the file.
    pub fn visit_node_ids(
        &mut self,
        i: usize,
        byte_limit: u64,
        mut visit: impl FnMut(u64),
    ) -> Result<()> {
        self.visit_nodes(i, byte_limit, |_, node, (_, nodes)| {
            visit(nodes + node);
            Ok(())
        })
    }

    fn visit_nodes(
        &mut self,
        i: usize,
        byte_limit: u64,
        mut visit: impl FnMut(&mut Reader, u64, (u64, u64)) -> Result<()>,
    ) -> Result<()> {
        const CHUNK: u64 = 1 << 12;
        let unit = self.unit(i)?;
        self.reader.set_budget(byte_limit);
        let nodes = self.reader.unit(unit)?.nodes;
        let mut at = nodes.start;
        while at < nodes.end {
            let end = nodes.end.min(at + CHUNK);
            for node in self.reader.values(Table::UnitNodes, at..end)? {
                ensure!(node < self.reader.dag().nodes(), "invalid unit node");
                visit(&mut self.reader, node, self.bases[self.active])?;
            }
            at = end;
        }
        Ok(())
    }

    /// Rebuild one untrusted certificate and its connections. The limit counts
    /// the records that this reads. Replay the certificate and check the
    /// statement before accepting any derivation.
    pub fn read(&mut self, i: usize, byte_limit: u64) -> Result<Derivation> {
        let unit = self.unit(i)?;
        self.reader.set_budget(byte_limit);
        let mut term = decode::decode(&mut self.reader, unit, self.active)?;
        let (rows, nodes) = self.bases[self.active];
        if self.active != 0 {
            term.rules.iter_mut().for_each(|id| *id += rows);
            term.nodes.iter_mut().for_each(|id| *id += nodes);
        }
        Ok(term)
    }
}

/// Sample normalized rule identities without retaining a registry. Each
/// reference is the fingerprint of its target. These approximate IDs are
/// diagnostics only and must never be used for reconstruction or replay.
pub fn sample_rules(unit: usize, cert: Certificate) -> Result<Vec<u64>> {
    let mut sink = intern::Fingerprints::default();
    let premises = cert
        .rules
        .iter()
        .map(|_| RowDependencies::default())
        .collect();
    let unit = encode::encode(unit, &cert, premises, &mut encode::Shapes::default())?;
    intern::resolve(&unit, &mut Default::default(), &mut sink)?;
    sink.rows.retain(|id| id & 4095 == 0);
    Ok(sink.rows)
}

#[cfg(test)]
mod tests;
