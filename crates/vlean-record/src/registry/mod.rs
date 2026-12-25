//! The recorder's side of the derivation graph: write one graph for a whole
//! import, and rebuild the certificate of a unit from it. The file itself is
//! described in `vlean_dag`, which consumers can use without this crate.
mod decode;
mod encode;
mod index;
mod intern;
mod order;
mod schedule;
mod scratch;

use super::{members, Recorder};
use eyre::{ensure, Result, WrapErr};
use std::{path::Path, time::Instant};
use vlean_cert::{Certificate, Id};
pub use vlean_dag::Slot;
use vlean_dag::{Dag, Reader, Table, Writer};
use vlean_refcheck::dependencies::RowDependencies;

/// One root per admission unit, including all members of an inductive block.
#[derive(Debug)]
pub struct Root {
    pub names: Vec<String>,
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

/// Where a premise of a row comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provider {
    /// The index of a row in the same certificate.
    Row(usize),
    /// A rank-zero fact about a declaration from another unit.
    Import {
        /// The slot in the certificate.
        slot: Id,
        /// Its global symbol.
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

impl Recorder {
    /// Record every addressable unit. Each worker interns its own units.
    /// Final IDs follow export order regardless of which worker finished first.
    pub fn export(&self, path: &Path, workers: usize) -> Result<Stats> {
        let count = self.declarations().len();
        ensure!(
            count > 0 && workers > 0,
            "expected declarations and a positive worker count"
        );
        let workers = workers.min(count);
        let file = Writer::create(path)?;
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        // Size the resident index for 40% of available memory. Use one fifth
        // for active certificates at an estimated 2 KiB per live row. This is
        // backpressure between admissions, never a limit on an individual term.
        let bytes = crate::memory_headroom_mib()
            .unwrap_or(1024)
            .saturating_mul(1 << 20);
        let interner = intern::Interner::new(dir, bytes / 5 * 2)?;
        let verbose = std::env::var_os("VLEAN_RECORD_PROGRESS").is_some();
        let queue = schedule::Schedule::new(count, workers, (bytes / 5 / 2048) as usize, verbose);
        let run = |worker| -> Result<()> {
            let mut recorder = self.worker();
            let mut writer = interner.worker();
            let mut shapes = encode::Shapes::default();
            while let Some(job) = queue.take(worker) {
                let i = job.unit;
                let names: Vec<_> = members(&self.declarations()[i])
                    .into_iter()
                    .map(|c| self.name(c))
                    .collect();
                let mut record = || -> Result<_> {
                    let start = Instant::now();
                    let cert = recorder
                        .try_plan(&[i], None, Some(job.live))
                        .map_err(|f| f.error)?;
                    let emitted = Instant::now();
                    let premises = vlean_refcheck::dependencies::observe_piece(&cert)?;
                    let replayed = Instant::now();
                    let unit = encode::encode(i, &cert, premises, &mut shapes)?;
                    drop(cert);
                    let encoded = Instant::now();
                    writer.unit(i, &names, &unit)?;
                    let rows = unit.row_shapes.len();
                    drop(unit);
                    Ok((
                        rows,
                        [
                            emitted - start,
                            replayed - emitted,
                            encoded - replayed,
                            encoded.elapsed(),
                        ],
                    ))
                };
                let (rows, times) =
                    record().wrap_err_with(|| format!("recording unit {i} ({})", names[0]))?;
                job.complete(rows, times);
            }
            writer.finish()
        };
        std::thread::scope(|scope| -> Result<()> {
            let mut handles = Vec::new();
            for worker in 0..workers {
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(128 << 20)
                        .spawn_scoped(scope, move || run(worker))?,
                );
            }
            for handle in handles {
                handle
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e))?;
            }
            Ok(())
        })?;
        interner.finish(file, self.input_sha256, workers)
    }
}

/// Reads units of a graph as certificates.
pub struct Registry {
    roots: Vec<Root>,
    stats: Stats,
    reader: Reader,
}

/// One unit, rebuilt from the graph without replay.
pub struct Derivation {
    pub certificate: Certificate,
    /// Global row ID for each row of the certificate.
    pub rules: Vec<u64>,
    /// Global node ID for each row of the certificate. Rows with the same ID
    /// have the same operands and the same derivation, in any unit.
    pub nodes: Vec<u64>,
    pub premises: Premises,
    pub objects: Objects,
}

/// The global ID of each row of a certificate's stores, in the same order.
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
        let dag = Dag::open(path, directory_limit)?;
        let mut reader = dag.reader();
        reader.set_budget(directory_limit);
        ensure!(dag.units() > 0, "invalid root directory");
        let mut roots = Vec::new();
        for i in 0..dag.units() {
            let nodes = reader.unit(i)?.nodes;
            roots.push(Root {
                names: reader.unit_names(i)?,
                rows: nodes.end - nodes.start,
            });
        }
        let stats = Stats {
            units: dag.units(),
            occurrences: dag.table(Table::UnitNodes).count,
            unique_rules: dag.rows(),
            unique_nodes: dag.nodes(),
            premises: dag.table(Table::Premises).count,
        };
        Ok(Self {
            roots,
            stats,
            reader,
        })
    }

    /// The graph behind this registry.
    pub fn dag(&self) -> &Dag {
        self.reader.dag()
    }

    /// The verified checksum of everything before the checksum itself.
    pub fn checksum(&self) -> [u8; 32] {
        self.dag().checksum()
    }

    /// The registry's claim about the original NDJSON bytes.
    pub fn input_sha256(&self) -> [u8; 32] {
        self.dag().directory().input_sha256
    }
    pub fn roots(&self) -> &[Root] {
        &self.roots
    }
    pub fn stats(&self) -> &Stats {
        &self.stats
    }

    fn unit(&self, i: usize) -> Result<u64> {
        ensure!(i < self.roots.len(), "unit outside registry");
        Ok(i as u64)
    }

    /// Global row IDs of a unit in recorded order, repetitions included.
    pub fn rule_ids(&mut self, i: usize, byte_limit: u64) -> Result<Vec<u64>> {
        let mut ids = Vec::new();
        self.visit_rule_ids(i, byte_limit, |id| ids.push(id))?;
        Ok(ids)
    }

    /// Stream the row IDs of a unit. Equal rows have equal IDs whatever their
    /// premises, so only use them as hints about what units can share.
    pub fn visit_rule_ids(
        &mut self,
        i: usize,
        byte_limit: u64,
        mut visit: impl FnMut(u64),
    ) -> Result<()> {
        self.visit_nodes(i, byte_limit, |reader, node| {
            visit(reader.node(node)?.row);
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
        self.visit_nodes(i, byte_limit, |_, node| {
            visit(node);
            Ok(())
        })
    }

    fn visit_nodes(
        &mut self,
        i: usize,
        byte_limit: u64,
        mut visit: impl FnMut(&mut Reader, u64) -> Result<()>,
    ) -> Result<()> {
        const CHUNK: u64 = 1 << 12;
        let unit = self.unit(i)?;
        self.reader.set_budget(byte_limit);
        let nodes = self.reader.unit(unit)?.nodes;
        let mut at = nodes.start;
        while at < nodes.end {
            let end = nodes.end.min(at + CHUNK);
            for node in self.reader.values(Table::UnitNodes, at..end)? {
                visit(&mut self.reader, node)?;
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
        decode::decode(&mut self.reader, unit)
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
