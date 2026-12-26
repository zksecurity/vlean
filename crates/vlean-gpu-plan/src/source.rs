//! The graphs that planning reads, from a finished registry or from one that is still recorded.
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use std::{
    path::Path,
    sync::{Mutex, OnceLock},
    time::Duration,
};
use vlean_dag::{Dag, FollowingLibrary, Table};
use vlean_record::{registry::Root, Registry};

/// Consecutive units in partitions of the same size, except for the last one. The accessors of a
/// partition can block until it is recorded.
pub(crate) trait Source: Sync {
    fn units(&self) -> usize;
    fn partition_size(&self) -> usize;
    fn input_sha256(&self) -> [u8; 32];
    /// A verified partition.
    fn dag(&self, partition: usize) -> Result<&Dag>;
    /// The units of a partition.
    fn roots(&self, partition: usize) -> Result<&[Root]>;
    /// Whether every partition can be read without waiting for the recorder.
    fn complete(&self) -> bool;
    /// The checksum of the whole registry. A plan must not be sealed before this succeeds.
    fn finish(&self) -> Result<[u8; 32]>;

    fn partitions(&self) -> usize {
        self.units().div_ceil(self.partition_size())
    }

    /// Declarations in the partitions before the one that starts at unit `start`.
    fn published_before(&self, start: usize) -> Result<usize> {
        ensure!(
            start.is_multiple_of(self.partition_size()),
            "unit {start} does not start a partition"
        );
        (0..start / self.partition_size())
            .map(|partition| {
                let roots = self.roots(partition)?;
                Ok(roots.iter().map(|root| root.names.len()).sum::<usize>())
            })
            .sum()
    }
}

impl Source for Registry {
    fn units(&self) -> usize {
        self.roots().len()
    }
    fn partition_size(&self) -> usize {
        self.partition_size()
    }
    fn input_sha256(&self) -> [u8; 32] {
        self.input_sha256()
    }
    fn dag(&self, partition: usize) -> Result<&Dag> {
        self.partitions()
            .get(partition)
            .ok_or_eyre("partition outside registry")
    }
    fn roots(&self, partition: usize) -> Result<&[Root]> {
        self.roots()
            .chunks(self.partition_size())
            .nth(partition)
            .ok_or_eyre("partition outside registry")
    }
    fn complete(&self) -> bool {
        true
    }
    fn finish(&self) -> Result<[u8; 32]> {
        Ok(self.checksum())
    }
}

/// What [`Registry::open`] accumulates over all partitions.
struct Totals {
    /// Partitions counted so far.
    partitions: usize,
    /// Bytes left for the roots.
    remaining: u64,
    /// Occurrences, rules, nodes and premises.
    counts: [u64; 4],
}

/// A registry that is still recorded. Each partition passes the checks of [`Registry::open`] before
/// it is used, in order and with the same limits. Only the checksum over all partitions is left for
/// [`Source::finish`].
pub(crate) struct Following {
    library: FollowingLibrary,
    roots: Vec<OnceLock<Vec<Root>>>,
    totals: Mutex<Totals>,
}

impl Following {
    /// Wait at most `timeout` for the header, and later for each partition.
    pub fn open(path: &Path, directory_limit: u64, timeout: Duration) -> Result<Self> {
        let library = FollowingLibrary::open(path, directory_limit, timeout)?;
        ensure!(
            library.units() > 0 && library.partition_size() > 0,
            "empty library or partition"
        );
        ensure!(
            library.units() as u64 <= directory_limit / size_of::<Root>() as u64,
            "root directory exceeds the byte limit"
        );
        let partitions = library.units().div_ceil(library.partition_size());
        Ok(Self {
            library,
            roots: (0..partitions).map(|_| OnceLock::new()).collect(),
            totals: Mutex::new(Totals {
                partitions: 0,
                remaining: directory_limit,
                counts: [0; 4],
            }),
        })
    }

    /// Check all partitions up to this one.
    fn admit(&self, partition: usize) -> Result<&[Root]> {
        let slot = self
            .roots
            .get(partition)
            .ok_or_eyre("partition outside registry")?;
        if let Some(roots) = slot.get() {
            return Ok(roots);
        }
        let mut totals = self
            .totals
            .lock()
            .map_err(|_| eyre!("reading an earlier partition panicked"))?;
        while totals.partitions <= partition {
            let next = totals.partitions;
            let roots = self
                .read(next, &mut totals)
                .wrap_err_with(|| format!("follow registry partition {next}"))?;
            ensure!(
                self.roots[next].set(roots).is_ok(),
                "partition {next} was read twice"
            );
            totals.partitions += 1;
        }
        Ok(slot.get().ok_or_eyre("partition was not read")?)
    }

    fn read(&self, partition: usize, totals: &mut Totals) -> Result<Vec<Root>> {
        let dag = self.library.partition(partition)?;
        let size = self.library.partition_size();
        let units = size.min(self.library.units() - partition * size) as u64;
        ensure!(dag.units() == units, "incorrect partition length");
        ensure!(
            dag.directory().input_sha256 == self.library.input_sha256(),
            "partition input mismatch"
        );
        let counts = [
            dag.table(Table::UnitNodes).count,
            dag.rows(),
            dag.nodes(),
            dag.table(Table::Premises).count,
        ];
        for (total, count) in totals.counts.iter_mut().zip(counts) {
            *total = total
                .checked_add(count)
                .ok_or_eyre("registry count overflow")?;
        }
        let mut reader = dag.reader();
        reader.set_budget(totals.remaining);
        let roots = (0..units)
            .map(|i| {
                let nodes = reader.unit(i)?.nodes;
                Ok(Root {
                    names: reader.unit_names(i)?,
                    rows: nodes.end - nodes.start,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        totals.remaining = reader.remaining_budget();
        Ok(roots)
    }
}

impl Source for Following {
    fn units(&self) -> usize {
        self.library.units()
    }
    fn partition_size(&self) -> usize {
        self.library.partition_size()
    }
    fn input_sha256(&self) -> [u8; 32] {
        self.library.input_sha256()
    }
    fn dag(&self, partition: usize) -> Result<&Dag> {
        self.admit(partition)?;
        self.library.partition(partition)
    }
    fn roots(&self, partition: usize) -> Result<&[Root]> {
        self.admit(partition)
    }
    fn complete(&self) -> bool {
        false
    }
    fn finish(&self) -> Result<[u8; 32]> {
        self.admit(self.roots.len() - 1)?;
        self.library.finish()
    }
}
