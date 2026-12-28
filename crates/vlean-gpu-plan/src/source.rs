//! The graphs that planning reads, from a finished registry or from one that is still recorded.
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use serde_json::json;
use std::{
    path::Path,
    sync::{atomic::AtomicBool, Mutex, OnceLock},
    time::{Duration, Instant},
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
    /// Whether a partition is verified, so that its accessors do not block.
    fn ready(&self, partition: usize) -> bool;
    /// Verify all partitions up to this one before they are needed. `stop` ends a wait for the
    /// recorder. After an error the accessors read the partition again.
    fn read_ahead(&self, partition: usize, stop: &AtomicBool) -> Result<()>;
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
    fn ready(&self, _: usize) -> bool {
        true
    }
    fn read_ahead(&self, _: usize, _: &AtomicBool) -> Result<()> {
        Ok(())
    }
    fn finish(&self) -> Result<[u8; 32]> {
        Ok(self.checksum())
    }
}

/// What [`Registry::open`] accumulates over all partitions.
#[derive(Clone)]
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
pub(crate) struct Following<'c> {
    /// Ends every wait of the accessors.
    cancel: &'c AtomicBool,
    library: FollowingLibrary,
    roots: Vec<OnceLock<Vec<Root>>>,
    totals: Mutex<Totals>,
}

impl<'c> Following<'c> {
    /// Wait at most `timeout` for the header, and later for each partition.
    pub fn open(
        path: &Path,
        directory_limit: u64,
        timeout: Duration,
        cancel: &'c AtomicBool,
    ) -> Result<Self> {
        let library = FollowingLibrary::open_interruptible(path, directory_limit, timeout, cancel)?;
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
            cancel,
            library,
            roots: (0..partitions).map(|_| OnceLock::new()).collect(),
            totals: Mutex::new(Totals {
                partitions: 0,
                remaining: directory_limit,
                counts: [0; 4],
            }),
        })
    }

    #[cfg(test)]
    pub fn counted(&self) -> (usize, u64, [u64; 4]) {
        let totals = self.totals.lock().unwrap();
        (totals.partitions, totals.remaining, totals.counts)
    }

    /// Check all partitions up to this one. `cancel` ends a wait for the recorder.
    fn admit(&self, partition: usize, cancel: &AtomicBool) -> Result<&[Root]> {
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
            let clock = Instant::now();
            // A partition that failed is not counted, because it can be read again.
            let mut counted = totals.clone();
            let roots = self
                .read(next, &mut counted, cancel)
                .wrap_err_with(|| format!("follow registry partition {next}"))?;
            ensure!(
                self.roots[next].set(roots).is_ok(),
                "partition {next} was read twice"
            );
            counted.partitions += 1;
            *totals = counted;
            // Includes the wait for the recorder.
            println!(
                "{}",
                json!({"event": "partition", "index": next,
                    "seconds": clock.elapsed().as_secs_f64()})
            );
        }
        Ok(slot.get().ok_or_eyre("partition was not read")?)
    }

    fn read(
        &self,
        partition: usize,
        totals: &mut Totals,
        cancel: &AtomicBool,
    ) -> Result<Vec<Root>> {
        let dag = self.library.partition_interruptible(partition, cancel)?;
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

impl Source for Following<'_> {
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
        self.admit(partition, self.cancel)?;
        self.library.partition_interruptible(partition, self.cancel)
    }
    fn roots(&self, partition: usize) -> Result<&[Root]> {
        self.admit(partition, self.cancel)
    }
    fn ready(&self, partition: usize) -> bool {
        self.roots
            .get(partition)
            .is_some_and(|roots| roots.get().is_some())
    }
    fn read_ahead(&self, partition: usize, stop: &AtomicBool) -> Result<()> {
        self.admit(partition, stop).map(|_| ())
    }
    fn finish(&self) -> Result<[u8; 32]> {
        self.admit(self.roots.len() - 1, self.cancel)?;
        self.library.finish_interruptible(self.cancel)
    }
}
