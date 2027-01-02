//! Read completed partitions from the append-only output of write_library.
use super::{CHECKSUM, HEADER, PARTITIONED_MAGIC};
use crate::{Dag, Directory, MAGIC};
use eyre::{ensure, eyre, Result};
use sha2::{Digest, Sha256};
use std::{
    fs::File,
    os::unix::fs::FileExt,
    path::Path,
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex, OnceLock,
    },
    time::{Duration, Instant},
};

/// A checked prefix of a partitioned library still being written. The writer
/// must only append partitions and must leave finished partitions immutable.
/// A partition may be used for speculative work as soon as its checksum is
/// present. Call [Self::finish] before committing any library-wide result.
pub struct FollowingLibrary {
    file: Arc<File>,
    timeout: Duration,
    input: [u8; 32],
    units: usize,
    size: usize,
    partitions: Vec<OnceLock<Dag>>,
    cursor: Mutex<Cursor>,
}

struct Cursor {
    next: usize,
    at: u64,
    remaining: u64,
    digest: Sha256,
}

fn wait(
    file: &File,
    end: u64,
    start: Instant,
    timeout: Duration,
    cancel: &AtomicBool,
) -> Result<u64> {
    loop {
        ensure!(!cancel.load(Ordering::Relaxed), "library read cancelled");
        let len = file.metadata()?.len();
        if len >= end {
            return Ok(len);
        }
        let left = timeout.saturating_sub(start.elapsed());
        ensure!(
            !left.is_zero(),
            "timed out waiting for library byte {end} (length {len})"
        );
        std::thread::sleep(left.min(Duration::from_millis(100)));
    }
}

impl FollowingLibrary {
    /// Open an existing file. Timeout applies to the header, each partition,
    /// and the final seal separately. Zero requires the requested bytes now.
    pub fn open(path: &Path, limit: u64, timeout: Duration) -> Result<Self> {
        Self::open_interruptible(path, limit, timeout, &AtomicBool::new(false))
    }

    /// Like [Self::open], with cancellation while waiting for the header.
    pub fn open_interruptible(
        path: &Path,
        limit: u64,
        timeout: Duration,
        cancel: &AtomicBool,
    ) -> Result<Self> {
        let file = Arc::new(File::open(path)?);
        wait(&file, HEADER as u64, Instant::now(), timeout, cancel)?;
        let mut header = [0; HEADER];
        file.read_exact_at(&mut header, 0)?;
        ensure!(
            &header[..8] != super::STANDALONE,
            "cannot follow a recording with an embedded export. Record with --bare to follow live partitions"
        );
        ensure!(
            &header[..8] == PARTITIONED_MAGIC,
            "expected partitioned library"
        );
        let units = usize::try_from(u64::from_le_bytes(header[8..16].try_into()?))?;
        let size = usize::try_from(u64::from_le_bytes(header[16..24].try_into()?))?;
        ensure!(size > 0 && size < units, "invalid partition size");
        let count = units.div_ceil(size);
        // Even an empty graph needs its directory header. Reject impossible
        // counts before allocating from the untrusted library header.
        ensure!(
            count as u64 <= limit / crate::directory::HEADER as u64,
            "too many partitions"
        );
        Ok(Self {
            file,
            timeout,
            units,
            size,
            input: header[24..].try_into()?,
            partitions: (0..count).map(|_| OnceLock::new()).collect(),
            cursor: Mutex::new(Cursor {
                next: 0,
                at: HEADER as u64,
                remaining: limit,
                digest: Sha256::new_with_prefix(header),
            }),
        })
    }

    pub fn units(&self) -> usize {
        self.units
    }
    pub fn partition_size(&self) -> usize {
        self.size
    }
    pub fn input_sha256(&self) -> [u8; 32] {
        self.input
    }

    fn cursor(&self) -> Result<std::sync::MutexGuard<'_, Cursor>> {
        self.cursor
            .lock()
            .map_err(|_| eyre!("interrupted library reader"))
    }

    /// Wait for and verify all partitions through index. Earlier graphs remain
    /// available to other threads while the next checksum is outstanding.
    pub fn partition(&self, index: usize) -> Result<&Dag> {
        self.partition_interruptible(index, &AtomicBool::new(false))
    }

    /// Like [Self::partition], but stop waiting for file growth on cancellation.
    /// A checksum already in progress runs to completion.
    pub fn partition_interruptible(&self, index: usize, cancel: &AtomicBool) -> Result<&Dag> {
        let slot = self
            .partitions
            .get(index)
            .ok_or_else(|| eyre!("partition out of range"))?;
        if let Some(dag) = slot.get() {
            return Ok(dag);
        }
        let mut cursor = self.cursor()?;
        while cursor.next <= index {
            let at = cursor.at;
            let start = Instant::now();
            let available = |size| {
                let end = at
                    .checked_add(size)
                    .ok_or_else(|| eyre!("library too large"))?;
                Ok::<_, eyre::Report>(wait(&self.file, end, start, self.timeout, cancel)? - at)
            };
            // Writer::new extends the file to the end of the tables before
            // filling them. Only Writer::finish appends the checksum.
            available(16)?;
            let mut prefix = [0; 16];
            self.file.read_exact_at(&mut prefix, at)?;
            ensure!(&prefix[..8] == MAGIC, "unknown derivation graph format");
            let size = u64::from_le_bytes(prefix[8..].try_into()?);
            ensure!(
                size <= cursor.remaining,
                "graph directory exceeds the byte limit"
            );
            available(size)?;
            let mut bytes = vec![0; usize::try_from(size)?];
            self.file.read_exact_at(&mut bytes, at)?;
            let len = Directory::decode(&bytes)?.file_len();
            drop(bytes);
            let mut remaining = cursor.remaining;
            let dag = Dag::at(self.file.clone(), at, available(len)?, &mut remaining)?;
            let expected = self.size.min(self.units - cursor.next * self.size);
            ensure!(dag.units() == expected as u64, "incorrect partition length");
            ensure!(
                dag.directory().input_sha256 == self.input,
                "partition input mismatch"
            );
            ensure!(
                dag.directory().file_len() == len,
                "partition length changed"
            );
            cursor.digest.update(dag.checksum());
            self.partitions[cursor.next]
                .set(dag)
                .unwrap_or_else(|_| unreachable!());
            cursor.next += 1;
            cursor.at += len;
            cursor.remaining = remaining;
        }
        Ok(slot.get().unwrap())
    }

    /// Require exact framing and the digest of all ordered graph checksums.
    pub fn finish(&self) -> Result<[u8; 32]> {
        self.finish_interruptible(&AtomicBool::new(false))
    }

    /// Like [Self::finish], with cancellation while waiting for the final bytes.
    pub fn finish_interruptible(&self, cancel: &AtomicBool) -> Result<[u8; 32]> {
        self.partition_interruptible(self.partitions.len() - 1, cancel)?;
        let cursor = self.cursor()?;
        let end = cursor
            .at
            .checked_add(CHECKSUM)
            .ok_or_else(|| eyre!("library too large"))?;
        ensure!(
            wait(&self.file, end, Instant::now(), self.timeout, cancel)? == end,
            "incorrect library length"
        );
        let mut checksum = [0; 32];
        self.file.read_exact_at(&mut checksum, cursor.at)?;
        ensure!(
            <[u8; 32]>::from(cursor.digest.clone().finalize()) == checksum,
            "incorrect library checksum"
        );
        Ok(checksum)
    }
}
