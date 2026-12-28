//! A library is either one graph or a sequence of independent graphs.
//! Only the directories need to stay resident while switching partitions.
mod follow;
pub use follow::FollowingLibrary;

use crate::{directory::CHECKSUM, Dag, MAGIC};
use eyre::{ensure, Result};
use sha2::{Digest, Sha256};
use std::{fs::File, ops::Range, os::unix::fs::FileExt, path::Path, sync::Arc};

/// Magic for a library containing more than one graph.
pub const PARTITIONED_MAGIC: &[u8; 8] = b"VLEANPT1";
const HEADER: usize = 8 + 8 + 8 + 32;

/// Append one graph per consecutive range of admission units to an empty file.
/// The callback must complete a [`crate::Writer`] on the supplied file. The
/// outer digest binds the header and the ordered, independently checked graphs.
pub fn write_library(
    file: File,
    input: [u8; 32],
    units: usize,
    size: usize,
    mut append: impl FnMut(File, Range<usize>) -> Result<()>,
) -> Result<()> {
    ensure!(units > 0 && size > 0, "empty library or partition");
    ensure!(
        file.metadata()?.len() == 0,
        "expected an empty library file"
    );
    if units <= size {
        return append(file, 0..units);
    }
    let mut header = [0; HEADER];
    header[..8].copy_from_slice(PARTITIONED_MAGIC);
    header[8..16].copy_from_slice(&(units as u64).to_le_bytes());
    header[16..24].copy_from_slice(&(size as u64).to_le_bytes());
    header[24..].copy_from_slice(&input);
    file.write_all_at(&header, 0)?;
    let mut hash = Sha256::new_with_prefix(header);
    let mut at = HEADER as u64;
    for start in (0..units).step_by(size) {
        append(
            file.try_clone()?,
            start..units.min(start.saturating_add(size)),
        )?;
        let end = file.metadata()?.len();
        ensure!(end > at + CHECKSUM, "missing partition");
        let mut digest = [0; 32];
        file.read_exact_at(&mut digest, end - CHECKSUM)?;
        hash.update(digest);
        at = end;
    }
    file.write_all_at(&hash.finalize(), at)?;
    Ok(())
}

/// One or more graphs in export order. All graph IDs are partition-local.
pub struct Library {
    partitions: Vec<Dag>,
    checksum: [u8; 32],
}

impl Library {
    /// Verify the framing and all graph checksums. The directory budget is
    /// shared by all partitions, as is the open file descriptor.
    pub fn open(path: &Path, mut limit: u64) -> Result<Self> {
        let file = Arc::new(File::open(path)?);
        let len = file.metadata()?.len();
        let mut header = [0; HEADER];
        file.read_exact_at(&mut header, 0)?;
        if &header[..8] == MAGIC {
            let dag = Dag::at(file, 0, len, &mut limit)?;
            ensure!(dag.directory().file_len() == len, "incorrect graph length");
            ensure!(dag.units() > 0, "empty library");
            return Ok(Self {
                checksum: dag.checksum(),
                partitions: vec![dag],
            });
        }
        ensure!(&header[..8] == PARTITIONED_MAGIC, "unknown library format");
        let mut left = u64::from_le_bytes(header[8..16].try_into()?);
        let size = u64::from_le_bytes(header[16..24].try_into()?);
        ensure!(0 < size && size < left, "invalid partition size");
        let mut hash = Sha256::new_with_prefix(header);
        let mut at = HEADER as u64;
        let end = len - CHECKSUM;
        let mut partitions = Vec::new();
        while left > 0 {
            ensure!(at < end, "missing partition");
            let dag = Dag::at(file.clone(), at, end - at, &mut limit)?;
            ensure!(dag.units() == left.min(size), "incorrect partition length");
            ensure!(
                dag.directory().input_sha256 == header[24..],
                "partition input mismatch"
            );
            left -= dag.units();
            at += dag.directory().file_len();
            hash.update(dag.checksum());
            partitions.push(dag);
        }
        ensure!(at == end, "incorrect library length");
        let mut checksum = [0; 32];
        file.read_exact_at(&mut checksum, at)?;
        ensure!(
            <[u8; 32]>::from(hash.finalize()) == checksum,
            "incorrect library checksum"
        );
        Ok(Self {
            partitions,
            checksum,
        })
    }

    /// All but the last partition have as many units as the first.
    pub fn partitions(&self) -> &[Dag] {
        &self.partitions
    }

    pub fn checksum(&self) -> [u8; 32] {
        self.checksum
    }

    pub fn input_sha256(&self) -> [u8; 32] {
        self.partitions[0].directory().input_sha256
    }
}
