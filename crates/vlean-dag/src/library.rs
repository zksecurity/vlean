//! A library is either one graph or a sequence of independent graphs.
//! Only the directories need to stay resident while switching partitions.
mod follow;
pub use follow::FollowingLibrary;

use crate::{directory::CHECKSUM, Dag, MAGIC};
use eyre::{ensure, Result};
use sha2::{Digest, Sha256};
use std::{
    fs::File,
    io::{self, Read, Seek, SeekFrom, Write},
    ops::Range,
    os::unix::fs::FileExt,
    path::Path,
    sync::Arc,
};

/// Magic for a library containing more than one graph.
pub const PARTITIONED_MAGIC: &[u8; 8] = b"VLEANPT1";
const HEADER: usize = 8 + 8 + 8 + 32;

/// A standalone recording prefixes an ordinary library with its original export.
/// The library already commits to those exact bytes through `input_sha256`.
const STANDALONE: &[u8; 8] = b"VLEANEX1";
const PREFIX: u64 = 16;

/// Stage the export once, including for non-seekable input. Import from the
/// returned reader, then pass its inner file to [`write_library`].
pub fn begin_standalone(mut file: File, mut export: impl Read) -> Result<io::Take<File>> {
    ensure!(file.metadata()?.len() == 0, "expected an empty recording");
    file.rewind()?;
    file.write_all(STANDALONE)?;
    file.write_all(&[0; 8])?;
    let size = io::copy(&mut export, &mut file)?;
    file.write_all_at(&size.to_le_bytes(), 8)?;
    file.seek(SeekFrom::Start(PREFIX))?;
    Ok(file.take(size))
}

/// Write the export and the unchanged single or partitioned graph to a new file.
pub fn write_standalone(path: &Path, export: &[u8], mut graph: File) -> Result<()> {
    graph.rewind()?;
    let file = crate::Writer::create(path)?;
    let result = (|| {
        let mut output = begin_standalone(file, export)?.into_inner();
        output.seek(SeekFrom::End(0))?;
        io::copy(&mut graph, &mut output)?;
        Ok(())
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(path);
    }
    result
}

fn magic(file: &File) -> Result<[u8; 8]> {
    let metadata = file.metadata()?;
    ensure!(metadata.is_file(), "expected a regular file");
    let mut magic = [0; 8];
    if metadata.len() >= 8 {
        file.read_exact_at(&mut magic, 0)?;
    }
    Ok(magic)
}

/// Read a plain export or just the export inside a standalone recording.
/// The flag indicates that the caller should also open the graph.
pub fn export_reader(mut file: File) -> Result<(io::Take<File>, bool)> {
    match &magic(&file)? {
        STANDALONE => Ok((embedded_export(file)?, true)),
        MAGIC | PARTITIONED_MAGIC => eyre::bail!(
            "this graph needs its original export. Supply it separately or use the default vlean-record format"
        ),
        _ => {
            file.rewind()?;
            Ok((file.take(u64::MAX), false))
        }
    }
}

fn embedded_export(mut file: File) -> Result<io::Take<File>> {
    let len = file.metadata()?.len();
    let mut size = [0; 8];
    file.read_exact_at(&mut size, 8)?;
    let size = u64::from_le_bytes(size);
    ensure!(
        size.checked_add(PREFIX + HEADER as u64)
            .is_some_and(|end| end <= len),
        "truncated standalone recording"
    );
    file.seek(SeekFrom::Start(PREFIX))?;
    Ok(file.take(size))
}

/// Append one graph per consecutive range of admission units to an empty file
/// or the export prefix produced by [`begin_standalone`].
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
    let start = file.metadata()?.len();
    if start != 0 {
        let mut prefix = [0; PREFIX as usize];
        file.read_exact_at(&mut prefix, 0)?;
        ensure!(
            &prefix[..8] == STANDALONE
                && u64::from_le_bytes(prefix[8..].try_into()?) == start - PREFIX,
            "expected an empty library file or an export prefix"
        );
    }
    if units <= size {
        return append(file, 0..units);
    }
    let mut header = [0; HEADER];
    header[..8].copy_from_slice(PARTITIONED_MAGIC);
    header[8..16].copy_from_slice(&(units as u64).to_le_bytes());
    header[16..24].copy_from_slice(&(size as u64).to_le_bytes());
    header[24..].copy_from_slice(&input);
    file.write_all_at(&header, start)?;
    let mut hash = Sha256::new_with_prefix(header);
    let mut at = start + HEADER as u64;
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
    pub fn open(path: &Path, limit: u64) -> Result<Self> {
        Self::from_file(File::open(path)?, limit)
    }

    /// Like [`Self::open`] for an already opened file.
    pub fn from_file(file: File, limit: u64) -> Result<Self> {
        if &magic(&file)? != STANDALONE {
            return Self::read(file, 0, limit);
        }
        let mut input = embedded_export(file)?;
        let size = input.limit();
        let mut digest = Sha256::new();
        ensure!(
            io::copy(&mut input, &mut digest)? == size,
            "truncated embedded export"
        );
        let library = Self::read(input.into_inner(), PREFIX + size, limit)?;
        ensure!(
            library.input_sha256() == <[u8; 32]>::from(digest.finalize()),
            "registry was recorded from another export"
        );
        Ok(library)
    }

    fn read(file: File, start: u64, mut limit: u64) -> Result<Self> {
        let file = Arc::new(file);
        let len = file.metadata()?.len();
        ensure!(start <= len, "truncated library");
        let mut header = [0; HEADER];
        file.read_exact_at(&mut header, start)?;
        if &header[..8] == MAGIC {
            let dag = Dag::at(file, start, len - start, &mut limit)?;
            ensure!(
                dag.directory().file_len() == len - start,
                "incorrect graph length"
            );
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
        let mut at = start + HEADER as u64;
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
