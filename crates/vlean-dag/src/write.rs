//! Fill the tables of a file whose sizes are known in advance.
use crate::{
    directory::{width, Directory},
    Table, TableId, FIXED_TABLES,
};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{File, OpenOptions},
    ops::Range,
    os::unix::fs::FileExt,
    path::Path,
    sync::{mpsc::sync_channel, Mutex, MutexGuard},
};

/// Bytes of one table to collect before writing.
const BUFFER: usize = 1 << 16;
/// Memory for the buffers of one section, however many tables it has.
const HELD: usize = 1 << 23;
/// The checksum reads blocks of this size, from this many threads that are each
/// up to `AHEAD` blocks ahead.
const BLOCK: u64 = 1 << 22;
const READERS: u64 = 4;
const AHEAD: usize = 2;

/// The records of a table and the largest value of each of its fields.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TableSpec {
    pub count: u64,
    pub max: Vec<u64>,
}

/// The part of one table that a section fills.
#[derive(Default)]
struct Output {
    /// Records claimed.
    count: u64,
    left: u64,
    /// File offset of the buffer.
    at: u64,
    buffer: Vec<u8>,
}

/// The parts of a section by table, with a common limit for their buffers.
struct Outputs {
    tables: Vec<Output>,
    /// Capacity of all buffers.
    held: usize,
}

/// Which records of a table have an owner, and how many are in the file.
#[derive(Default)]
struct Claims {
    /// Start and end of maximal runs.
    runs: BTreeMap<u64, u64>,
    written: u64,
}

/// Fills tables from any number of threads. Threads write disjoint
/// [sections](Self::section), and the result does not depend on their order.
/// The checksum comes last, so an interrupted file is not readable.
pub struct Writer {
    file: File,
    base: u64,
    directory: Directory,
    claims: Mutex<Vec<Claims>>,
    /// Tables that are written with [`Self::push`].
    serial: Outputs,
}

/// Consecutive records of some tables, for one thread. Dropping it before
/// [`Self::finish`] leaves a gap, and then the writer cannot finish either.
pub struct Section<'a> {
    writer: &'a Writer,
    outputs: Outputs,
}

impl Writer {
    /// Fixed tables in order, then one table for each shape. Takes a file from
    /// [`Self::create`]. Each graph starts at the current end of the file.
    pub fn new(file: File, input_sha256: [u8; 32], tables: &[TableSpec]) -> Result<Self> {
        ensure!(tables.len() >= FIXED_TABLES, "missing table sizes");
        for (table, spec) in Table::ALL.iter().zip(tables) {
            ensure!(
                spec.max.len() == table.fields().len(),
                "wrong field count for {table:?}"
            );
        }
        ensure!(
            tables.iter().all(|t| (1..256).contains(&t.max.len())),
            "unsupported field count"
        );
        let specs = tables
            .iter()
            .map(|t| (t.count, t.max.iter().map(|&max| width(max)).collect()));
        let directory = Directory::new(input_sha256, specs)?;
        let base = file.metadata()?.len();
        base.checked_add(directory.file_len())
            .ok_or_eyre("library is too large")?;
        file.write_all_at(&directory.encode(), base)?;
        // The gaps between tables are zeros.
        file.set_len(base + directory.end)?;
        Ok(Self {
            file,
            base,
            directory,
            claims: Mutex::new(tables.iter().map(|_| Claims::default()).collect()),
            serial: Outputs::new(tables.len()),
        })
    }

    /// Claim a new path before the sizes are known.
    pub fn create(path: &Path) -> Result<File> {
        Ok(OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(path)?)
    }

    /// Take ownership of a range of records in each of the given tables. Every
    /// record has one owner. Setup visits all tables, and the buffers take a few
    /// megabytes, so a section should cover many records.
    pub fn section(
        &self,
        ranges: impl IntoIterator<Item = (TableId, Range<u64>)>,
    ) -> Result<Section<'_>> {
        let mut outputs = Outputs::new(self.directory.shapes() + FIXED_TABLES);
        for (id, range) in ranges {
            self.claim(&mut outputs, id, range)?;
        }
        Ok(Section {
            writer: self,
            outputs,
        })
    }

    fn claim(&self, outputs: &mut Outputs, id: TableId, range: Range<u64>) -> Result<()> {
        let output = outputs
            .tables
            .get_mut(id.index())
            .ok_or_eyre("unknown table")?;
        let info = self.directory.table(id);
        ensure!(
            range.start <= range.end && range.end <= info.count,
            "records {range:?} outside {id:?}"
        );
        if range.is_empty() {
            return Ok(());
        }
        ensure!(output.count == 0, "two ranges for {id:?} in a section");
        self.claims()?[id.index()]
            .add(&range)
            .wrap_err_with(|| format!("records {range:?} of {id:?}"))?;
        output.count = range.end - range.start;
        output.left = output.count;
        output.at = self.base + info.offset + range.start * info.stride() as u64;
        Ok(())
    }

    fn claims(&self) -> Result<MutexGuard<'_, Vec<Claims>>> {
        self.claims
            .lock()
            .map_err(|_| eyre!("another writer thread panicked"))
    }

    /// Append one record to a table that no section writes.
    pub fn push(&mut self, table: impl Into<TableId>, record: &[u64]) -> Result<()> {
        let id = table.into();
        self.start(id)?;
        self.serial.push(&self.file, &self.directory, id, record)
    }

    /// Append records of the byte table, if no section writes it.
    pub fn push_bytes(&mut self, bytes: &[u8]) -> Result<()> {
        self.start(Table::TextBytes.into())?;
        self.serial.push_bytes(&self.file, &self.directory, bytes)
    }

    /// Claim a whole table on first use.
    fn start(&mut self, id: TableId) -> Result<()> {
        if self
            .serial
            .tables
            .get(id.index())
            .is_some_and(|t| t.count > 0)
        {
            return Ok(());
        }
        let mut serial = std::mem::take(&mut self.serial);
        let claimed = serial
            .tables
            .get(id.index())
            .ok_or_eyre("unknown table")
            .map(|_| 0..self.directory.table(id).count)
            .and_then(|all| self.claim(&mut serial, id, all));
        self.serial = serial;
        claimed
    }

    /// Flush a complete set of outputs and count its records.
    fn complete(&self, outputs: &mut Outputs) -> Result<()> {
        for (i, table) in outputs.tables.iter().enumerate() {
            ensure!(
                table.left == 0,
                "missing {} records in table {i}",
                table.left
            );
        }
        outputs.flush(&self.file)?;
        let mut claims = self.claims()?;
        for (claims, table) in claims.iter_mut().zip(&outputs.tables) {
            claims.written += table.count;
        }
        Ok(())
    }

    /// Returns the checksum. Every announced record must have arrived.
    pub fn finish(mut self) -> Result<[u8; 32]> {
        let mut serial = std::mem::take(&mut self.serial);
        self.complete(&mut serial)?;
        // Claims are disjoint, so equal counts mean that there is no gap.
        for (i, claims) in self.claims()?.iter().enumerate() {
            let count = self.directory.tables()[i].count;
            ensure!(
                claims.written == count,
                "missing {} records in table {i}",
                count - claims.written
            );
        }
        // Tables grow side by side, so little of the file is final before this
        // point and the hash cannot run ahead.
        let checksum = checksum(&self.file, self.base, self.directory.end)?;
        self.file
            .write_all_at(&checksum, self.base + self.directory.end)?;
        Ok(checksum)
    }
}

impl Section<'_> {
    /// Append one record to the section's part of a table.
    pub fn push(&mut self, table: impl Into<TableId>, record: &[u64]) -> Result<()> {
        let Writer {
            file, directory, ..
        } = self.writer;
        self.outputs.push(file, directory, table.into(), record)
    }

    /// Append records of the byte table.
    pub fn push_bytes(&mut self, bytes: &[u8]) -> Result<()> {
        let Writer {
            file, directory, ..
        } = self.writer;
        self.outputs.push_bytes(file, directory, bytes)
    }

    /// Every claimed record must have arrived.
    pub fn finish(mut self) -> Result<()> {
        self.writer.complete(&mut self.outputs)
    }
}

impl Claims {
    fn add(&mut self, range: &Range<u64>) -> Result<()> {
        let mut run = range.clone();
        let before = self.runs.range(..range.end).next_back();
        if let Some((&start, &end)) = before {
            ensure!(end <= range.start, "already claimed");
            if end == range.start {
                run.start = start;
            }
        }
        if let Some(end) = self.runs.remove(&range.end) {
            run.end = end;
        }
        self.runs.insert(run.start, run.end);
        Ok(())
    }
}

impl Default for Outputs {
    fn default() -> Self {
        Self::new(0)
    }
}

impl Outputs {
    fn new(tables: usize) -> Self {
        Self {
            tables: (0..tables).map(|_| Output::default()).collect(),
            held: 0,
        }
    }

    fn push(
        &mut self,
        file: &File,
        directory: &Directory,
        id: TableId,
        record: &[u64],
    ) -> Result<()> {
        let table = self
            .tables
            .get_mut(id.index())
            .ok_or_eyre("unknown table")?;
        let widths = &directory.table(id).widths;
        ensure!(
            table.left > 0 && record.len() == widths.len(),
            "unexpected record for {id:?}"
        );
        for (&value, &w) in record.iter().zip(widths) {
            ensure!(width(value) <= w, "value {value} is too wide for {id:?}");
        }
        table.left -= 1;
        let capacity = table.buffer.capacity();
        for (&value, &w) in record.iter().zip(widths) {
            // Copies of a constant size are faster.
            let end = table.buffer.len() + usize::from(w);
            table.buffer.extend_from_slice(&value.to_le_bytes());
            table.buffer.truncate(end);
        }
        self.held += table.buffer.capacity() - capacity;
        self.spill(file, id)
    }

    fn push_bytes(&mut self, file: &File, directory: &Directory, bytes: &[u8]) -> Result<()> {
        let id = TableId::Fixed(Table::TextBytes);
        if directory.table(id).widths != [1] {
            // All bytes are zero, unless the announced maximum is wrong.
            return bytes
                .iter()
                .try_for_each(|&byte| self.push(file, directory, id, &[byte.into()]));
        }
        for bytes in bytes.chunks(BUFFER) {
            let table = &mut self.tables[id.index()];
            ensure!(
                table.left >= bytes.len() as u64,
                "unexpected record for {id:?}"
            );
            table.left -= bytes.len() as u64;
            let capacity = table.buffer.capacity();
            table.buffer.extend_from_slice(bytes);
            self.held += table.buffer.capacity() - capacity;
            self.spill(file, id)?;
        }
        Ok(())
    }

    /// Write one buffer if it is full, or all of them if they hold too much.
    fn spill(&mut self, file: &File, id: TableId) -> Result<()> {
        if self.held >= HELD {
            return self.flush(file);
        }
        let table = &mut self.tables[id.index()];
        if table.buffer.len() >= BUFFER {
            table.flush(file)?;
        }
        Ok(())
    }

    /// Write and free all buffers.
    fn flush(&mut self, file: &File) -> Result<()> {
        for table in &mut self.tables {
            table.flush(file)?;
            table.buffer = Vec::new();
        }
        self.held = 0;
        Ok(())
    }
}

impl Output {
    fn flush(&mut self, file: &File) -> Result<()> {
        file.write_all_at(&self.buffer, self.at)
            .wrap_err("cannot write the derivation graph")?;
        self.at += self.buffer.len() as u64;
        self.buffer.clear();
        Ok(())
    }
}

/// SHA-256 of `len` bytes starting at `base`. Some threads read ahead, so that the disk
/// and the hash work at the same time.
pub(crate) fn checksum(file: &File, base: u64, len: u64) -> Result<[u8; 32]> {
    let blocks = len.div_ceil(BLOCK);
    let readers = blocks.min(READERS);
    let read = |block: u64, buffer: &mut Vec<u8>| -> Result<()> {
        let at = block * BLOCK;
        buffer.resize((len - at).min(BLOCK) as usize, 0);
        Ok(file.read_exact_at(buffer, base + at)?)
    };
    let mut hash = Sha256::new();
    if readers < 2 {
        let mut buffer = Vec::new();
        for block in 0..blocks {
            read(block, &mut buffer)?;
            hash.update(&buffer);
        }
        return Ok(hash.finalize().into());
    }
    std::thread::scope(|scope| {
        let mut lanes = Vec::new();
        for reader in 0..readers {
            let (send, receive) = sync_channel::<Result<Vec<u8>>>(AHEAD);
            let (give, empty) = sync_channel(AHEAD);
            for _ in 0..AHEAD {
                give.send(Vec::new())?;
            }
            lanes.push((receive, give));
            std::thread::Builder::new().spawn_scoped(scope, move || {
                for block in (reader..blocks).step_by(READERS as usize) {
                    // Either end closes when the hash stops early.
                    let Ok(mut buffer) = empty.recv() else { return };
                    let outcome = read(block, &mut buffer).map(|()| buffer);
                    let failed = outcome.is_err();
                    if send.send(outcome).is_err() || failed {
                        return;
                    }
                }
            })?;
        }
        for block in 0..blocks {
            let (receive, give) = &lanes[(block % READERS) as usize];
            let buffer = receive.recv()??;
            hash.update(&buffer);
            // The reader may have finished.
            let _ = give.send(buffer);
        }
        Ok(hash.finalize().into())
    })
}

#[cfg(test)]
mod tests;
