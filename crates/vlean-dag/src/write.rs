//! Fill the tables of a file whose sizes are known in advance.
use crate::{
    directory::{width, Directory},
    TableId, FIXED_TABLES,
};
use eyre::{ensure, Result, WrapErr};
use sha2::{Digest, Sha256};
use std::{
    fs::{File, OpenOptions},
    os::unix::fs::FileExt,
    path::Path,
};

const BUFFER: usize = 1 << 16;

/// The records of a table and the largest value of each of its fields.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TableSpec {
    pub count: u64,
    pub max: Vec<u64>,
}

struct Output {
    /// File offset of the buffer.
    at: u64,
    left: u64,
    widths: Vec<u8>,
    buffer: Vec<u8>,
}

/// Appends records to any table in any interleaving. The checksum comes last,
/// so an interrupted file is not readable.
pub struct Writer {
    file: File,
    directory: Directory,
    tables: Vec<Output>,
}

impl Writer {
    /// Fixed tables in order, then one table for each shape. Takes a file from
    /// [`Self::create`].
    pub fn new(file: File, input_sha256: [u8; 32], tables: &[TableSpec]) -> Result<Self> {
        ensure!(tables.len() >= FIXED_TABLES, "missing table sizes");
        for (table, spec) in crate::Table::ALL.iter().zip(tables) {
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
        file.write_all_at(&directory.encode(), 0)?;
        // The gaps between tables are zeros.
        file.set_len(directory.end)?;
        let tables = (0..tables.len())
            .map(|i| {
                let info = directory.table(match i.checked_sub(FIXED_TABLES) {
                    Some(shape) => TableId::Rows(shape),
                    None => crate::Table::ALL[i].into(),
                });
                Output {
                    at: info.offset,
                    left: info.count,
                    widths: info.widths.clone(),
                    buffer: Vec::new(),
                }
            })
            .collect();
        Ok(Self {
            file,
            directory,
            tables,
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

    /// Append one record.
    pub fn push(&mut self, table: impl Into<TableId>, record: &[u64]) -> Result<()> {
        let id = table.into();
        let table = &mut self.tables[id.index()];
        ensure!(
            table.left > 0 && record.len() == table.widths.len(),
            "unexpected record for {id:?}"
        );
        table.left -= 1;
        for (&value, &w) in record.iter().zip(&table.widths) {
            ensure!(width(value) <= w, "value {value} is too wide for {id:?}");
            table
                .buffer
                .extend_from_slice(&value.to_le_bytes()[..usize::from(w)]);
        }
        if table.buffer.len() >= BUFFER {
            table.flush(&self.file)?;
        }
        Ok(())
    }

    /// Append records of the byte table.
    pub fn push_bytes(&mut self, bytes: &[u8]) -> Result<()> {
        for &byte in bytes {
            self.push(crate::Table::TextBytes, &[byte.into()])?;
        }
        Ok(())
    }

    /// Returns the checksum. Every announced record must have arrived.
    pub fn finish(mut self) -> Result<[u8; 32]> {
        for (i, table) in self.tables.iter_mut().enumerate() {
            ensure!(
                table.left == 0,
                "missing {} records in table {i}",
                table.left
            );
            table.flush(&self.file)?;
        }
        let checksum = checksum(&self.file, self.directory.end)?;
        self.file.write_all_at(&checksum, self.directory.end)?;
        Ok(checksum)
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

/// SHA-256 of the first `len` bytes.
pub(crate) fn checksum(file: &File, len: u64) -> Result<[u8; 32]> {
    let mut hash = Sha256::new();
    let mut buffer = vec![0; 1 << 20];
    let mut at = 0;
    while at < len {
        let n = (len - at).min(buffer.len() as u64) as usize;
        file.read_exact_at(&mut buffer[..n], at)?;
        hash.update(&buffer[..n]);
        at += n as u64;
    }
    Ok(hash.finalize().into())
}
