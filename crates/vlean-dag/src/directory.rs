//! Where each table is and how its records are packed.
use crate::{schema::TableId, FIXED_TABLES, MAGIC};
use eyre::{ensure, OptionExt, Result};

/// Magic, directory length, input digest and table count.
pub(crate) const HEADER: usize = 8 + 8 + 32 + 8;
/// Every table starts at a multiple of this and has zeros up to the next one.
pub(crate) const ALIGN: u64 = 64;
pub(crate) const CHECKSUM: u64 = 32;

/// An array of `count` records. Field `j` is a little-endian integer of
/// `widths[j]` bytes, at the sum of the previous widths. Width zero means that
/// the field is zero throughout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableInfo {
    pub offset: u64,
    pub count: u64,
    pub widths: Vec<u8>,
}

impl TableInfo {
    pub fn stride(&self) -> usize {
        self.widths.iter().map(|&w| usize::from(w)).sum()
    }
    fn end(&self) -> Option<u64> {
        self.count
            .checked_mul(self.stride() as u64)?
            .checked_add(self.offset)
    }
}

/// The bytes needed for a value.
pub(crate) fn width(max: u64) -> u8 {
    (u64::BITS - max.leading_zeros()).div_ceil(8) as u8
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Directory {
    /// SHA-256 of the library export, as claimed by the producer.
    pub input_sha256: [u8; 32],
    tables: Vec<TableInfo>,
    /// Graph-relative offset of the checksum.
    pub(crate) end: u64,
}

impl Directory {
    /// Lay out tables given as a count and the largest value of each field.
    pub(crate) fn new(
        input_sha256: [u8; 32],
        tables: impl Iterator<Item = (u64, Vec<u8>)>,
    ) -> Result<Self> {
        let mut tables: Vec<_> = tables
            .map(|(count, widths)| TableInfo {
                offset: 0,
                count,
                widths,
            })
            .collect();
        let entries: usize = tables.iter().map(|t| 16 + 1 + t.widths.len()).sum();
        let mut end = (HEADER + entries) as u64;
        for table in &mut tables {
            table.offset = end
                .checked_next_multiple_of(ALIGN)
                .ok_or_eyre("the graph is too large")?;
            end = table.end().ok_or_eyre("the graph is too large")?;
        }
        Ok(Self {
            input_sha256,
            tables,
            end: end
                .checked_next_multiple_of(ALIGN)
                .ok_or_eyre("the graph is too large")?,
        })
    }

    pub fn shapes(&self) -> usize {
        self.tables.len() - FIXED_TABLES
    }

    pub fn table(&self, id: impl Into<TableId>) -> &TableInfo {
        &self.tables[id.into().index()]
    }

    pub(crate) fn tables(&self) -> &[TableInfo] {
        &self.tables
    }

    /// Bytes of the graph, including the checksum.
    pub fn file_len(&self) -> u64 {
        self.end + CHECKSUM
    }

    pub(crate) fn encode(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.extend([0; 8]);
        out.extend(self.input_sha256);
        out.extend((self.tables.len() as u64).to_le_bytes());
        for table in &self.tables {
            out.extend(table.offset.to_le_bytes());
            out.extend(table.count.to_le_bytes());
            out.push(table.widths.len() as u8);
            out.extend(&table.widths);
        }
        let len = out.len() as u64;
        out[8..16].copy_from_slice(&len.to_le_bytes());
        out
    }

    /// Accepts exactly the layout that `new` gives for the counts and widths.
    pub(crate) fn decode(bytes: &[u8]) -> Result<Self> {
        ensure!(
            bytes.len() >= HEADER && &bytes[..8] == MAGIC,
            "unknown derivation graph format"
        );
        let mut rest = &bytes[HEADER..];
        let mut take = |n: usize| -> Result<&[u8]> {
            let (head, tail) = rest
                .split_at_checked(n)
                .ok_or_eyre("truncated table directory")?;
            rest = tail;
            Ok(head)
        };
        let count = u64::from_le_bytes(bytes[48..56].try_into()?);
        let mut tables = Vec::new();
        for i in 0..count {
            let _offset = take(8)?;
            let records = u64::from_le_bytes(take(8)?.try_into()?);
            let fields = usize::from(take(1)?[0]);
            let widths = take(fields)?.to_vec();
            ensure!(
                widths.iter().all(|&w| w <= 8),
                "invalid field width in table {i}"
            );
            if let Some(table) = crate::Table::ALL.get(i as usize) {
                ensure!(
                    fields == table.fields().len(),
                    "wrong field count for {table:?}"
                );
            } else {
                ensure!(fields > 0, "row table {i} has no rank");
            }
            tables.push((records, widths));
        }
        ensure!(tables.len() >= FIXED_TABLES, "missing tables");
        let directory = Self::new(bytes[16..48].try_into()?, tables.into_iter())?;
        ensure!(directory.encode() == bytes, "invalid table directory");
        Ok(directory)
    }
}
