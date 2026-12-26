//! Tables of a partition in memory, for reading many records in any order.
use eyre::{ensure, eyre, OptionExt, Result};
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use std::ops::Range;
use vlean_dag::{Dag, Data, Table, TableId};

/// Records that are read from the file at a time.
const PIECE: u64 = 1 << 18;

/// All records of one table. An ID outside it is an error.
pub struct Records {
    pieces: Vec<Data>,
    count: u64,
}

impl Records {
    fn load(dag: &Dag, id: TableId) -> Result<Self> {
        let count = dag.table(id).count;
        let pieces = (0..count.div_ceil(PIECE))
            .into_par_iter()
            .map(|i| dag.load(id, i * PIECE..count.min((i + 1) * PIECE)))
            .collect::<Result<_>>()?;
        Ok(Self { pieces, count })
    }

    /// The field must be one of the table.
    #[inline]
    pub fn get(&self, record: u64, field: usize) -> Result<u64> {
        if record >= self.count {
            return Err(outside(record));
        }
        let piece = &self.pieces[(record / PIECE) as usize];
        Ok(piece.get((record % PIECE) as usize, field))
    }
}

#[cold]
fn outside(record: u64) -> eyre::Report {
    eyre!("ID {record} outside its table")
}

/// The tables that the rules and their premises are read from.
pub struct Tables {
    pub nodes: Records,
    pub premises: Records,
    pub expressions: Records,
    pub digests: Records,
    /// By shape.
    rows: Vec<Option<Records>>,
}

impl Tables {
    /// `used` selects the shapes whose rows are read.
    pub fn load(dag: &Dag, used: impl Fn(usize) -> bool + Sync) -> Result<Self> {
        let fixed = |table: Table| Records::load(dag, table.into());
        let rows = (0..dag.shapes().len())
            .into_par_iter()
            .map(|shape| {
                used(shape)
                    .then(|| Records::load(dag, TableId::Rows(shape)))
                    .transpose()
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            nodes: fixed(Table::Nodes)?,
            premises: fixed(Table::Premises)?,
            expressions: fixed(Table::Expressions)?,
            digests: fixed(Table::Digests)?,
            rows,
        })
    }

    pub fn rows(&self, shape: usize) -> Result<&Records> {
        self.rows[shape].as_ref().ok_or_eyre("shape was not read")
    }

    /// The records of a node's premises.
    pub fn premises_of(&self, node: u64) -> Result<Range<u64>> {
        let start = self.nodes.get(node, 1)?;
        let end = self.nodes.get(node + 1, 1)?;
        ensure!(
            start <= end && end <= self.premises.count,
            "invalid premises of node {node}"
        );
        Ok(start..end)
    }
}
