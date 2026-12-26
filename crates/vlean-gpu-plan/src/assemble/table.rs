//! Tables of a partition in memory, for reading many records in any order.
use eyre::{ensure, eyre, OptionExt, Result};
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use std::{
    ops::Range,
    sync::{Arc, Mutex, OnceLock, Weak},
};
use vlean_dag::{Dag, Data, ExpressionTag, Table, TableId};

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

    /// A record of a table with `N` fields.
    pub fn record<const N: usize>(&self, record: u64) -> Result<[u64; N]> {
        let mut out = [0; N];
        for (field, value) in out.iter_mut().enumerate() {
            *value = self.get(record, field)?;
        }
        Ok(out)
    }
}

#[cold]
fn outside(record: u64) -> eyre::Report {
    eyre!("ID {record} outside its table")
}

/// The large tables of a partition.
pub struct Tables {
    pub nodes: Records,
    pub premises: Records,
    pub groups: Records,
    pub expressions: Records,
    pub expression_arrays: Records,
    pub digests: Records,
    /// By shape.
    pub rows: Vec<Records>,
}

/// The tables of one partition, once a batch has read them.
type Shared = OnceLock<Tables>;

impl Tables {
    /// Batches of the same partition that are lowered at the same time share its tables.
    pub fn of(dag: &Dag) -> Result<Arc<Shared>> {
        type Key = (u64, [u8; 32]);
        static OPEN: Mutex<Vec<(Key, Weak<Shared>)>> = Mutex::new(Vec::new());
        let key = (dag.file_offset(), dag.checksum());
        let shared = {
            let mut open = OPEN
                .lock()
                .map_err(|_| eyre!("reading a partition panicked"))?;
            open.retain(|(_, tables)| tables.strong_count() != 0);
            let known = open.iter().find(|(other, _)| *other == key);
            known
                .and_then(|(_, tables)| tables.upgrade())
                .unwrap_or_else(|| {
                    let tables = Arc::default();
                    open.push((key, Arc::downgrade(&tables)));
                    tables
                })
        };
        // Two batches that start together can both read the tables. One copy is kept.
        if shared.get().is_none() {
            let _ = shared.set(Self::load(dag)?);
        }
        Ok(shared)
    }

    fn load(dag: &Dag) -> Result<Self> {
        let fixed = |table: Table| Records::load(dag, table.into());
        let rows = (0..dag.shapes().len())
            .into_par_iter()
            .map(|shape| Records::load(dag, TableId::Rows(shape)))
            .collect::<Result<_>>()?;
        Ok(Self {
            nodes: fixed(Table::Nodes)?,
            premises: fixed(Table::Premises)?,
            groups: fixed(Table::Groups)?,
            expressions: fixed(Table::Expressions)?,
            expression_arrays: fixed(Table::ExpressionArrays)?,
            digests: fixed(Table::Digests)?,
            rows,
        })
    }

    /// The shape of a node's row, and its record there.
    pub fn row_of(&self, dag: &Dag, node: u64) -> Result<(usize, u64)> {
        let row = self.nodes.get(node, 0)?;
        let shapes = dag.shapes();
        let shape = shapes.partition_point(|shape| shape.rows.end <= row);
        let first = shapes.get(shape).ok_or_eyre("node without a row")?;
        Ok((shape, row - first.rows.start))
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

    /// Whether two nodes depend on each other.
    pub fn same_group(&self, node: u64, other: u64) -> Result<bool> {
        let (mut low, mut high) = (0, self.groups.count);
        while low < high {
            let middle = low + (high - low) / 2;
            let [first, count] = self.groups.record(middle)?;
            let group = first..first.checked_add(count).ok_or_eyre("invalid group")?;
            if node < group.start {
                high = middle;
            } else if node >= group.end {
                low = middle + 1;
            } else {
                return Ok(group.contains(&other));
            }
        }
        Ok(false)
    }

    /// An expression, which only refers to earlier ones.
    pub fn expression(&self, id: u64) -> Result<[u64; 8]> {
        use ExpressionTag::*;
        let r: [u64; 8] = self.expressions.record(id)?;
        let children: &[u64] = match ExpressionTag::from_code(r[0])? {
            Bvar | Sort | Const | Nat | Str => &[],
            Fvar => &r[2..3],
            App | Lam | Pi => &r[1..3],
            Let => &r[1..4],
            Proj => &r[3..4],
        };
        ensure!(
            children.iter().all(|&child| child < id),
            "reference in expression {id} is not earlier"
        );
        Ok(r)
    }

    /// An expression array, whose prefix is earlier.
    pub fn expression_array(&self, id: u64) -> Result<[u64; 5]> {
        let r: [u64; 5] = self.expression_arrays.record(id)?;
        ensure!(
            r[0] <= id,
            "reference in expression array {id} is not earlier"
        );
        Ok(r)
    }
}
