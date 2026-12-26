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

/// Shape ranges partition the row IDs. Forecasting, checking and packing each
/// look up the shape of every visited node. Most rows belong to a few large
/// shapes, so first narrow the search to one bucket of consecutive row IDs.
pub(crate) struct ShapeIndex {
    shift: u32,
    /// First shape in each bucket, followed by a sentinel for the last search.
    first: Vec<usize>,
}

impl ShapeIndex {
    pub(crate) fn new(shapes: &[vlean_dag::Shape]) -> Self {
        let rows = shapes.last().map_or(0, |shape| shape.rows.end);
        // At most 2048 buckets regardless of the size of the partition.
        let bits = u64::BITS - rows.saturating_sub(1).leading_zeros();
        let shift = bits.saturating_sub(11);
        let buckets = rows.div_ceil(1 << shift);
        let mut first = Vec::with_capacity(buckets as usize + 1);
        let mut i = 0;
        for bucket in 0..buckets {
            while shapes[i].rows.end <= bucket << shift {
                i += 1;
            }
            first.push(i);
        }
        first.push(shapes.len());
        Self { shift, first }
    }

    #[inline]
    pub(crate) fn lookup(&self, shapes: &[vlean_dag::Shape], row: u64) -> usize {
        let bucket = row >> self.shift;
        if bucket >= (self.first.len() - 1) as u64 {
            return shapes.len();
        }
        let bucket = bucket as usize;
        let lo = self.first[bucket];
        let hi = self.first[bucket + 1];
        // If lo == hi the whole bucket is covered by one shape. Otherwise
        // hi is itself a possible answer, or the end sentinel for invalid IDs.
        lo + shapes[lo..hi].partition_point(|shape| shape.rows.end <= row)
    }
}

/// The large tables of a partition.
pub struct Tables {
    shapes: ShapeIndex,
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
            shapes: ShapeIndex::new(dag.shapes()),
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
        let shape = self.shapes.lookup(shapes, row);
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

#[test]
fn bucketed_shape_lookup_matches_the_full_search() {
    fn check(ends: &[u64]) {
        let mut start = 0;
        let shapes: Vec<_> = ends
            .iter()
            .map(|&end| {
                let rows = start..end;
                start = end;
                vlean_dag::Shape {
                    rule: String::new(),
                    fields: Vec::new(),
                    rows,
                }
            })
            .collect();
        let index = ShapeIndex::new(&shapes);
        assert!(index.first.len() <= 2049);
        let boundary = ends.iter().flat_map(|&end| [end.saturating_sub(1), end]);
        for row in (0..10000).chain(boundary).chain([u64::MAX]) {
            assert_eq!(
                index.lookup(&shapes, row),
                shapes.partition_point(|shape| shape.rows.end <= row),
                "row {row}"
            );
        }
    }
    check(&[]);
    check(&[0, 0]);
    check(&[1, 2, 2, 4]);
    // Several shapes share a bucket, others cover hundreds of buckets.
    check(&[0, 1, 2, 3, 8, 8, 9, 8000, 8003, 8192, 8201, 8201]);
    check(&[1, 1 << 60, u64::MAX]);
}
