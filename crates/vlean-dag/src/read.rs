//! Checked access by ID, with positional reads only. Nothing is mapped and no
//! file offset is shared, so readers can be used on other threads and after a
//! fork. If the file changes underneath, IDs are still checked on every read.
use crate::{
    directory::{Directory, TableInfo, CHECKSUM, HEADER},
    schema::{ExpressionTag, Kind, LevelTag, Origin, Slot, StoreKind, Table, TableId},
    write::checksum,
    MAGIC,
};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use std::{fs::File, ops::Range, os::unix::fs::FileExt, path::Path, sync::Arc};

const PAGE: u64 = 1 << 12;
/// Pages held by one reader, 32 MiB in total.
const PAGES: u64 = 1 << 13;

/// What a value of a row means, without parsing its name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub kind: Kind,
    /// The premise whose rank this is, for `Kind::PremiseRank`. An edge at
    /// `Slot::Ranked` of the same index discharges it.
    pub premise: Option<u32>,
}

/// The rows of one rule with the same fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    pub rule: String,
    pub fields: Vec<Field>,
    /// Graph IDs of the rows. Row `rows.start + i` is record `i` of the
    /// table `TableId::Rows(shape)`.
    pub rows: Range<u64>,
}

/// An opened file with a verified checksum. Cloning is cheap.
#[derive(Clone)]
pub struct Dag(Arc<Inner>);

struct Inner {
    file: Arc<File>,
    base: u64,
    directory: Directory,
    checksum: [u8; 32],
    shapes: Vec<Shape>,
}

/// A derivation step. Its ID exceeds the IDs of its premises outside its group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub row: u64,
    /// Records of `Table::Premises`.
    pub premises: Range<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Premise {
    pub slot: Slot,
    pub source: Source,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Source {
    Node(u64),
    /// The interface of a declaration from another unit, by symbol. See
    /// [`Reader::symbol_unit`].
    Import(u64),
    /// Another node of the same group, whose ID can also be larger.
    Group(u64),
}

impl Source {
    /// The providing node, unless the premise is imported.
    pub fn node(self) -> Option<u64> {
        match self {
            Self::Node(id) | Self::Group(id) => Some(id),
            Self::Import(_) => None,
        }
    }
}

/// An exact rule instance with graph operands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    /// Index into [`Dag::shapes`].
    pub shape: usize,
    pub rank: Option<u64>,
    /// Values of the shape's fields.
    pub operands: Vec<u64>,
}

/// The records that belong to one admission unit, in the table of each name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unit {
    pub names: Range<u64>,
    pub nodes: Range<u64>,
    pub roots: Range<u64>,
    pub imports: Range<u64>,
    pub exports: Range<u64>,
}

/// One local store of a unit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Store {
    pub providers: u64,
    /// First sequence number, tag and length.
    pub runs: Vec<[u64; 3]>,
    /// Graph IDs in stored order.
    pub objects: Vec<u64>,
}

impl Store {
    /// Local and global ID of each object, in stored order.
    pub fn ids(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.rows()
            .map(|(seq, tag, object)| (seq * self.providers + tag, object))
    }

    /// Sequence number, tag and global ID of each object.
    pub fn rows(&self) -> impl Iterator<Item = (u64, u64, u64)> + '_ {
        self.runs
            .iter()
            .flat_map(|&[seq, tag, len]| (0..len).map(move |i| (seq + i, tag)))
            .zip(&self.objects)
            .map(|((seq, tag), &object)| (seq, tag, object))
    }
}

/// A copy of consecutive records in memory, still packed.
pub struct Data {
    info: TableInfo,
    /// Offset and mask of each field.
    fields: Vec<(usize, u64)>,
    stride: usize,
    /// Followed by eight zeros, so that every field can be read as a u64.
    bytes: Vec<u8>,
}

impl Data {
    pub fn len(&self) -> usize {
        self.info.count as usize
    }
    pub fn is_empty(&self) -> bool {
        self.info.count == 0
    }
    pub fn widths(&self) -> &[u8] {
        &self.info.widths
    }
    /// The packed records, for upload to a device.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len() * self.stride]
    }
    pub fn get(&self, record: usize, field: usize) -> u64 {
        assert!(record < self.len(), "record outside table");
        let (offset, mask) = self.fields[field];
        load(&self.bytes[record * self.stride + offset..]) & mask
    }
}

fn load(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(*bytes.first_chunk().expect("padded record"))
}

fn mask(width: u8) -> u64 {
    match width {
        8 => u64::MAX,
        w => (1 << (8 * w)) - 1,
    }
}

impl Dag {
    /// Check the version, layout and checksum. The limit applies to the memory
    /// for the directory and rule shapes. The whole file is read once.
    pub fn open(path: &Path, limit: u64) -> Result<Self> {
        let file = Arc::new(File::open(path)?);
        let len = file.metadata()?.len();
        let mut remaining = limit;
        let dag = Self::at(file, 0, len, &mut remaining)?;
        ensure!(dag.directory().file_len() == len, "incorrect graph length");
        Ok(dag)
    }

    pub(crate) fn at(file: Arc<File>, base: u64, available: u64, limit: &mut u64) -> Result<Self> {
        ensure!(
            available >= HEADER as u64 + CHECKSUM,
            "incomplete derivation graph"
        );
        let mut start = [0; 16];
        file.read_exact_at(&mut start, base)?;
        ensure!(&start[..8] == MAGIC, "unknown derivation graph format");
        let size = load(&start[8..]);
        ensure!(size <= available, "invalid directory length");
        ensure!(size <= *limit, "graph directory exceeds the byte limit");
        let mut bytes = vec![0; usize::try_from(size)?];
        file.read_exact_at(&mut bytes, base)?;
        let directory = Directory::decode(&bytes)?;
        let len = directory.file_len();
        ensure!(len <= available, "incomplete derivation graph");
        let mut expected = [0; 32];
        file.read_exact_at(&mut expected, base + len - CHECKSUM)?;
        ensure!(
            checksum(&file, base, len - CHECKSUM)? == expected,
            "incorrect derivation graph checksum"
        );
        let mut reader = Self(Arc::new(Inner {
            file,
            base,
            directory,
            checksum: expected,
            shapes: Vec::new(),
        }))
        .reader();
        reader.set_budget(*limit - size);
        let shapes = reader.read_shapes().wrap_err("invalid rule shapes")?;
        // Units and texts have a final entry with the end of the last one.
        for table in [Table::Texts, Table::Lists, Table::Nodes, Table::Units] {
            ensure!(
                reader.dag.table(table).count > 0,
                "missing end of {table:?}"
            );
        }
        ensure!(
            reader
                .dag
                .units()
                .checked_mul(6)
                .and_then(|n| n.checked_add(1))
                == Some(reader.dag.table(Table::UnitStores).count)
                && reader.dag.table(Table::SymbolUnits).count
                    == reader.dag.table(Table::Symbols).count,
            "inconsistent table sizes"
        );
        *limit = reader.budget;
        let mut inner = Arc::into_inner(reader.dag.0).expect("only reference");
        inner.shapes = shapes;
        Ok(Self(Arc::new(inner)))
    }

    /// SHA-256 of everything before the checksum itself.
    pub fn checksum(&self) -> [u8; 32] {
        self.0.checksum
    }
    /// Absolute file position of the graph. Directory offsets are relative to it.
    pub fn file_offset(&self) -> u64 {
        self.0.base
    }
    pub fn directory(&self) -> &Directory {
        &self.0.directory
    }
    pub fn table(&self, id: impl Into<TableId>) -> &TableInfo {
        self.0.directory.table(id)
    }
    pub fn shapes(&self) -> &[Shape] {
        &self.0.shapes
    }
    pub fn units(&self) -> u64 {
        self.table(Table::Units).count - 1
    }
    pub fn nodes(&self) -> u64 {
        self.table(Table::Nodes).count - 1
    }
    pub fn rows(&self) -> u64 {
        self.0.shapes.last().map_or(0, |shape| shape.rows.end)
    }

    /// Random access with a private page cache.
    pub fn reader(&self) -> Reader {
        Reader {
            dag: self.clone(),
            pages: Pages((0..PAGES).map(|_| (u64::MAX, Vec::new())).collect()),
            budget: u64::MAX,
        }
    }

    /// Copy records of a table into memory. They are not checked.
    pub fn load(&self, id: impl Into<TableId>, records: Range<u64>) -> Result<Data> {
        let info = self.table(id);
        ensure!(
            records.start <= records.end && records.end <= info.count,
            "records outside table"
        );
        let stride = info.stride();
        let count = records.end - records.start;
        let len = usize::try_from(count)?
            .checked_mul(stride)
            .and_then(|n| n.checked_add(8))
            .ok_or_eyre("table does not fit in memory")?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len)?;
        bytes.resize(len, 0);
        let offset = info.offset + records.start * stride as u64;
        self.0
            .file
            .read_exact_at(&mut bytes[..len - 8], self.0.base + offset)?;
        let mut at = 0;
        let fields = info
            .widths
            .iter()
            .map(|&w| {
                let field = (at, mask(w));
                at += usize::from(w);
                field
            })
            .collect();
        Ok(Data {
            info: TableInfo {
                offset,
                count,
                widths: info.widths.clone(),
            },
            fields,
            stride,
            bytes,
        })
    }
}

/// Reads records by ID. An ID outside its table is an error, as is a reference
/// that is not earlier than its owner within the same table.
pub struct Reader {
    dag: Dag,
    pages: Pages,
    budget: u64,
}

/// A direct-mapped cache of file pages.
struct Pages(Vec<(u64, Vec<u8>)>);

impl Pages {
    fn read(&mut self, dag: &Inner, mut offset: u64, mut out: &mut [u8]) -> Result<()> {
        if out.len() as u64 > 4 * PAGE {
            return Ok(dag.file.read_exact_at(out, dag.base + offset)?);
        }
        while !out.is_empty() {
            let page = offset / PAGE;
            let (tag, data) = &mut self.0[(page % PAGES) as usize];
            if *tag != page {
                *tag = u64::MAX;
                let start = page * PAGE;
                let len = (dag.directory.file_len() - start).min(PAGE);
                data.resize(len as usize, 0);
                dag.file.read_exact_at(data, dag.base + start)?;
                *tag = page;
            }
            let from = &data[(offset % PAGE) as usize..];
            let n = from.len().min(out.len());
            let (head, tail) = out.split_at_mut(n);
            head.copy_from_slice(&from[..n]);
            out = tail;
            offset += n as u64;
        }
        Ok(())
    }
}

impl Reader {
    pub fn dag(&self) -> &Dag {
        &self.dag
    }

    /// Fail once more than this many record bytes have been read. This bounds
    /// the memory needed to follow untrusted sizes.
    pub fn set_budget(&mut self, bytes: u64) {
        self.budget = bytes;
    }

    pub fn remaining_budget(&self) -> u64 {
        self.budget
    }

    fn charge(&mut self, bytes: u64) -> Result<()> {
        self.budget = self
            .budget
            .checked_sub(bytes)
            .ok_or_eyre("graph read exceeds the byte limit")?;
        Ok(())
    }

    /// Append one record of any table, without checking its references.
    pub fn record_into(
        &mut self,
        id: impl Into<TableId>,
        record: u64,
        out: &mut Vec<u64>,
    ) -> Result<()> {
        let id = id.into();
        let stride = self.dag.table(id).stride();
        self.charge(stride as u64)?;
        let info = self.dag.table(id);
        ensure!(record < info.count, "ID {record} outside {id:?}");
        // At most 255 fields of eight bytes.
        let mut buffer = [0; 255 * 8 + 8];
        let offset = info.offset + record * stride as u64;
        self.pages
            .read(&self.dag.0, offset, &mut buffer[..stride])?;
        let mut at = 0;
        out.extend(info.widths.iter().map(|&w| {
            let value = load(&buffer[at..]) & mask(w);
            at += usize::from(w);
            value
        }));
        Ok(())
    }

    /// One record of a table with `N` fields, without checking its references.
    pub fn record<const N: usize>(&mut self, table: Table, record: u64) -> Result<[u64; N]> {
        let mut out = Vec::with_capacity(N);
        self.record_into(table, record, &mut out)?;
        out.try_into()
            .map_err(|_| eyre!("{table:?} does not have {N} fields"))
    }

    /// Consecutive records of a table with one field.
    pub fn values(&mut self, table: Table, records: Range<u64>) -> Result<Vec<u64>> {
        let info = self.dag.table(table);
        ensure!(info.widths.len() == 1, "{table:?} has more than one field");
        ensure!(
            records.start <= records.end && records.end <= info.count,
            "records outside {table:?}"
        );
        let (w, offset) = (info.widths[0], info.offset);
        let count = records.end - records.start;
        self.charge(count.checked_mul(8).ok_or_eyre("list is too long")?)?;
        let mut out = Vec::with_capacity(count as usize);
        let mut buffer = [0; 8 * PAGE as usize + 8];
        let mut at = records.start;
        let step = 8 * PAGE / 8;
        while at < records.end {
            let n = (records.end - at).min(step);
            let len = n as usize * usize::from(w);
            self.pages
                .read(&self.dag.0, offset + at * u64::from(w), &mut buffer[..len])?;
            out.extend((0..n as usize).map(|i| load(&buffer[i * usize::from(w)..]) & mask(w)));
            at += n;
        }
        Ok(out)
    }

    /// The entry `i` of a table of starts.
    fn span(&mut self, starts: Table, i: u64, items: Table) -> Result<Range<u64>> {
        let [start] = self.record(starts, i)?;
        let [end] = self.record(starts, i.checked_add(1).ok_or_eyre("invalid ID")?)?;
        self.range(start, end, items)
    }

    fn range(&self, start: u64, end: u64, items: Table) -> Result<Range<u64>> {
        ensure!(
            start <= end && end <= self.dag.table(items).count,
            "invalid range in {items:?}"
        );
        Ok(start..end)
    }

    /// The bytes of an entry of `Texts`.
    pub fn text(&mut self, id: u64) -> Result<Vec<u8>> {
        let span = self.span(Table::Texts, id, Table::TextBytes)?;
        let bytes = self.values(Table::TextBytes, span)?;
        Ok(bytes.into_iter().map(|b| b as u8).collect())
    }

    pub fn string(&mut self, id: u64) -> Result<String> {
        Ok(String::from_utf8(self.text(id)?)?)
    }

    /// The values of an entry of `Lists`.
    pub fn list(&mut self, id: u64) -> Result<Vec<u64>> {
        let span = self.span(Table::Lists, id, Table::ListItems)?;
        self.values(Table::ListItems, span)
    }

    pub fn digest(&mut self, id: u64) -> Result<[u32; 8]> {
        let limbs: [u64; 8] = self.record(Table::Digests, id)?;
        let mut digest = [0; 8];
        for (out, limb) in digest.iter_mut().zip(limbs) {
            *out = limb.try_into()?;
        }
        Ok(digest)
    }

    pub fn node(&mut self, id: u64) -> Result<Node> {
        let [row, start] = self.record(Table::Nodes, id)?;
        // The final entry only marks the end.
        let [_, end] = self.record(Table::Nodes, id + 1)?;
        ensure!(row < self.dag.rows(), "node {id} has no row");
        Ok(Node {
            row,
            premises: self.range(start, end, Table::Premises)?,
        })
    }

    /// The providers of a node: ranked premises by index, then structural ones
    /// in the order in which the rule reads them. Skipped premises have none.
    pub fn premises(&mut self, id: u64) -> Result<Vec<Premise>> {
        let node = self.node(id)?;
        let mut out = Vec::new();
        for i in node.premises {
            out.push(self.premise(id, i)?);
        }
        Ok(out)
    }

    /// The nodes that depend on each other and include this one.
    pub fn group(&mut self, node: u64) -> Result<Option<Range<u64>>> {
        let (mut low, mut high) = (0, self.dag.table(Table::Groups).count);
        while low < high {
            let middle = low + (high - low) / 2;
            let [first, count] = self.record(Table::Groups, middle)?;
            let end = first.checked_add(count).ok_or_eyre("invalid group")?;
            if node < first {
                high = middle;
            } else if node >= end {
                low = middle + 1;
            } else {
                ensure!(end <= self.dag.nodes(), "group outside the graph");
                return Ok(Some(first..end));
            }
        }
        Ok(None)
    }

    fn premise(&mut self, node: u64, i: u64) -> Result<Premise> {
        let [slot, origin, source] = self.record(Table::Premises, i)?;
        let source = match Origin::from_code(origin)? {
            Origin::Node => {
                ensure!(source < node, "premise of node {node} is not earlier");
                Source::Node(source)
            }
            Origin::Import => {
                self.refer(Table::Symbols, source)?;
                Source::Import(source)
            }
            Origin::Group => {
                let group = self.group(node)?;
                ensure!(
                    group.is_some_and(|group| group.contains(&source)),
                    "premise of node {node} is not in its group"
                );
                Source::Group(source)
            }
        };
        Ok(Premise {
            slot: Slot::from_code(slot)?,
            source,
        })
    }

    /// The index of the shape that a row ID belongs to.
    pub fn shape_of(&self, row: u64) -> Result<usize> {
        let shapes = self.dag.shapes();
        let i = shapes.partition_point(|shape| shape.rows.end <= row);
        ensure!(i < shapes.len(), "row {row} outside the graph");
        Ok(i)
    }

    pub fn row(&mut self, id: u64) -> Result<Row> {
        let shape = self.shape_of(id)?;
        let info = &self.dag.shapes()[shape];
        let mut operands = Vec::with_capacity(info.fields.len() + 1);
        let record = id - info.rows.start;
        self.record_into(TableId::Rows(shape), record, &mut operands)?;
        let rank = operands.remove(0).checked_sub(1);
        let info = &self.dag.shapes()[shape];
        for (&value, field) in operands.iter().zip(&info.fields) {
            if let Some(table) = field.kind.table() {
                self.refer(table, value)?;
            }
        }
        Ok(Row {
            shape,
            rank,
            operands,
        })
    }

    pub fn unit(&mut self, i: u64) -> Result<Unit> {
        ensure!(i < self.dag.units(), "unit {i} outside the graph");
        let a: [u64; 5] = self.record(Table::Units, i)?;
        let b: [u64; 5] = self.record(Table::Units, i + 1)?;
        Ok(Unit {
            names: self.range(a[0], b[0], Table::UnitNames)?,
            nodes: self.range(a[1], b[1], Table::UnitNodes)?,
            roots: self.range(a[2], b[2], Table::UnitRoots)?,
            imports: self.range(a[3], b[3], Table::UnitImports)?,
            exports: self.range(a[4], b[4], Table::UnitExports)?,
        })
    }

    pub fn unit_names(&mut self, i: u64) -> Result<Vec<String>> {
        let names = self.unit(i)?.names;
        let names = self.values(Table::UnitNames, names)?;
        names.into_iter().map(|id| self.string(id)).collect()
    }

    /// Every step of a unit in recorded order, repetitions included. The
    /// premises of each one that are nodes are themselves in the list.
    pub fn unit_nodes(&mut self, i: u64) -> Result<Vec<u64>> {
        let nodes = self.unit(i)?.nodes;
        self.values(Table::UnitNodes, nodes)
    }

    /// The nodes of a unit that no other one of its nodes names as a premise.
    /// A group that nothing else in the unit uses has its first node here.
    /// Everything in the unit is reachable from them. They include the
    /// admission and any row that a rule reads without naming its provider.
    pub fn unit_roots(&mut self, i: u64) -> Result<Vec<u64>> {
        let roots = self.unit(i)?.roots;
        self.values(Table::UnitRoots, roots)
    }

    /// The local objects of a unit and their graph IDs.
    pub fn store(&mut self, unit: u64, kind: StoreKind) -> Result<Store> {
        ensure!(unit < self.dag.units(), "unit {unit} outside the graph");
        let i = unit * 6 + kind.code();
        let [providers, run, object] = self.record(Table::UnitStores, i)?;
        let [_, run_end, object_end] = self.record(Table::UnitStores, i + 1)?;
        let runs = self.range(run, run_end, Table::UnitRuns)?;
        let objects = self.range(object, object_end, Table::UnitObjects)?;
        let mut store = Store {
            providers,
            runs: Vec::new(),
            objects: self.values(Table::UnitObjects, objects)?,
        };
        let mut left = store.objects.len() as u64;
        for i in runs {
            let [seq, tag, len] = self.record(Table::UnitRuns, i)?;
            left = left.checked_sub(len).ok_or_eyre("missing local object")?;
            ensure!(
                tag < providers
                    && (seq.checked_add(len))
                        .and_then(|seq| seq.checked_mul(providers))
                        .is_some(),
                "invalid local ID"
            );
            store.runs.push([seq, tag, len]);
        }
        ensure!(left == 0, "extra local object");
        Ok(store)
    }

    /// The unit that admits a symbol, if it is in this partition. This connects an
    /// import to the admission in that unit.
    pub fn symbol_unit(&mut self, symbol: u64) -> Result<Option<u64>> {
        let [unit] = self.record(Table::SymbolUnits, symbol)?;
        ensure!(unit <= self.dag.units(), "symbol {symbol} has no unit");
        Ok(unit.checked_sub(1))
    }

    fn refer(&self, table: Table, id: u64) -> Result<()> {
        let count = match table {
            Table::Texts | Table::Lists => self.dag.table(table).count - 1,
            _ => self.dag.table(table).count,
        };
        ensure!(id < count, "ID {id} outside {table:?}");
        Ok(())
    }

    /// One record of a table of objects, with its references checked. An
    /// object only refers to earlier objects of its own table.
    pub fn object(&mut self, table: Table, id: u64) -> Result<Vec<u64>> {
        use Table::*;
        let mut out = Vec::new();
        self.record_into(table, id, &mut out)?;
        let r = &out;
        let own = |value| {
            ensure!(value < id, "reference in {table:?} {id} is not earlier");
            Ok(())
        };
        // One plus an ID, or zero.
        let optional = |value: u64| value.checked_sub(1);
        match table {
            Digests => (),
            AxiomSets => {
                self.refer(Digests, r[0])?;
                if let Some(list) = optional(r[1]) {
                    self.refer(Lists, list)?;
                }
            }
            Symbols if r[0] == 0 => self.refer(Digests, r[1])?,
            Symbols => ensure!(r[0] == 1 && r[1] < self.dag.units(), "invalid symbol"),
            Levels => {
                let used = match LevelTag::from_code(r[0])? {
                    LevelTag::Zero | LevelTag::Param => 0,
                    LevelTag::Succ => 1,
                    LevelTag::Max | LevelTag::Imax => 2,
                };
                r[1..1 + used].iter().try_for_each(|&level| own(level))?;
            }
            LevelArrays | ExpressionArrays => {
                if let Some(prefix) = optional(r[0]) {
                    own(prefix)?;
                    let entry = match table {
                        LevelArrays => Levels,
                        _ => Expressions,
                    };
                    self.refer(entry, r[1])?;
                }
            }
            Expressions => {
                use ExpressionTag::*;
                self.refer(AxiomSets, r[7])?;
                match ExpressionTag::from_code(r[0])? {
                    Bvar => (),
                    Fvar => own(r[2])?,
                    Sort => self.refer(Levels, r[1])?,
                    Const => {
                        self.refer(Symbols, r[1])?;
                        self.refer(LevelArrays, r[2])?;
                    }
                    App | Lam | Pi => {
                        own(r[1])?;
                        own(r[2])?;
                    }
                    Let => r[1..4].iter().try_for_each(|&e| own(e))?,
                    Proj => {
                        self.refer(Symbols, r[1])?;
                        own(r[3])?;
                    }
                    Nat | Str => self.refer(Texts, r[1])?,
                }
            }
            Openings => {
                self.refer(Symbols, r[0])?;
                crate::OpeningKind::from_code(r[1])?;
                crate::OpeningRole::from_code(r[8])?;
                self.refer(Expressions, r[3])?;
                if let Some(value) = optional(r[4]) {
                    self.refer(Expressions, value)?;
                }
                self.refer(Digests, r[5])?;
                self.refer(Lists, r[6])?;
                self.refer(AxiomSets, r[7])?;
            }
            Imports => {
                self.refer(Symbols, r[0])?;
                r[1..4].iter().try_for_each(|&d| self.refer(Digests, d))?;
                self.refer(Lists, r[4])?;
                self.refer(Lists, r[5])?;
            }
            _ => eyre::bail!("{table:?} does not hold objects"),
        }
        Ok(out)
    }

    fn read_shapes(&mut self) -> Result<Vec<Shape>> {
        let count = self.dag.directory().shapes() as u64;
        ensure!(
            self.dag.table(Table::Shapes).count == count,
            "wrong number of shapes"
        );
        let mut shapes = Vec::new();
        let (mut row, mut field) = (0, 0);
        for i in 0..count {
            let table = self.dag.table(TableId::Rows(i as usize));
            let (rows, fields) = (table.count, table.widths.len() as u64 - 1);
            let [rule, first_row, first_field] = self.record(Table::Shapes, i)?;
            ensure!(
                first_row == row && first_field == field,
                "shape {i} is not contiguous"
            );
            let end = row.checked_add(rows).ok_or_eyre("too many rows")?;
            let fields = (field..field + fields)
                .map(|at| {
                    let [name, kind, premise] = self.record(Table::ShapeFields, at)?;
                    let kind = Kind::from_code(kind)?;
                    Ok(Field {
                        name: self.string(name)?,
                        kind,
                        premise: match kind {
                            Kind::PremiseRank => Some(premise.try_into()?),
                            _ => None,
                        },
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            field += fields.len() as u64;
            shapes.push(Shape {
                rule: self.string(rule)?,
                fields,
                rows: row..end,
            });
            row = end;
        }
        ensure!(
            field == self.dag.table(Table::ShapeFields).count,
            "extra shape field"
        );
        Ok(shapes)
    }
}
