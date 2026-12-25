//! Interned records on their way to the final file. Table widths and the first
//! row of each shape are only known at the end, so records first go to an
//! unnamed scratch file, once each. The final pass reads that file in order.
//!
//! A frame holds a tag, the payload length and the payload, which identify it,
//! and then its ID. Integers are LEB128. An ID counts the records of its tag.
use super::{
    encode::{Shape, Unit, Word},
    index::Index,
    Provider, Stats,
};
use eyre::{ensure, OptionExt, Result, WrapErr};
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};
use std::{
    fs::File,
    hash::Hasher,
    io::{BufRead, BufReader},
    os::unix::fs::FileExt,
    path::Path,
};
use vlean_dag::{Origin, StoreKind, Table, TableId, TableSpec, Writer, FIXED_TABLES};

/// Bytes kept in memory before writing. Repeats are usually recent.
const TAIL: usize = 1 << 26;
/// Rows are named by shape and index until the first row of a shape is known.
const SHAPE_BITS: u32 = 16;
const INDEX_BITS: u32 = 64 - SHAPE_BITS;
const MAX_VARINT: usize = 10;

/// Assigns global IDs to exact records.
pub(super) trait Sink {
    fn text(&mut self, bytes: &[u8]) -> Result<u64>;
    /// A record of a fixed table. `Table::Lists` stands for the list itself.
    fn record(&mut self, table: Table, record: &[u64]) -> Result<u64>;
    fn shape(&mut self, shape: &Shape) -> Result<u64>;
    /// The rank and operands of a row.
    fn row(&mut self, shape: u64, record: &[u64]) -> Result<u64>;
}

/// The global IDs of a unit's records.
pub(super) struct Global {
    /// By table and position in the unit.
    ids: Vec<Vec<u64>>,
    pub rows: Vec<u64>,
}

impl Global {
    fn get(&self, table: Table, at: u64) -> u64 {
        self.ids[table as usize][at as usize]
    }

    fn list(&self, table: Table, positions: &[u64]) -> Vec<u64> {
        positions.iter().map(|&at| self.get(table, at)).collect()
    }
}

/// What the writer knows about the shapes of one worker.
#[derive(Default)]
pub(super) struct WorkerShapes(Vec<(u64, Vec<Option<Table>>)>);

/// Fill in the global IDs of a unit's records, in the unit's own order.
pub(super) fn resolve(
    unit: &Unit,
    shapes: &mut WorkerShapes,
    sink: &mut impl Sink,
) -> Result<Global> {
    let mut global = Global {
        ids: vec![Vec::new(); FIXED_TABLES],
        rows: Vec::with_capacity(unit.row_shapes.len()),
    };
    for text in &unit.texts {
        let id = sink.text(text)?;
        global.ids[Table::Texts as usize].push(id);
    }
    let mut record = Vec::new();
    for (table, words) in unit.records() {
        record.clear();
        record.extend(words.iter().map(|word| match *word {
            Word::Plain(value) => value,
            Word::Ref(table, at) => global.get(table, at),
            // The addition only wraps for fingerprints.
            Word::Optional(table, at) => at.map_or(0, |at| global.get(table, at).wrapping_add(1)),
        }));
        let id = sink.record(table, &record)?;
        global.ids[table as usize].push(id);
    }
    for shape in &unit.shapes {
        let tables = shape.fields.iter().map(|(_, kind, _)| kind.table());
        shapes.0.push((sink.shape(shape)?, tables.collect()));
    }
    let mut operands = &unit.operands[..];
    for &shape in &unit.row_shapes {
        let (id, tables) = &shapes.0[shape];
        let (row, rest) = operands.split_at(1 + tables.len());
        operands = rest;
        record.clear();
        record.push(row[0]);
        record.extend(
            row[1..]
                .iter()
                .zip(tables)
                .map(|(&value, table)| table.map_or(value, |table| global.get(table, value))),
        );
        global.rows.push(sink.row(*id, &record)?);
    }
    Ok(global)
}

pub(super) fn varint(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn parse(bytes: &mut &[u8]) -> Result<u64> {
    let mut value = 0;
    for shift in (0..64).step_by(7) {
        let (&byte, rest) = bytes.split_first().ok_or_eyre("truncated scratch file")?;
        *bytes = rest;
        value |= u64::from(byte & 0x7f) << shift;
        if byte < 0x80 {
            return Ok(value);
        }
    }
    eyre::bail!("invalid integer in scratch file")
}

/// Exact copies of frequently reused short frames avoid random disk reads into
/// the older part of a library. A miss always uses the full index.
#[derive(Clone)]
struct Cached {
    id: u64,
    len: u8,
    key: [u8; 55],
}

struct Spool {
    file: File,
    tail: Vec<u8>,
    /// File offset of the tail.
    flushed: u64,
    index: Index,
    cache: Vec<Cached>,
    scratch: Vec<u8>,
}

impl Spool {
    fn new(dir: &Path) -> Result<Self> {
        Ok(Self {
            file: super::index::unnamed_file(dir)?,
            // The index reserves position zero.
            tail: vec![0],
            flushed: 0,
            index: Index::new(dir)?,
            cache: Vec::new(),
            scratch: Vec::new(),
        })
    }

    fn append(&mut self, key: &[u8], id: u64) -> Result<u64> {
        let at = self.flushed + self.tail.len() as u64;
        self.tail.extend_from_slice(key);
        varint(&mut self.tail, id);
        if self.tail.len() >= TAIL {
            self.flush()?;
        }
        Ok(at)
    }

    fn flush(&mut self) -> Result<()> {
        self.file
            .write_all_at(&self.tail, self.flushed)
            .wrap_err("cannot write the scratch file")?;
        self.flushed += self.tail.len() as u64;
        self.tail.clear();
        Ok(())
    }

    /// The ID of the frame at `at` if it has exactly this key. Frames never
    /// straddle the start of the tail.
    fn matches(&mut self, at: u64, key: &[u8]) -> Result<Option<u64>> {
        let mut rest = if at >= self.flushed {
            &self.tail[(at - self.flushed) as usize..]
        } else {
            let n = (self.flushed - at).min((key.len() + MAX_VARINT) as u64) as usize;
            self.scratch.resize(n, 0);
            self.file.read_exact_at(&mut self.scratch, at)?;
            &self.scratch[..]
        };
        // The key includes its length, so no key is a prefix of another.
        match rest.split_off(..key.len()) {
            Some(found) if found == key => Ok(Some(parse(&mut rest)?)),
            _ => Ok(None),
        }
    }

    /// The ID of an exact frame, which is `next` if it is new.
    fn intern(&mut self, key: &[u8], next: u64) -> Result<(u64, bool)> {
        let mut h = FxHasher::default();
        h.write(key);
        self.probe(h.finish(), key, next)
    }

    fn probe(&mut self, mut hash: u64, key: &[u8], next: u64) -> Result<(u64, bool)> {
        const SLOTS: usize = 1 << 18;
        let slot = hash as usize & (SLOTS - 1);
        if let Some(hit) = self.cache.get(slot) {
            if hit.key[..hit.len as usize] == *key {
                return Ok((hit.id, false));
            }
        }
        while let Some(at) = self.index.get(hash) {
            if let Some(id) = self.matches(at, key)? {
                // Recent frames are already in memory.
                if at < self.flushed && key.len() <= 55 {
                    if self.cache.is_empty() {
                        let empty = Cached {
                            id: 0,
                            len: 0,
                            key: [0; 55],
                        };
                        self.cache.resize(SLOTS, empty);
                    }
                    let hit = &mut self.cache[slot];
                    hit.id = id;
                    hit.len = key.len() as u8;
                    hit.key[..key.len()].copy_from_slice(key);
                }
                return Ok((id, false));
            }
            hash = hash.wrapping_add(1);
        }
        let at = self.append(key, next)?;
        self.index.insert(hash, at)?;
        Ok((next, true))
    }
}

pub(super) struct Interner {
    spool: Spool,
    /// By `TableId`. Sizes and largest values so far.
    tables: Vec<TableSpec>,
    /// Position of each shape, by first use.
    known: FxHashMap<Shape, u64>,
    /// Rule name and first field.
    shapes: Vec<[u64; 2]>,
    shape_fields: Vec<[u64; 3]>,
    /// One plus the admitting unit of each symbol.
    symbol_units: Vec<u64>,
    /// First node and size of each group of mutually dependent nodes.
    groups: Vec<[u64; 2]>,
    units: u64,
    key: Vec<u8>,
    payload: Vec<u8>,
}

fn grow(max: &mut u64, value: u64) {
    *max = (*max).max(value);
}

impl Interner {
    /// Scratch files are unnamed files in `dir`.
    pub fn new(dir: &Path) -> Result<Self> {
        Ok(Self {
            spool: Spool::new(dir)?,
            tables: Table::ALL
                .iter()
                .map(|table| TableSpec {
                    count: 0,
                    max: vec![0; table.fields().len()],
                })
                .collect(),
            known: FxHashMap::default(),
            shapes: Vec::new(),
            shape_fields: Vec::new(),
            symbol_units: Vec::new(),
            groups: Vec::new(),
            units: 0,
            key: Vec::new(),
            payload: Vec::new(),
        })
    }

    fn frame(&mut self, tag: usize) {
        self.key.clear();
        varint(&mut self.key, tag as u64);
        varint(&mut self.key, self.payload.len() as u64);
        self.key.extend_from_slice(&self.payload);
    }

    /// Frame the payload and intern it in the table with index `tag`.
    fn payload(&mut self, tag: usize) -> Result<(u64, bool)> {
        self.frame(tag);
        let found = self.spool.intern(&self.key, self.tables[tag].count)?;
        self.tables[tag].count += u64::from(found.1);
        Ok(found)
    }

    fn tagged(&mut self, tag: usize, record: &[u64]) -> Result<u64> {
        self.payload.clear();
        for &value in record {
            varint(&mut self.payload, value);
        }
        let found = self.payload(tag)?;
        if found.1 {
            for (max, &value) in self.tables[tag].max.iter_mut().zip(record) {
                grow(max, value);
            }
        }
        Ok(found.0)
    }

    /// Intern rows that depend on each other, or a single row. A group is
    /// identified by its content, with positions for the edges inside it.
    fn group(
        &mut self,
        group: &[usize],
        unit: &Unit,
        global: &Global,
        nodes: &mut [u64],
        named: &mut FxHashSet<u64>,
    ) -> Result<()> {
        let mut premises = Vec::new();
        let uses_itself = |row| {
            let own = Provider::Row(row);
            unit.premises.row(row).iter().any(|p| p.provider == own)
        };
        let mutual = group.len() > 1 || uses_itself(group[0]);
        self.payload.clear();
        if mutual {
            varint(&mut self.payload, group.len() as u64);
        }
        for &row in group {
            let edges = unit.premises.row(row);
            varint(&mut self.payload, global.rows[row]);
            if mutual {
                varint(&mut self.payload, edges.len() as u64);
            }
            for premise in edges {
                let (origin, source) = match premise.provider {
                    Provider::Import { symbol, .. } => {
                        (Origin::Import, global.get(Table::Symbols, symbol))
                    }
                    Provider::Row(provider) => match group.binary_search(&provider) {
                        Ok(at) => (Origin::Group, at as u64),
                        Err(_) => {
                            named.insert(nodes[provider]);
                            (Origin::Node, nodes[provider])
                        }
                    },
                };
                let premise = [premise.slot.code(), origin.code(), source];
                for value in premise {
                    varint(&mut self.payload, value);
                }
                premises.push(premise);
            }
        }
        let table = match mutual {
            true => Table::Groups,
            false => Table::Nodes,
        };
        self.frame(table as usize);
        let next = self.tables[Table::Nodes as usize].count;
        let (first, fresh) = self.spool.intern(&self.key, next)?;
        for (id, &row) in (first..).zip(group) {
            nodes[row] = id;
        }
        if fresh {
            let count = group.len() as u64;
            self.tables[Table::Nodes as usize].count += count;
            let table = &mut self.tables[Table::Premises as usize];
            table.count += premises.len() as u64;
            for premise in &mut premises {
                if premise[1] == Origin::Group.code() {
                    premise[2] += first;
                }
                for (max, &value) in table.max.iter_mut().zip(&*premise) {
                    grow(max, value);
                }
            }
            if mutual {
                self.groups.push([first, count]);
            }
        }
        Ok(())
    }

    /// Add the next unit. Its nodes are interned providers first.
    pub fn unit(&mut self, names: &[String], unit: &Unit, shapes: &mut WorkerShapes) -> Result<()> {
        let names = names
            .iter()
            .map(|name| self.text(name.as_bytes()))
            .collect::<Result<Vec<_>>>()?;
        let global = resolve(unit, shapes, self)?;
        let mut nodes = vec![0; global.rows.len()];
        let mut named = FxHashSet::default();
        for group in unit.groups.iter() {
            self.group(group, unit, &global, &mut nodes, &mut named)?;
        }
        // One node of a group leads to all of them.
        for group in unit.groups.iter() {
            if group.iter().any(|&row| named.contains(&nodes[row])) {
                named.extend(group.iter().map(|&row| nodes[row]));
            } else {
                named.extend(group[1..].iter().map(|&row| nodes[row]));
            }
        }
        let mut seen = FxHashSet::default();
        let roots: Vec<_> = nodes
            .iter()
            .copied()
            .filter(|node| !named.contains(node) && seen.insert(*node))
            .collect();
        self.units += 1;
        for &symbol in &unit.admitted {
            let symbol = global.get(Table::Symbols, symbol) as usize;
            if self.symbol_units.len() <= symbol {
                self.symbol_units.resize(symbol + 1, 0);
            }
            let owner = &mut self.symbol_units[symbol];
            ensure!(*owner == 0, "two units admit the same symbol");
            *owner = self.units;
        }
        self.payload.clear();
        for (table, values) in [
            (Table::UnitNames, names),
            (Table::UnitNodes, nodes),
            (Table::UnitRoots, roots),
            (
                Table::UnitImports,
                global.list(Table::Imports, &unit.imports),
            ),
            (
                Table::UnitExports,
                global.list(Table::Symbols, &unit.exports),
            ),
        ] {
            self.unit_list(table, &values);
        }
        for (store, kind) in unit.stores.iter().zip(StoreKind::ALL) {
            varint(&mut self.payload, store.providers);
            grow(
                &mut self.tables[Table::UnitStores as usize].max[0],
                store.providers,
            );
            varint(&mut self.payload, store.runs.len() as u64);
            let runs = &mut self.tables[Table::UnitRuns as usize];
            runs.count += store.runs.len() as u64;
            for run in &store.runs {
                for (max, &value) in runs.max.iter_mut().zip(run) {
                    varint(&mut self.payload, value);
                    grow(max, value);
                }
            }
            let objects = global.list(kind.table(), &store.objects);
            self.unit_list(Table::UnitObjects, &objects);
        }
        self.frame(Table::Units as usize);
        self.spool.append(&self.key, self.units - 1)?;
        Ok(())
    }

    fn unit_list(&mut self, table: Table, values: &[u64]) {
        varint(&mut self.payload, values.len() as u64);
        let table = &mut self.tables[table as usize];
        table.count += values.len() as u64;
        for &value in values {
            varint(&mut self.payload, value);
            grow(&mut table.max[0], value);
        }
    }

    /// Lay out the file and move every record to its table.
    pub fn finish(mut self, file: File, input_sha256: [u8; 32]) -> Result<Stats> {
        let total = |tables: &[TableSpec], table: Table| tables[table as usize].count;
        let mut first_row = Vec::with_capacity(self.shapes.len());
        let mut rows = 0;
        for table in &self.tables[FIXED_TABLES..] {
            first_row.push(rows);
            rows += table.count;
        }
        let shapes: Vec<_> = self
            .shapes
            .iter()
            .zip(&first_row)
            .map(|(&[rule, field], &row)| [rule, row, field])
            .collect();
        self.symbol_units
            .resize(total(&self.tables, Table::Symbols) as usize, 0);
        let nodes = total(&self.tables, Table::Nodes);
        let stats = Stats {
            units: self.units,
            occurrences: total(&self.tables, Table::UnitNodes),
            unique_rules: rows,
            unique_nodes: nodes,
            premises: total(&self.tables, Table::Premises),
        };

        // Sizes that follow from the others.
        let end = |table| total(&self.tables, table);
        let ends = [
            Table::UnitNames,
            Table::UnitNodes,
            Table::UnitRoots,
            Table::UnitImports,
            Table::UnitExports,
        ]
        .map(end);
        let derived = [
            (Table::Texts, vec![end(Table::TextBytes)]),
            (Table::Lists, vec![end(Table::ListItems)]),
            (
                Table::Nodes,
                vec![rows.saturating_sub(1), end(Table::Premises)],
            ),
            (Table::Units, ends.to_vec()),
        ];
        let stores = [end(Table::UnitRuns), end(Table::UnitObjects)];
        for (table, max) in derived {
            let table = &mut self.tables[table as usize];
            *table = TableSpec {
                count: table.count + 1,
                max,
            };
        }
        self.tables[Table::Units as usize].count = self.units + 1;
        let table = &mut self.tables[Table::UnitStores as usize];
        table.count = self.units * 6 + 1;
        table.max[1..].copy_from_slice(&stores);
        self.columns(Table::Shapes, &shapes);
        let fields = std::mem::take(&mut self.shape_fields);
        self.columns(Table::ShapeFields, &fields);
        let units: Vec<_> = self.symbol_units.iter().map(|&unit| [unit]).collect();
        self.columns(Table::SymbolUnits, &units);
        let groups = std::mem::take(&mut self.groups);
        self.columns(Table::Groups, &groups);

        self.spool.flush()?;
        let Spool { file: input, .. } = self.spool;
        let mut out = Writer::new(file, input_sha256, &self.tables)?;
        for shape in &shapes {
            out.push(Table::Shapes, shape)?;
        }
        for field in &fields {
            out.push(Table::ShapeFields, field)?;
        }
        for unit in &units {
            out.push(Table::SymbolUnits, unit)?;
        }
        for group in &groups {
            out.push(Table::Groups, group)?;
        }
        Distribute {
            out,
            first_row,
            text: 0,
            item: 0,
            node: 0,
            premise: 0,
            unit: [0; 5],
            store: [0; 2],
            record: Vec::new(),
        }
        .run(input)?;
        Ok(stats)
    }

    fn columns<const N: usize>(&mut self, table: Table, records: &[[u64; N]]) {
        let table = &mut self.tables[table as usize];
        table.count = records.len() as u64;
        for record in records {
            for (max, &value) in table.max.iter_mut().zip(record) {
                grow(max, value);
            }
        }
    }
}

impl Sink for Interner {
    fn record(&mut self, table: Table, record: &[u64]) -> Result<u64> {
        if table != Table::Lists {
            debug_assert_eq!(record.len(), table.fields().len());
            return self.tagged(table as usize, record);
        }
        self.payload.clear();
        for &value in record {
            varint(&mut self.payload, value);
        }
        let (id, fresh) = self.payload(table as usize)?;
        if fresh {
            let items = &mut self.tables[Table::ListItems as usize];
            items.count += record.len() as u64;
            for &value in record {
                grow(&mut items.max[0], value);
            }
        }
        Ok(id)
    }

    fn text(&mut self, bytes: &[u8]) -> Result<u64> {
        self.payload.clear();
        self.payload.extend_from_slice(bytes);
        let (id, fresh) = self.payload(Table::Texts as usize)?;
        if fresh {
            let table = &mut self.tables[Table::TextBytes as usize];
            table.count += bytes.len() as u64;
            table.max[0] = 255;
        }
        Ok(id)
    }

    fn shape(&mut self, shape: &Shape) -> Result<u64> {
        if let Some(&id) = self.known.get(shape) {
            return Ok(id);
        }
        let id = self.shapes.len() as u64;
        ensure!(id >> SHAPE_BITS == 0, "too many rule shapes");
        let rule = self.text(shape.rule.as_bytes())?;
        self.shapes.push([rule, self.shape_fields.len() as u64]);
        for (name, kind, premise) in &shape.fields {
            let name = self.text(name.as_bytes())?;
            self.shape_fields
                .push([name, kind.code(), u64::from(*premise)]);
        }
        self.tables.push(TableSpec {
            count: 0,
            max: vec![0; 1 + shape.fields.len()],
        });
        self.known.insert(shape.clone(), id);
        Ok(id)
    }

    fn row(&mut self, shape: u64, record: &[u64]) -> Result<u64> {
        let index = self.tagged(FIXED_TABLES + shape as usize, record)?;
        ensure!(index >> INDEX_BITS == 0, "too many rows of one shape");
        Ok(shape << INDEX_BITS | index)
    }
}

/// The final pass, with the number of variable-size items written so far.
struct Distribute {
    out: Writer,
    first_row: Vec<u64>,
    text: u64,
    item: u64,
    node: u64,
    premise: u64,
    unit: [u64; 5],
    store: [u64; 2],
    record: Vec<u64>,
}

impl Distribute {
    fn run(mut self, input: File) -> Result<()> {
        let mut input = Frames::new(input)?;
        while let Some(tag) = input.next()? {
            self.frame(tag, &input.payload)?;
        }
        self.out.push(Table::Texts, &[self.text])?;
        self.out.push(Table::Lists, &[self.item])?;
        self.out.push(Table::Nodes, &[0, self.premise])?;
        self.out.push(Table::Units, &self.unit)?;
        let [run, object] = self.store;
        self.out.push(Table::UnitStores, &[0, run, object])?;
        self.out.finish()?;
        Ok(())
    }

    fn frame(&mut self, tag: usize, mut payload: &[u8]) -> Result<()> {
        if tag == Table::Texts as usize {
            self.out.push(Table::Texts, &[self.text])?;
            self.out.push_bytes(payload)?;
            self.text += payload.len() as u64;
            return Ok(());
        }
        if tag == Table::Units as usize {
            return self.unit(payload);
        }
        self.record.clear();
        while !payload.is_empty() {
            self.record.push(parse(&mut payload)?);
        }
        if tag == Table::Lists as usize {
            self.out.push(Table::Lists, &[self.item])?;
            for &value in &self.record {
                self.out.push(Table::ListItems, &[value])?;
            }
            self.item += self.record.len() as u64;
        } else if tag == Table::Nodes as usize {
            let record = std::mem::take(&mut self.record);
            let (&row, premises) = record.split_first().ok_or_eyre("missing row")?;
            self.node(row, premises, self.node)?;
            self.record = record;
        } else if tag == Table::Groups as usize {
            let record = std::mem::take(&mut self.record);
            let first = self.node;
            let mut rest = &record[1..];
            while let [row, count, tail @ ..] = rest {
                let (premises, tail) = tail.split_at(*count as usize * 3);
                self.node(*row, premises, first)?;
                rest = tail;
            }
            self.record = record;
        } else {
            let table = match tag.checked_sub(FIXED_TABLES) {
                Some(shape) => TableId::Rows(shape),
                None => Table::ALL[tag].into(),
            };
            self.out.push(table, &self.record)?;
        }
        Ok(())
    }

    /// Write one node of the group that starts at `first`.
    fn node(&mut self, row: u64, premises: &[u64], first: u64) -> Result<()> {
        let row = self.first_row[(row >> INDEX_BITS) as usize] + (row & ((1 << INDEX_BITS) - 1));
        self.out.push(Table::Nodes, &[row, self.premise])?;
        self.node += 1;
        for premise in premises.as_chunks::<3>().0 {
            let mut premise = *premise;
            if premise[1] == Origin::Group.code() {
                premise[2] += first;
            }
            self.out.push(Table::Premises, &premise)?;
            self.premise += 1;
        }
        Ok(())
    }

    fn unit(&mut self, mut payload: &[u8]) -> Result<()> {
        let payload = &mut payload;
        self.out.push(Table::Units, &self.unit)?;
        for (at, table) in self.unit.iter_mut().zip([
            Table::UnitNames,
            Table::UnitNodes,
            Table::UnitRoots,
            Table::UnitImports,
            Table::UnitExports,
        ]) {
            let count = parse(payload)?;
            for _ in 0..count {
                self.out.push(table, &[parse(payload)?])?;
            }
            *at += count;
        }
        for _ in StoreKind::ALL {
            let [run, object] = &mut self.store;
            let providers = parse(payload)?;
            self.out
                .push(Table::UnitStores, &[providers, *run, *object])?;
            let count = parse(payload)?;
            for _ in 0..count {
                let run = [parse(payload)?, parse(payload)?, parse(payload)?];
                self.out.push(Table::UnitRuns, &run)?;
            }
            *run += count;
            let count = parse(payload)?;
            for _ in 0..count {
                self.out.push(Table::UnitObjects, &[parse(payload)?])?;
            }
            *object += count;
        }
        ensure!(payload.is_empty(), "extra unit data in scratch file");
        Ok(())
    }
}

/// Reads the scratch file once and gives its space back on the way, so that
/// scratch and output together stay close to the size of the larger one.
struct Frames {
    input: BufReader<File>,
    at: u64,
    released: u64,
    payload: Vec<u8>,
}

impl Frames {
    fn new(input: File) -> Result<Self> {
        let mut input = BufReader::with_capacity(1 << 20, input);
        std::io::Seek::rewind(&mut input)?;
        std::io::Read::read_exact(&mut input, &mut [0])?;
        Ok(Self {
            input,
            at: 1,
            released: 0,
            payload: Vec::new(),
        })
    }

    fn integer(&mut self) -> Result<u64> {
        let mut bytes = Vec::with_capacity(MAX_VARINT);
        loop {
            let byte = *self
                .input
                .fill_buf()?
                .first()
                .ok_or_eyre("truncated scratch file")?;
            self.input.consume(1);
            self.at += 1;
            bytes.push(byte);
            if byte < 0x80 {
                return parse(&mut &bytes[..]);
            }
        }
    }

    /// The tag of the next frame, with its content in `payload`.
    fn next(&mut self) -> Result<Option<usize>> {
        if self.input.fill_buf()?.is_empty() {
            return Ok(None);
        }
        let tag = self.integer()?;
        let len = self.integer()?;
        self.payload.resize(len as usize, 0);
        std::io::Read::read_exact(&mut self.input, &mut self.payload)?;
        self.at += len;
        self.integer()?;
        if self.at - self.released >= 1 << 28 {
            super::index::release(self.input.get_ref(), self.released, self.at);
            self.released = self.at;
        }
        Ok(Some(tag as usize))
    }
}

/// Fingerprints in place of IDs, for estimates without an index.
#[derive(Default)]
pub(super) struct Fingerprints {
    pub rows: Vec<u64>,
}

impl Fingerprints {
    fn hash(tag: impl std::hash::Hash, values: impl std::hash::Hash) -> u64 {
        let mut h = std::hash::DefaultHasher::new();
        tag.hash(&mut h);
        values.hash(&mut h);
        h.finish()
    }
}

impl Sink for Fingerprints {
    fn text(&mut self, bytes: &[u8]) -> Result<u64> {
        Ok(Self::hash(Table::Texts, bytes))
    }
    fn record(&mut self, table: Table, record: &[u64]) -> Result<u64> {
        Ok(Self::hash(table, record))
    }
    fn shape(&mut self, shape: &Shape) -> Result<u64> {
        Ok(Self::hash(Table::Shapes, shape))
    }
    fn row(&mut self, shape: u64, record: &[u64]) -> Result<u64> {
        let id = Self::hash(shape, record);
        self.rows.push(id);
        Ok(id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collisions_compare_bytes_before_and_after_spill() -> Result<()> {
        let dir = std::env::temp_dir();
        let mut s = Spool::new(&dir)?;
        s.index = Index::with_file_bits(&dir, 9)?;
        let mut next = 0;
        let mut probe = |s: &mut Spool, hash: Option<u64>, key: &[u8]| -> Result<(u64, bool)> {
            let found = match hash {
                Some(hash) => s.probe(hash, key, next)?,
                None => s.intern(key, next)?,
            };
            next += u64::from(found.1);
            Ok(found)
        };
        let key = |text: &[u8]| {
            let mut key = Vec::new();
            varint(&mut key, text.len() as u64);
            key.extend(text);
            key
        };
        let [a, b] = [key(b"hello"), key(b"world")];
        assert_eq!(probe(&mut s, Some(5), &a)?, (0, true));
        assert_eq!(probe(&mut s, Some(5), &b)?, (1, true));
        assert_eq!(probe(&mut s, Some(5), &a)?, (0, false));
        for i in 0..100_000u32 {
            let found = probe(&mut s, None, &key(&i.to_le_bytes()))?;
            assert_eq!(found, (u64::from(i) + 2, true));
        }
        assert_eq!(s.index.file_backed(), 256);
        s.flush()?;
        // The second read of each comes from the cache.
        for _ in 0..2 {
            assert_eq!(probe(&mut s, Some(5), &b)?, (1, false));
            assert_eq!(probe(&mut s, Some(5), &a)?, (0, false));
        }
        for text in [&b"another"[..], b"hel", &[0; 300]] {
            assert!(probe(&mut s, Some(5), &key(text))?.1);
        }
        for i in 0..100_000u32 {
            assert!(!probe(&mut s, None, &key(&i.to_le_bytes()))?.1);
        }
        Ok(())
    }

    #[test]
    fn integers_round_trip() -> Result<()> {
        let mut bytes = Vec::new();
        let values = [0, 1, 127, 128, 1 << 35, u64::MAX];
        for value in values {
            varint(&mut bytes, value);
        }
        let mut rest = &bytes[..];
        for value in values {
            assert_eq!(parse(&mut rest)?, value);
        }
        assert!(rest.is_empty() && parse(&mut rest).is_err());
        Ok(())
    }
}
