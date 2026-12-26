//! Gives equal records of all units one number.
//!
//! Recording threads intern their units at the same time and in any order. A
//! record first gets a temporary handle. Its exact bytes contain the handles of
//! the records it refers to, and equal records have equal handles, so comparing
//! bytes compares whole terms. Final IDs follow the first use of each record in
//! export order. That is only known after all units, so each handle keeps the
//! earliest position that used it, and `finish` turns positions into IDs.
//! The file does not depend on the number of threads or on their timing.
mod finish;
mod handles;
mod stage;

use super::scratch::varint;
use super::{
    encode::{Shape, Unit, Word},
    index::{Exact, ExactWorker},
    Provider, Stats,
};
use eyre::{ensure, eyre, Result};
use handles::Handles;
use rustc_hash::{FxHashMap, FxHashSet};
use stage::{delta, Buffer, Part, Stage};
use std::{
    fs::File,
    hash::Hasher,
    ops::Range,
    path::Path,
    sync::{
        atomic::{AtomicU64, Ordering::Relaxed},
        Arc, Mutex,
    },
};
use vlean_dag::{Origin, StoreKind, Table, FIXED_TABLES};

/// Bits of a position that count within the unit.
const UNIT_SHIFT: u32 = 36;
const MAX_UNITS: usize = 1 << 26;
/// The kinds of records are the fixed tables, and then the rows of all shapes.
const ROWS: usize = FIXED_TABLES;
/// Encoded bytes that the passes after recording handle as one piece.
const PIECE: usize = 1 << 22;

/// The most threads that share the rows of one unit.
const HELPERS: usize = 8;

/// Assigns global numbers to exact records.
pub(super) trait Sink {
    fn text(&mut self, bytes: &[u8]) -> Result<u64>;
    /// A record of a fixed table. `Table::Lists` stands for the list itself.
    fn record(&mut self, table: Table, record: &[Word]) -> Result<u64>;
    fn shape(&mut self, shape: &Shape) -> Result<u64>;
    /// Called for the shape of each row before the first row.
    fn uses(&mut self, _shape: u64) -> Result<()> {
        Ok(())
    }
    /// The rank and operands of a row.
    fn row(&mut self, shape: u64, record: &[u64]) -> Result<u64>;
    /// All rows of a unit.
    fn rows(&mut self, rows: Rows<'_>, out: &mut [u64]) -> Result<()>
    where
        Self: Sized,
    {
        rows.resolve(self, out)
    }
}

/// The global numbers of a unit's records.
pub(super) struct Global {
    /// By table and position in the unit.
    ids: Vec<Vec<u64>>,
    pub rows: Vec<u64>,
}

impl Global {
    fn get(&self, table: Table, at: u64) -> u64 {
        self.ids[table as usize][at as usize]
    }
}

/// The shapes of one worker, with the table of each operand.
#[derive(Default)]
pub(super) struct WorkerShapes(Vec<(u64, Vec<Option<Table>>)>);

/// Consecutive rows of a unit whose other records have numbers.
#[derive(Clone, Copy)]
pub(super) struct Rows<'a> {
    shapes: &'a [usize],
    operands: &'a [u64],
    known: &'a WorkerShapes,
    global: &'a Global,
}

impl<'a> Rows<'a> {
    fn resolve(self, sink: &mut impl Sink, out: &mut [u64]) -> Result<()> {
        let mut operands = self.operands;
        let mut record = Vec::new();
        for (&shape, out) in self.shapes.iter().zip(out) {
            let (id, tables) = &self.known.0[shape];
            let (row, rest) = operands.split_at(1 + tables.len());
            operands = rest;
            record.clear();
            record.push(row[0]);
            record.extend(
                row[1..].iter().zip(tables).map(|(&value, table)| {
                    table.map_or(value, |table| self.global.get(table, value))
                }),
            );
            *out = sink.row(*id, &record)?;
        }
        Ok(())
    }

    fn chunks(mut self, size: usize) -> impl Iterator<Item = Rows<'a>> {
        self.shapes.chunks(size).map(move |shapes| {
            let len = shapes.iter().map(|&s| 1 + self.known.0[s].1.len()).sum();
            let (operands, rest) = self.operands.split_at(len);
            self.operands = rest;
            Rows {
                shapes,
                operands,
                ..self
            }
        })
    }
}

/// Number a unit's records, in the unit's own order.
pub(super) fn resolve(
    unit: &Unit,
    shapes: &mut WorkerShapes,
    sink: &mut impl Sink,
) -> Result<Global> {
    let mut global = Global {
        ids: vec![Vec::new(); FIXED_TABLES],
        rows: Vec::new(),
    };
    for text in &unit.texts {
        let id = sink.text(text)?;
        global.ids[Table::Texts as usize].push(id);
    }
    let mut record = Vec::new();
    for (table, words) in unit.records() {
        record.clear();
        record.extend(words.iter().map(|word| match *word {
            Word::Plain(value) => Word::Plain(value),
            Word::Ref(table, at) => Word::Ref(table, global.get(table, at)),
            Word::Optional(table, at) => Word::Optional(table, at.map(|at| global.get(table, at))),
        }));
        let id = sink.record(table, &record)?;
        global.ids[table as usize].push(id);
    }
    for shape in &unit.shapes {
        let tables = shape.fields.iter().map(|(_, kind, _)| kind.table());
        shapes.0.push((sink.shape(shape)?, tables.collect()));
    }
    for &shape in &unit.row_shapes {
        sink.uses(shapes.0[shape].0)?;
    }
    let mut out = vec![0; unit.row_shapes.len()];
    let rows = Rows {
        shapes: &unit.row_shapes,
        operands: &unit.operands,
        known: shapes,
        global: &global,
    };
    sink.rows(rows, &mut out)?;
    global.rows = out;
    Ok(global)
}

/// The codes of a word: zero for a number, and otherwise the table that the
/// word refers to. An empty optional reference is the number zero.
const REF: u8 = 1;
const OPTIONAL: u8 = 1 + FIXED_TABLES as u8;
const _: () = assert!(FIXED_TABLES < 128);

/// Lists are the only records in which the same field can be a number or a
/// reference. The codes keep such lists apart until all IDs are known.
fn put_word(out: &mut Vec<u8>, word: Word) {
    let (code, value) = match word {
        Word::Plain(value) => (0, value),
        Word::Ref(table, id) => (REF + table as u8, id),
        Word::Optional(_, None) => (0, 0),
        Word::Optional(table, Some(id)) => (OPTIONAL + table as u8, id),
    };
    out.push(code);
    varint(out, value);
}

/// Shapes by first sight. There are few, so one lock is enough.
#[derive(Default)]
struct KnownShapes {
    handles: FxHashMap<Shape, u64>,
    entries: Vec<Arc<KnownShape>>,
}

struct KnownShape {
    shape: Shape,
    /// The earliest use, as a position.
    first: Mutex<u64>,
    /// Handles of the rule name and the field names.
    rule: u64,
    names: Vec<u64>,
}

/// The records of all units. Each recording thread adds units through its own
/// [`Worker`].
pub(super) struct Interner {
    exact: Exact,
    handles: Handles,
    shapes: Mutex<KnownShapes>,
    stage: Stage,
    /// Usually `PIECE`.
    piece: usize,
}

impl Interner {
    /// Scratch files are unnamed files in `dir`. The index keeps up to `memory`
    /// bytes in RAM before it uses them too.
    pub fn new(dir: &Path, memory: u64) -> Result<Self> {
        Self::with_piece(dir, memory, PIECE)
    }

    /// The file does not depend on `piece`.
    fn with_piece(dir: &Path, memory: u64, piece: usize) -> Result<Self> {
        Ok(Self {
            exact: Exact::new(dir, memory)?,
            handles: Handles::new(dir),
            shapes: Mutex::default(),
            stage: Stage::new(dir)?,
            piece,
        })
    }

    /// Access for one thread. A worker takes the units of one `encode::Shapes`,
    /// in the order in which they were encoded.
    pub fn worker(&self) -> Worker<'_> {
        Worker {
            interner: self,
            exact: self.exact.worker(),
            reserves: vec![0..0; ROWS + 1],
            known: WorkerShapes::default(),
            shapes: Vec::new(),
            unit: 0,
            next: 0,
            records: Pending::new(Part::Records),
            lists: Pending::new(Part::Lists),
            buffer: Buffer::default(),
            payload: Vec::new(),
            key: Vec::new(),
        }
    }

    /// Lay out the file and move every record to its table. The units must be
    /// `0..n` and their workers finished.
    pub fn finish(self, file: File, input_sha256: [u8; 32], threads: usize) -> Result<Stats> {
        finish::finish(self, file, input_sha256, threads)
    }
}

/// Records of the current unit that were the first of their kind so far. The
/// head has a few integers for each one and the body its content.
struct Pending {
    part: Part,
    head: Vec<u8>,
    body: Vec<u8>,
    /// Position of the first record and of the last one.
    first: u64,
    last: u64,
    /// The last handle of each kind.
    handles: [u64; ROWS + 1],
}

impl Pending {
    fn new(part: Part) -> Self {
        Self {
            part,
            head: Vec::new(),
            body: Vec::new(),
            first: 0,
            last: 0,
            handles: [0; ROWS + 1],
        }
    }

    fn cut(&mut self, unit: u64, buffer: &mut Buffer, stage: &Stage) -> Result<()> {
        if self.head.is_empty() {
            return Ok(());
        }
        self.handles = [0; ROWS + 1];
        let place = (unit, self.part, self.first);
        buffer.add(stage, place, &mut self.head, &mut self.body)
    }
}

/// How many nodes a record adds, and how many premises in total.
#[derive(Clone, Copy)]
struct Size {
    nodes: u64,
    premises: u64,
}

pub(super) struct Worker<'a> {
    interner: &'a Interner,
    exact: ExactWorker<'a>,
    /// Unused handles of each kind.
    reserves: Vec<Range<u64>>,
    known: WorkerShapes,
    /// By handle. The last unit that used the shape is one plus the unit.
    shapes: Vec<Option<(Arc<KnownShape>, u64)>>,
    unit: u64,
    /// Position of the next record in the unit.
    next: u64,
    records: Pending,
    lists: Pending,
    buffer: Buffer,
    payload: Vec<u8>,
    key: Vec<u8>,
}

/// Let every helper take the next job until none are left.
fn share<'a, J: Send>(
    helpers: &mut [Worker<'a>],
    jobs: impl Iterator<Item = J> + Send,
    work: impl Fn(&mut Worker<'a>, J) -> Result<()> + Sync,
) -> Result<()> {
    let jobs = Mutex::new(jobs);
    let run = |helper: &mut Worker<'a>| loop {
        let Some(job) = lock(&jobs)?.next() else {
            return Ok(());
        };
        work(helper, job)?;
    };
    std::thread::scope(|scope| {
        let run = &run;
        let threads = helpers
            .iter_mut()
            .map(|helper| std::thread::Builder::new().spawn_scoped(scope, move || run(helper)))
            .collect::<std::io::Result<Vec<_>>>()?;
        threads.into_iter().try_for_each(|thread| {
            thread
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        })
    })
}

/// Groups by the longest chain of providers below them, so that those of one
/// wave do not depend on each other. Also the size of each wave.
fn waves(unit: &Unit) -> (Vec<&[usize]>, Vec<usize>) {
    let mut depths = vec![0u32; unit.premises.len()];
    let mut sizes = Vec::new();
    for group in unit.groups.iter() {
        let providers = group.iter().flat_map(|&row| unit.premises.row(row));
        // The rows of this group still have depth zero.
        let depth = providers
            .filter_map(|premise| match premise.provider {
                Provider::Row(row) if group.binary_search(&row).is_err() => Some(depths[row] + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        for &row in group {
            depths[row] = depth;
        }
        if sizes.len() <= depth as usize {
            sizes.push(0);
        }
        sizes[depth as usize] += 1;
    }
    let mut next: Vec<_> = sizes
        .iter()
        .scan(0, |end, size| Some(std::mem::replace(end, *end + size)))
        .collect();
    let mut order = vec![&[][..]; sizes.iter().sum()];
    for group in unit.groups.iter() {
        let at = &mut next[depths[group[0]] as usize];
        order[*at] = group;
        *at += 1;
    }
    (order, sizes)
}

impl<'a> Worker<'a> {
    /// Rows that make up one job when several threads share a unit.
    fn job_size(&self) -> usize {
        self.interner.piece.div_ceil(64)
    }

    /// Workers for parts of the current unit, or none if it has less than about
    /// a million rows or few workers are idle, since the additional passes then
    /// cost more than the threads save. This thread has to wait while they run, so one of
    /// them takes its place.
    fn helpers(&self, rows: usize) -> Vec<Worker<'a>> {
        if rows < 16 * self.job_size() {
            return Vec::new();
        }
        let take = |idle: usize| match idle {
            0..3 => 0,
            _ => idle.min(HELPERS - 1),
        };
        let idle = &self.interner.stage.idle;
        let idle = idle.try_update(Relaxed, Relaxed, |idle| Some(idle - take(idle)));
        let helper = |_| Worker {
            unit: self.unit,
            ..self.interner.worker()
        };
        match take(idle.unwrap_or(0)) {
            0 => Vec::new(),
            taken => (0..=taken).map(helper).collect(),
        }
    }

    /// Write what the helpers still have, and leave their threads to others.
    fn release(&self, helpers: Vec<Worker<'a>>) -> Result<()> {
        self.interner
            .stage
            .idle
            .fetch_add(helpers.len() - 1, Relaxed);
        helpers
            .into_iter()
            .try_for_each(|mut helper| helper.buffer.flush(&self.interner.stage))
    }

    /// End the current segments, so that later records can come from others.
    fn cut(&mut self) -> Result<()> {
        let stage = &self.interner.stage;
        self.records.cut(self.unit, &mut self.buffer, stage)?;
        self.lists.cut(self.unit, &mut self.buffer, stage)
    }

    fn position(&self) -> u64 {
        self.unit << UNIT_SHIFT | self.next
    }

    /// The handle of the payload as a record with this tag, which is a table
    /// or `FIXED_TABLES` and a shape.
    fn handle(&mut self, tag: usize, count: u64) -> Result<u64> {
        self.key.clear();
        varint(&mut self.key, tag as u64);
        varint(&mut self.key, self.payload.len() as u64);
        self.key.extend_from_slice(&self.payload);
        let handles = &self.interner.handles;
        let reserve = &mut self.reserves[kind(tag)];
        let new = || handles.allocate(reserve, count);
        Ok(self.exact.intern(&self.key, new)?.0)
    }

    /// The same, and use the record at the next position.
    fn intern(&mut self, tag: usize, size: Option<Size>) -> Result<u64> {
        let handle = self.handle(tag, size.map_or(1, |size| size.nodes))?;
        if self.claim(handle)? {
            self.stage(tag, handle, size)?;
        }
        Ok(handle)
    }

    /// Use a record at the next position. Whether that is the first use so far.
    fn claim(&mut self, handle: u64) -> Result<bool> {
        let position = self.position();
        self.next += 1;
        self.interner.handles.claim(handle, position)
    }

    /// Keep the payload as the record that was just claimed.
    fn stage(&mut self, tag: usize, handle: u64, size: Option<Size>) -> Result<()> {
        let pending = match tag == Table::Lists as usize {
            true => &mut self.lists,
            false => &mut self.records,
        };
        let at = self.next - 1;
        if pending.head.is_empty() {
            pending.first = at;
            pending.last = at;
        }
        varint(&mut pending.head, tag as u64);
        varint(&mut pending.head, at - pending.last);
        pending.last = at;
        delta(&mut pending.head, &mut pending.handles[kind(tag)], handle);
        varint(&mut pending.head, self.payload.len() as u64);
        if let Some(size) = size {
            varint(&mut pending.head, size.premises);
            if tag == Table::Groups as usize {
                varint(&mut pending.head, size.nodes);
            }
        }
        pending.body.extend_from_slice(&self.payload);
        if pending.head.len() + pending.body.len() >= self.interner.piece {
            pending.cut(self.unit, &mut self.buffer, &self.interner.stage)?;
        }
        Ok(())
    }

    /// The payload for rows that depend on each other, or a single row. A group
    /// is identified by its content, with positions for the edges inside it.
    fn group(
        &mut self,
        group: &[usize],
        unit: &Unit,
        global: &Global,
        nodes: &[AtomicU64],
    ) -> (usize, Size) {
        let uses_itself = |row| {
            let own = Provider::Row(row);
            unit.premises.row(row).iter().any(|p| p.provider == own)
        };
        let mutual = group.len() > 1 || uses_itself(group[0]);
        let mut size = Size {
            nodes: group.len() as u64,
            premises: 0,
        };
        self.payload.clear();
        for &row in group {
            let edges = unit.premises.row(row);
            size.premises += edges.len() as u64;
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
                        Err(_) => (Origin::Node, nodes[provider].load(Relaxed)),
                    },
                };
                for value in [premise.slot.code(), origin.code(), source] {
                    varint(&mut self.payload, value);
                }
            }
        }
        let table = match mutual {
            true => Table::Groups,
            false => Table::Nodes,
        };
        (table as usize, size)
    }

    /// The nodes of all rows.
    fn nodes(&mut self, unit: &Unit, global: &Global) -> Result<Vec<u64>> {
        let nodes: Vec<_> = global.rows.iter().map(|_| AtomicU64::new(0)).collect();
        let put = |group: &[usize], first| {
            for (handle, &row) in (first..).zip(group) {
                nodes[row].store(handle, Relaxed);
            }
        };
        let mut helpers = self.helpers(nodes.len());
        if helpers.is_empty() {
            for group in unit.groups.iter() {
                let (tag, size) = self.group(group, unit, global, &nodes);
                put(group, self.intern(tag, Some(size))?);
            }
            return Ok(nodes.into_iter().map(AtomicU64::into_inner).collect());
        }
        // The handles need those of all providers, but no order beyond that.
        let handle = |worker: &mut Worker<'_>, groups: &[&[usize]]| -> Result<()> {
            for group in groups {
                let (tag, size) = worker.group(group, unit, global, &nodes);
                put(group, worker.handle(tag, size.nodes)?);
            }
            Ok(())
        };
        let size = self.job_size();
        let (order, sizes) = waves(unit);
        let mut rest = &order[..];
        let part = size.div_ceil(16);
        for wave in sizes {
            let (groups, later) = rest.split_at(wave);
            rest = later;
            match wave < 2 * part {
                true => handle(self, groups)?,
                false => share(&mut helpers, groups.chunks(part), handle)?,
            }
        }
        // Then the records, in the order of their positions.
        self.cut()?;
        let start = self.next;
        self.next += order.len() as u64;
        drop(order);
        let mut groups = unit.groups.iter().peekable();
        let parts = std::iter::from_fn(|| {
            groups.peek()?;
            Some(groups.by_ref().take(size).collect::<Vec<_>>())
        });
        share(&mut helpers, parts.enumerate(), |worker, (i, groups)| {
            worker.next = start + (i * size) as u64;
            for group in groups {
                let handle = nodes[group[0]].load(Relaxed);
                if worker.claim(handle)? {
                    let (tag, size) = worker.group(group, unit, global, &nodes);
                    worker.stage(tag, handle, Some(size))?;
                }
            }
            worker.cut()
        })?;
        self.release(helpers)?;
        Ok(nodes.into_iter().map(AtomicU64::into_inner).collect())
    }

    /// Add a unit. Each one is added once, by any worker at any time. After an
    /// error the graph cannot be finished.
    pub fn unit(&mut self, i: usize, names: &[String], unit: &Unit) -> Result<()> {
        ensure!(i < MAX_UNITS, "too many units");
        self.unit = i as u64;
        self.next = 0;
        let names = names
            .iter()
            .map(|name| self.text(name.as_bytes()))
            .collect::<Result<Vec<_>>>()?;
        let mut known = std::mem::take(&mut self.known);
        let global = resolve(unit, &mut known, self);
        self.known = known;
        let global = global?;
        let nodes = self.nodes(unit, &global)?;
        ensure!(self.next >> UNIT_SHIFT == 0, "too many records in one unit");
        let roots = roots(unit, &nodes);

        self.cut()?;
        let stage = &self.interner.stage;
        let (mut head, mut body) = (Vec::new(), Vec::new());
        // Most nodes take one to five bytes.
        let size = self.interner.piece.div_ceil(4);
        for (i, part) in nodes.chunks(size).enumerate() {
            varint(&mut head, part.len() as u64);
            put_handles(&mut body, part.iter().copied());
            let place = (self.unit, Part::Nodes, (i * size) as u64);
            self.buffer.add(stage, place, &mut head, &mut body)?;
        }
        let symbols =
            |positions: &[u64]| -> Vec<u64> { global.list(Table::Symbols, positions).collect() };
        let imports: Vec<_> = global.list(Table::Imports, &unit.imports).collect();
        for list in [&names, &roots, &imports, &symbols(&unit.exports)] {
            varint(&mut head, list.len() as u64);
            varint(&mut body, list.len() as u64);
            put_handles(&mut body, list.iter().copied());
        }
        let runs: usize = unit.stores.iter().map(|store| store.runs.len()).sum();
        let objects: usize = unit.stores.iter().map(|store| store.objects.len()).sum();
        varint(&mut head, runs as u64);
        varint(&mut head, objects as u64);
        for (store, kind) in unit.stores.iter().zip(StoreKind::ALL) {
            varint(&mut body, store.providers);
            varint(&mut body, store.runs.len() as u64);
            for &value in store.runs.iter().flatten() {
                varint(&mut body, value);
            }
            varint(&mut body, store.objects.len() as u64);
            put_handles(&mut body, global.list(kind.table(), &store.objects));
        }
        varint(&mut body, unit.admitted.len() as u64);
        put_handles(&mut body, symbols(&unit.admitted).into_iter());
        let place = (self.unit, Part::Unit, 0);
        self.buffer.add(stage, place, &mut head, &mut body)
    }

    // A worker moving to another partition is unavailable to helpers here.
    pub fn flush(mut self) -> Result<()> {
        self.buffer.flush(&self.interner.stage)
    }

    /// Write what is still buffered. A worker that is dropped without this
    /// loses units, which `Interner::finish` reports.
    pub fn finish(mut self) -> Result<()> {
        self.buffer.flush(&self.interner.stage)?;
        self.interner.stage.idle.fetch_add(1, Relaxed);
        Ok(())
    }
}

/// The distinct nodes that no other node uses, in order.
fn roots(unit: &Unit, nodes: &[u64]) -> Vec<u64> {
    let mut used = vec![false; nodes.len()];
    for group in unit.groups.iter() {
        for premise in group.iter().flat_map(|&row| unit.premises.row(row)) {
            if let Provider::Row(row) = premise.provider {
                used[row] |= group.binary_search(&row).is_err();
            }
        }
    }
    let rows = || nodes.iter().copied().zip(&used);
    // Few rows are left, but some can have the node of a used one.
    let left: FxHashSet<_> = rows().filter(|(_, &used)| !used).map(|(n, _)| n).collect();
    let mut named: FxHashSet<_> = rows()
        .filter(|(node, &used)| used && left.contains(node))
        .map(|(node, _)| node)
        .collect();
    // One node of a group leads to all of them.
    for group in unit.groups.iter().filter(|group| group.len() > 1) {
        let used = group
            .iter()
            .any(|&row| used[row] || named.contains(&nodes[row]));
        let rest = &group[usize::from(!used)..];
        named.extend(rest.iter().map(|&row| nodes[row]));
    }
    let mut seen = FxHashSet::default();
    rows()
        .filter(|(node, &used)| !used && !named.contains(node) && seen.insert(*node))
        .map(|(node, _)| node)
        .collect()
}

impl Global {
    fn list<'a>(&'a self, table: Table, positions: &'a [u64]) -> impl Iterator<Item = u64> + 'a {
        positions.iter().map(move |&at| self.get(table, at))
    }
}

/// Neighbours in these lists often have neighbouring handles.
fn put_handles(out: &mut Vec<u8>, handles: impl Iterator<Item = u64>) {
    let mut last = 0;
    for handle in handles {
        delta(out, &mut last, handle);
    }
}

/// The kind of records with this tag. Groups are nodes.
fn kind(tag: usize) -> usize {
    match tag == Table::Groups as usize {
        true => Table::Nodes as usize,
        false => tag.min(ROWS),
    }
}

impl Sink for Worker<'_> {
    fn text(&mut self, bytes: &[u8]) -> Result<u64> {
        self.payload.clear();
        self.payload.extend_from_slice(bytes);
        self.intern(Table::Texts as usize, None)
    }

    fn record(&mut self, table: Table, record: &[Word]) -> Result<u64> {
        debug_assert!(table == Table::Lists || record.len() == table.fields().len());
        self.payload.clear();
        for &word in record {
            put_word(&mut self.payload, word);
        }
        self.intern(table as usize, None)
    }

    fn shape(&mut self, shape: &Shape) -> Result<u64> {
        // Only a use can claim the names, so this looks up their handles.
        let mut names = Vec::with_capacity(shape.fields.len());
        for name in std::iter::once(&shape.rule).chain(shape.fields.iter().map(|f| &f.0)) {
            self.payload.clear();
            self.payload.extend_from_slice(name.as_bytes());
            names.push(self.handle(Table::Texts as usize, 1)?);
        }
        let mut known = lock(&self.interner.shapes)?;
        let next = known.entries.len() as u64;
        let id = *known.handles.entry(shape.clone()).or_insert(next);
        if id == next {
            known.entries.push(Arc::new(KnownShape {
                shape: shape.clone(),
                first: Mutex::new(u64::MAX),
                rule: names.remove(0),
                names,
            }));
        }
        let entry = known.entries[id as usize].clone();
        drop(known);
        let at = id as usize;
        if self.shapes.len() <= at {
            self.shapes.resize(at + 1, None);
        }
        self.shapes[at] = Some((entry, 0));
        Ok(id)
    }

    /// The first unit that uses a shape is also the first to use its names, if
    /// no earlier record does. A unit that only looks like the first claims
    /// them at a later position than the real one.
    fn uses(&mut self, shape: u64) -> Result<()> {
        let unit = self.unit + 1;
        let Some(Some((known, last))) = self.shapes.get_mut(shape as usize) else {
            return Err(eyre!("unknown shape"));
        };
        if std::mem::replace(last, unit) == unit {
            return Ok(());
        }
        let known = known.clone();
        let position = self.position();
        self.next += 1;
        {
            let mut first = lock(&known.first)?;
            if *first <= position {
                return Ok(());
            }
            *first = position;
        }
        self.text(known.shape.rule.as_bytes())?;
        for (name, ..) in &known.shape.fields {
            self.text(name.as_bytes())?;
        }
        Ok(())
    }

    fn row(&mut self, shape: u64, record: &[u64]) -> Result<u64> {
        self.payload.clear();
        for &value in record {
            varint(&mut self.payload, value);
        }
        self.intern(FIXED_TABLES + shape as usize, None)
    }

    fn rows(&mut self, rows: Rows<'_>, out: &mut [u64]) -> Result<()> {
        let mut helpers = self.helpers(out.len());
        if helpers.is_empty() {
            return rows.resolve(self, out);
        }
        let size = self.job_size();
        self.cut()?;
        let start = self.next;
        self.next += out.len() as u64;
        let parts = rows.chunks(size).zip(out.chunks_mut(size)).enumerate();
        share(&mut helpers, parts, |worker, (i, (rows, out))| {
            worker.next = start + (i * size) as u64;
            rows.resolve(worker, out)?;
            worker.cut()
        })?;
        self.release(helpers)
    }
}

fn lock<T>(mutex: &Mutex<T>) -> Result<std::sync::MutexGuard<'_, T>> {
    mutex
        .lock()
        .map_err(|_| eyre!("another registry worker panicked"))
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
    fn record(&mut self, table: Table, record: &[Word]) -> Result<u64> {
        let values: Vec<_> = record.iter().map(|word| word.value()).collect();
        Ok(Self::hash(table, &values[..]))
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
mod tests;
