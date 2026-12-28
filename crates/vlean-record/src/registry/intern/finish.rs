//! Final IDs and the final file, once all units are known.
//!
//! A segment names the records that its unit could be the first to use. The
//! unit is the first if it still owns the handle. Counting these records gives
//! the first ID of each table for every run of segments, so all passes divide
//! the runs between threads: count, number, find the largest value of each
//! column, and write. Only lists are numbered by one thread.
use super::{
    handles::Handles,
    kind, lock,
    stage::{parse_delta, Part, Segment, Staged},
    Interner, KnownShape, FIXED_TABLES, OPTIONAL, REF, ROWS, UNIT_SHIFT,
};
use crate::registry::{
    scratch::{parse, varint},
    Stats,
};
use eyre::{ensure, OptionExt, Result, WrapErr};
use rustc_hash::{FxHashMap, FxHasher};
use std::{
    fs::File,
    hash::Hasher,
    ops::Range,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
    time::Instant,
};
use vlean_dag::{Origin, StoreKind, Table, TableId, TableSpec, Writer};

struct Progress(Option<Instant>);

impl Progress {
    fn log(&self, message: impl FnOnce() -> String) {
        if let Some(start) = self.0 {
            let seconds = start.elapsed().as_secs_f64();
            eprintln!("Graph output {seconds:.3}s: {}", message());
        }
    }
}

/// Handle `count` items on some threads, in order of their start. Returns the
/// state of each thread.
fn parallel<S: Send>(
    threads: usize,
    count: usize,
    state: impl Fn() -> S + Sync,
    work: impl Fn(&mut S, usize) -> Result<()> + Sync,
) -> Result<Vec<S>> {
    let next = AtomicUsize::new(0);
    let run = || {
        let mut state = state();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= count {
                return Ok(state);
            }
            if let Err(e) = work(&mut state, i) {
                next.store(count, Ordering::Relaxed);
                return Err(e);
            }
        }
    };
    std::thread::scope(|scope| {
        let threads = threads.clamp(1, count.max(1));
        let handles: Vec<_> = (1..threads)
            .map(|_| std::thread::Builder::new().spawn_scoped(scope, run))
            .collect::<std::io::Result<_>>()?;
        let mut states = vec![run()];
        for handle in handles {
            states.push(
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            );
        }
        states.into_iter().collect()
    })
}

/// Consecutive segments without lists.
struct Run {
    segments: Vec<Segment>,
    /// Where each fixed table continues, new records or not. Records can
    /// contain these positions.
    first: [u64; FIXED_TABLES],
    /// The first position and the count, only for tags with new records.
    tables: Vec<(usize, u64, u64)>,
}

impl Run {
    /// Set the next ID of each tag. No ID matches a shape without new rows.
    fn start(&self, rows: &[Rows], next: &mut Vec<u64>) {
        next.clear();
        next.extend(self.first);
        next.resize(FIXED_TABLES + rows.len(), u64::MAX);
        for &(tag, first, _) in &self.tables {
            if let Some(shape) = tag.checked_sub(FIXED_TABLES) {
                next[tag] = rows[shape].first + first;
            }
        }
    }
}

/// Divide the segments into runs of at least `size` bytes.
fn runs(segments: &[Segment], size: usize) -> Vec<Run> {
    let mut runs = Vec::new();
    let mut run = Vec::new();
    let mut bytes = 0;
    for segment in segments.iter().filter(|s| s.part != Part::Lists) {
        run.push(*segment);
        bytes += segment.len();
        if bytes >= size {
            bytes = 0;
            runs.push(std::mem::take(&mut run));
        }
    }
    runs.push(run);
    let run = |segments| Run {
        segments,
        first: [0; FIXED_TABLES],
        tables: Vec::new(),
    };
    runs.into_iter().map(run).collect()
}

/// A record that a segment names.
struct Entry {
    tag: usize,
    position: u64,
    handle: u64,
    /// Bytes of its content.
    len: usize,
    /// Only for nodes and groups.
    premises: u64,
    nodes: u64,
}

struct Entries<'a> {
    head: &'a [u8],
    position: u64,
    handles: [u64; ROWS + 1],
}

impl<'a> Entries<'a> {
    fn new(segment: &Segment, head: &'a [u8]) -> Self {
        Self {
            head,
            position: segment.unit << UNIT_SHIFT | segment.first,
            handles: [0; ROWS + 1],
        }
    }

    fn next(&mut self) -> Result<Option<Entry>> {
        if self.head.is_empty() {
            return Ok(None);
        }
        let head = &mut self.head;
        let tag = parse(head)? as usize;
        self.position += parse(head)?;
        let handle = parse_delta(head, &mut self.handles[kind(tag)])?;
        let len = parse(head)? as usize;
        let group = tag == Table::Groups as usize;
        let premises = match group || tag == Table::Nodes as usize {
            true => parse(head)?,
            false => 0,
        };
        let nodes = if group { parse(head)? } else { 1 };
        Ok(Some(Entry {
            tag,
            position: self.position,
            handle,
            len,
            premises,
            nodes,
        }))
    }
}

/// The counts that a unit's own segment starts with.
const UNIT_COUNTS: [Table; 6] = [
    Table::UnitNames,
    Table::UnitRoots,
    Table::UnitImports,
    Table::UnitExports,
    Table::UnitRuns,
    Table::UnitObjects,
];
const UNIT_STARTS: [Table; 5] = [
    Table::UnitNames,
    Table::UnitNodes,
    Table::UnitRoots,
    Table::UnitImports,
    Table::UnitExports,
];

/// What a segment adds to each table, by tag.
fn count(
    staged: &Staged,
    handles: &Handles,
    segment: &Segment,
    buffer: &mut Vec<u8>,
    counts: &mut [u64],
) -> Result<()> {
    let mut head = staged.head(segment, buffer)?;
    match segment.part {
        Part::Unit => {
            for table in UNIT_COUNTS {
                counts[table as usize] += parse(&mut head)?;
            }
            counts[Table::Units as usize] += 1;
            counts[Table::UnitStores as usize] += StoreKind::ALL.len() as u64;
        }
        Part::Nodes => counts[Table::UnitNodes as usize] += parse(&mut head)?,
        Part::Records | Part::Lists => {
            let mut entries = Entries::new(segment, head);
            while let Some(entry) = entries.next()? {
                if !handles.owned(entry.handle, entry.position)? {
                    continue;
                }
                counts[entry.tag] += 1;
                if entry.tag == Table::Texts as usize {
                    counts[Table::TextBytes as usize] += entry.len as u64;
                }
                counts[Table::Premises as usize] += entry.premises;
                if entry.tag == Table::Groups as usize {
                    counts[Table::Nodes as usize] += entry.nodes;
                }
            }
        }
    }
    Ok(())
}

/// Receives the records of a run, in order for each table.
trait Output {
    fn push(&mut self, table: TableId, record: &[u64]) -> Result<()>;
    fn bytes(&mut self, bytes: &[u8]) -> Result<()>;
    fn admitted(&mut self, _symbol: u64, _unit: u64) {}
}

/// The largest value of each field, and the unit of each admitted symbol.
struct Largest {
    tables: Vec<Vec<u64>>,
    admitted: Vec<(u64, u64)>,
}

fn grow(max: &mut [u64], record: &[u64]) {
    for (max, &value) in max.iter_mut().zip(record) {
        *max = (*max).max(value);
    }
}

impl Output for Largest {
    fn push(&mut self, table: TableId, record: &[u64]) -> Result<()> {
        grow(&mut self.tables[table.index()], record);
        Ok(())
    }
    fn bytes(&mut self, _: &[u8]) -> Result<()> {
        Ok(())
    }
    fn admitted(&mut self, symbol: u64, unit: u64) {
        self.admitted.push((symbol, unit));
    }
}

impl Output for vlean_dag::Section<'_> {
    fn push(&mut self, table: TableId, record: &[u64]) -> Result<()> {
        vlean_dag::Section::push(self, table, record)
    }
    fn bytes(&mut self, bytes: &[u8]) -> Result<()> {
        self.push_bytes(bytes)
    }
}

/// How rows of one shape are written.
struct Rows {
    /// Position of the shape in the file.
    shape: usize,
    first: u64,
    /// The table of each operand.
    tables: Vec<Option<Table>>,
}

/// Replaces handles by IDs.
struct Relocate<'a> {
    staged: &'a Staged,
    handles: &'a Handles,
    /// By shape handle.
    rows: &'a [Rows],
}

/// One thread's buffers.
#[derive(Default)]
struct Local {
    bytes: Vec<u8>,
    record: Vec<u64>,
    /// By tag, the next ID or position.
    next: Vec<u64>,
}

impl Relocate<'_> {
    fn run(&self, run: &Run, local: &mut Local, out: &mut impl Output) -> Result<()> {
        let Local {
            bytes,
            record,
            next,
        } = local;
        run.start(self.rows, next);
        for segment in &run.segments {
            let (head, body) = self.staged.read(segment, bytes)?;
            match segment.part {
                Part::Unit => self.unit(segment, body, next, out)?,
                Part::Nodes => {
                    let mut body = body;
                    let mut last = 0;
                    for _ in 0..parse(&mut &head[..])? {
                        let node = self.handles.id(parse_delta(&mut body, &mut last)?)?;
                        out.push(Table::UnitNodes.into(), &[node])?;
                        next[Table::UnitNodes as usize] += 1;
                    }
                }
                Part::Records => self.records(segment, (head, body), record, next, out)?,
                Part::Lists => eyre::bail!("lists are written on their own"),
            }
        }
        Ok(())
    }

    fn records(
        &self,
        segment: &Segment,
        (head, mut body): (&[u8], &[u8]),
        record: &mut Vec<u64>,
        next: &mut [u64],
        out: &mut impl Output,
    ) -> Result<()> {
        let mut entries = Entries::new(segment, head);
        while let Some(entry) = entries.next()? {
            let mut content = body
                .split_off(..entry.len)
                .ok_or_eyre("truncated scratch file")?;
            let id = self.handles.id(entry.handle)?;
            // IDs follow first use, so a record that belongs to an earlier
            // unit has a smaller ID than the next one with its tag.
            let tag = entry.tag;
            if let Some(rows) = tag.checked_sub(FIXED_TABLES) {
                let rows = &self.rows[rows];
                if id != next[tag] {
                    continue;
                }
                next[tag] += 1;
                record.clear();
                record.push(parse(&mut content)?);
                for table in &rows.tables {
                    let value = parse(&mut content)?;
                    record.push(match table {
                        Some(_) => self.handles.id(value)?,
                        None => value,
                    });
                }
                out.push(TableId::Rows(rows.shape), record)?;
                continue;
            }
            if id != next[kind(tag)] {
                continue;
            }
            let table = Table::ALL[tag];
            match table {
                Table::Texts => {
                    out.push(table.into(), &[next[Table::TextBytes as usize]])?;
                    out.bytes(content)?;
                    next[Table::TextBytes as usize] += content.len() as u64;
                    next[tag] += 1;
                }
                Table::Nodes => {
                    let row = parse(&mut content)?;
                    self.node(row, &mut content, entry.premises, id, next, out)?;
                }
                Table::Groups => {
                    out.push(table.into(), &[id, entry.nodes])?;
                    next[tag] += 1;
                    for _ in 0..entry.nodes {
                        let row = parse(&mut content)?;
                        let premises = parse(&mut content)?;
                        self.node(row, &mut content, premises, id, next, out)?;
                    }
                }
                _ => {
                    record.clear();
                    while !content.is_empty() {
                        record.push(self.word(&mut content)?);
                    }
                    out.push(table.into(), record)?;
                    next[tag] += 1;
                }
            }
        }
        Ok(())
    }

    fn word(&self, bytes: &mut &[u8]) -> Result<u64> {
        let code = *bytes.split_off_first().ok_or_eyre("truncated word")?;
        let value = parse(bytes)?;
        Ok(match code {
            0 => value,
            OPTIONAL.. => self.handles.id(value)? + 1,
            REF.. => self.handles.id(value)?,
        })
    }

    /// Write one node of the group that starts at `first`.
    fn node(
        &self,
        row: u64,
        content: &mut &[u8],
        premises: u64,
        first: u64,
        next: &mut [u64],
        out: &mut impl Output,
    ) -> Result<()> {
        let start = next[Table::Premises as usize];
        out.push(Table::Nodes.into(), &[self.handles.id(row)?, start])?;
        next[Table::Nodes as usize] += 1;
        next[Table::Premises as usize] += premises;
        for _ in 0..premises {
            let [slot, origin, source] = [parse(content)?, parse(content)?, parse(content)?];
            let source = match Origin::from_code(origin)? {
                Origin::Node | Origin::Import => self.handles.id(source)?,
                Origin::Group => first + source,
            };
            out.push(Table::Premises.into(), &[slot, origin, source])?;
        }
        Ok(())
    }

    fn unit(
        &self,
        segment: &Segment,
        mut body: &[u8],
        next: &mut [u64],
        out: &mut impl Output,
    ) -> Result<()> {
        let body = &mut body;
        out.push(
            Table::Units.into(),
            &UNIT_STARTS.map(|table| next[table as usize]),
        )?;
        next[Table::Units as usize] += 1;
        for table in [
            Table::UnitNames,
            Table::UnitRoots,
            Table::UnitImports,
            Table::UnitExports,
        ] {
            self.list(table, body, next, out)?;
        }
        for _ in StoreKind::ALL {
            let providers = parse(body)?;
            let starts = [Table::UnitRuns, Table::UnitObjects].map(|table| next[table as usize]);
            out.push(Table::UnitStores.into(), &[providers, starts[0], starts[1]])?;
            next[Table::UnitStores as usize] += 1;
            let count = parse(body)?;
            for _ in 0..count {
                let run = [parse(body)?, parse(body)?, parse(body)?];
                out.push(Table::UnitRuns.into(), &run)?;
            }
            next[Table::UnitRuns as usize] += count;
            self.list(Table::UnitObjects, body, next, out)?;
        }
        let mut last = 0;
        for _ in 0..parse(body)? {
            let symbol = self.handles.id(parse_delta(body, &mut last)?)?;
            out.admitted(symbol, segment.unit);
        }
        ensure!(body.is_empty(), "extra unit data in scratch file");
        Ok(())
    }

    fn list(
        &self,
        table: Table,
        body: &mut &[u8],
        next: &mut [u64],
        out: &mut impl Output,
    ) -> Result<()> {
        let count = parse(body)?;
        let mut last = 0;
        for _ in 0..count {
            let id = self.handles.id(parse_delta(body, &mut last)?)?;
            out.push(table.into(), &[id])?;
        }
        next[table as usize] += count;
        Ok(())
    }
}

/// Distinct lists by their final numbers. Lists of different things can have
/// equal numbers, and then they are one list in the file.
#[derive(Default)]
struct Lists {
    /// Each list as integers, one after another.
    bytes: Vec<u8>,
    ends: Vec<usize>,
    /// By hash, with consecutive hashes on collisions.
    index: FxHashMap<u64, u64>,
    items: u64,
    max: u64,
}

impl Lists {
    fn get(&self, i: usize) -> &[u8] {
        let start = i.checked_sub(1).map_or(0, |i| self.ends[i]);
        &self.bytes[start..self.ends[i]]
    }

    fn intern(&mut self, items: &[u64], key: &mut Vec<u8>) -> u64 {
        key.clear();
        for &item in items {
            varint(key, item);
        }
        let mut h = FxHasher::default();
        h.write(key);
        let mut hash = h.finish();
        while let Some(&id) = self.index.get(&hash) {
            if self.get(id as usize) == *key {
                return id;
            }
            hash = hash.wrapping_add(1);
        }
        let id = self.ends.len() as u64;
        self.index.insert(hash, id);
        self.bytes.extend_from_slice(key);
        self.ends.push(self.bytes.len());
        self.items += items.len() as u64;
        self.max = items.iter().copied().fold(self.max, u64::max);
        id
    }

    /// Number all lists in order of first use. The records in them have IDs
    /// already, and a list comes after the lists that it contains.
    fn number(relocate: &Relocate) -> Result<Self> {
        let mut lists = Self::default();
        let (mut bytes, mut items, mut key) = (Vec::new(), Vec::new(), Vec::new());
        let segments = relocate.staged.segments.iter();
        for segment in segments.filter(|s| s.part == Part::Lists) {
            let (head, mut body) = relocate.staged.read(segment, &mut bytes)?;
            let mut entries = Entries::new(segment, head);
            while let Some(entry) = entries.next()? {
                let mut content = body
                    .split_off(..entry.len)
                    .ok_or_eyre("truncated scratch file")?;
                if !relocate.handles.owned(entry.handle, entry.position)? {
                    continue;
                }
                items.clear();
                while !content.is_empty() {
                    items.push(relocate.word(&mut content)?);
                }
                let id = lists.intern(&items, &mut key);
                relocate.handles.number(entry.handle, id)?;
            }
            relocate.staged.release(segment);
        }
        lists.index = FxHashMap::default();
        Ok(lists)
    }

    fn write(&self, out: &mut Writer) -> Result<()> {
        let mut start = 0;
        for i in 0..self.ends.len() {
            out.push(Table::Lists, &[start])?;
            let mut items = self.get(i);
            while !items.is_empty() {
                out.push(Table::ListItems, &[parse(&mut items)?])?;
                start += 1;
            }
        }
        out.push(Table::Lists, &[start])
    }
}

/// The shapes in order of first use, with the handle that each one had.
fn order_shapes(shapes: &[Arc<KnownShape>]) -> Result<Vec<usize>> {
    let mut order = Vec::with_capacity(shapes.len());
    for (handle, shape) in shapes.iter().enumerate() {
        let first = *lock(&shape.first)?;
        ensure!(first < u64::MAX, "a shape has no rows");
        order.push((first, handle));
    }
    order.sort_unstable();
    Ok(order.into_iter().map(|(_, handle)| handle).collect())
}

pub(super) fn finish(
    interner: Interner,
    file: File,
    input_sha256: [u8; 32],
    threads: usize,
) -> Result<Stats> {
    let verbose = std::env::var_os("VLEAN_RECORD_PROGRESS").is_some();
    let progress = Progress(verbose.then(Instant::now));
    let Interner {
        exact,
        handles,
        shapes,
        stage,
        piece,
    } = interner;
    if verbose {
        let usage = exact.usage()?;
        progress.log(|| format!("all units interned, index {usage:?}"));
    }
    // Nothing is looked up from here on, so make room for the output.
    drop(exact);
    let shapes = shapes
        .into_inner()
        .map_err(|_| eyre::eyre!("another registry worker panicked"))?
        .entries;
    let staged = stage.close()?;
    let units = staged.units()?;
    let mut runs = runs(&staged.segments, piece);
    let tags = FIXED_TABLES + shapes.len();
    progress.log(|| {
        let (bytes, segments) = (staged.bytes, staged.segments.len());
        format!("{units} units staged in {bytes} bytes, {segments} segments")
    });

    // Count the new records of each run.
    let counted = parallel(
        threads,
        runs.len(),
        || (vec![0; tags], Vec::new(), Vec::new()),
        |(counts, buffer, found), i| {
            counts.fill(0);
            for segment in &runs[i].segments {
                count(&staged, &handles, segment, buffer, counts)?;
            }
            let some = counts.iter().enumerate().filter(|(_, &n)| n > 0);
            found.push((i, some.map(|(tag, &n)| (tag, 0, n)).collect::<Vec<_>>()));
            Ok(())
        },
    )?;
    for (i, tables) in counted.into_iter().flat_map(|(_, _, found)| found) {
        runs[i].tables = tables;
    }
    let mut totals = vec![0; tags];
    for run in &mut runs {
        run.first.copy_from_slice(&totals[..FIXED_TABLES]);
        for (tag, first, count) in &mut run.tables {
            *first = totals[*tag];
            totals[*tag] += *count;
        }
    }

    // Lay out the shapes.
    let order = order_shapes(&shapes)?;
    let mut rows: Vec<_> = shapes
        .iter()
        .map(|known| Rows {
            shape: 0,
            first: 0,
            tables: known.shape.fields.iter().map(|f| f.1.table()).collect(),
        })
        .collect();
    let mut unique_rules = 0;
    for (shape, &handle) in order.iter().enumerate() {
        rows[handle].shape = shape;
        rows[handle].first = unique_rules;
        unique_rules += totals[FIXED_TABLES + handle];
    }
    let total = |table: Table| totals[table as usize];
    let stats = Stats {
        units,
        occurrences: total(Table::UnitNodes),
        unique_rules,
        unique_nodes: total(Table::Nodes),
        premises: total(Table::Premises),
    };
    progress.log(|| format!("counted {stats:?}"));

    // Give every record its ID.
    parallel(
        threads,
        runs.len(),
        || (Vec::new(), Vec::new()),
        |(next, buffer), i| {
            runs[i].start(&rows, next);
            for segment in runs[i].segments.iter().filter(|s| s.part == Part::Records) {
                let mut entries = Entries::new(segment, staged.head(segment, buffer)?);
                while let Some(entry) = entries.next()? {
                    if !handles.owned(entry.handle, entry.position)? {
                        continue;
                    }
                    let next = &mut next[match entry.tag >= FIXED_TABLES {
                        true => entry.tag,
                        false => kind(entry.tag),
                    }];
                    // The first node of a group has the others after it.
                    for i in 0..entry.nodes {
                        handles.number(entry.handle + i, *next)?;
                        *next += 1;
                    }
                }
            }
            Ok(())
        },
    )?;
    progress.log(|| "numbered all records except lists".into());
    let relocate = Relocate {
        staged: &staged,
        handles: &handles,
        rows: &rows,
    };
    let lists = Lists::number(&relocate)?;
    progress.log(|| format!("numbered {} lists", lists.ends.len()));

    // Find the width of each column.
    let mut specs: Vec<_> = Table::ALL
        .iter()
        .map(|&table| (total(table), table.fields().len()))
        .chain(order.iter().map(|&handle| {
            let fields = shapes[handle].shape.fields.len();
            (totals[FIXED_TABLES + handle], 1 + fields)
        }))
        .map(|(count, fields)| TableSpec {
            count,
            max: vec![0; fields],
        })
        .collect();
    let largest = parallel(
        threads,
        runs.len(),
        || {
            let tables = specs.iter().map(|spec| spec.max.clone()).collect();
            let admitted = Vec::new();
            (Local::default(), Largest { tables, admitted })
        },
        |(local, largest), i| relocate.run(&runs[i], local, largest),
    )?;
    let mut symbol_units = vec![[0]; total(Table::Symbols) as usize];
    for (_, largest) in largest {
        for (spec, max) in specs.iter_mut().zip(&largest.tables) {
            grow(&mut spec.max, max);
        }
        for (symbol, unit) in largest.admitted {
            let [owner] = &mut symbol_units[symbol as usize];
            ensure!(*owner == 0, "two units admit the same symbol");
            *owner = unit + 1;
        }
    }
    let mut shape_records = Vec::new();
    let mut fields = Vec::new();
    for &handle in &order {
        let known = &shapes[handle];
        shape_records.push([
            handles.id(known.rule)?,
            rows[handle].first,
            fields.len() as u64,
        ]);
        for ((_, kind, premise), &name) in known.shape.fields.iter().zip(&known.names) {
            fields.push([handles.id(name)?, kind.code(), u64::from(*premise)]);
        }
    }
    derive(&mut specs, &stats, &lists);
    columns(&mut specs, Table::Shapes, &shape_records);
    columns(&mut specs, Table::ShapeFields, &fields);
    columns(&mut specs, Table::SymbolUnits, &symbol_units);
    progress.log(|| "measured all columns".into());

    // Write everything.
    let mut out = Writer::new(file, input_sha256, &specs)?;
    for record in &shape_records {
        out.push(Table::Shapes, record)?;
    }
    for record in &fields {
        out.push(Table::ShapeFields, record)?;
    }
    for record in &symbol_units {
        out.push(Table::SymbolUnits, record)?;
    }
    lists.write(&mut out)?;
    drop((lists, symbol_units));
    parallel(threads, runs.len(), Local::default, |local, i| {
        let run = &runs[i];
        let ranges = run.tables.iter().map(|&(tag, first, count)| {
            let table = match tag.checked_sub(FIXED_TABLES) {
                Some(shape) => TableId::Rows(rows[shape].shape),
                None => Table::ALL[tag].into(),
            };
            (table, first..first + count)
        });
        let mut section = out.section(ranges)?;
        relocate.run(run, local, &mut section)?;
        section.finish()?;
        run.segments.iter().for_each(|s| staged.release(s));
        Ok(())
    })?;
    // The ends of the last entries.
    let ends: [(Table, Vec<u64>); 4] = [
        (Table::Texts, vec![total(Table::TextBytes)]),
        (Table::Nodes, vec![0, total(Table::Premises)]),
        (Table::Units, UNIT_STARTS.map(total).to_vec()),
        (
            Table::UnitStores,
            vec![0, total(Table::UnitRuns), total(Table::UnitObjects)],
        ),
    ];
    let last = |table: Table| -> Range<u64> { total(table)..total(table) + 1 };
    let mut section = out.section(
        ends.iter()
            .map(|(table, _)| ((*table).into(), last(*table))),
    )?;
    for (table, record) in &ends {
        section.push(*table, record)?;
    }
    section.finish()?;
    progress.log(|| "wrote all tables".into());
    drop((handles, staged));
    out.finish().wrap_err("cannot complete the graph")?;
    progress.log(|| "wrote the checksum".into());
    Ok(stats)
}

/// Sizes that follow from the others.
fn derive(specs: &mut [TableSpec], stats: &Stats, lists: &Lists) {
    let end = |specs: &[TableSpec], table: Table| specs[table as usize].count;
    if end(specs, Table::Texts) > 0 {
        specs[Table::TextBytes as usize].max = vec![255];
    }
    specs[Table::Lists as usize].count = lists.ends.len() as u64;
    specs[Table::ListItems as usize] = TableSpec {
        count: lists.items,
        max: vec![lists.max],
    };
    let ends = [
        (Table::Texts, vec![end(specs, Table::TextBytes)]),
        (Table::Lists, vec![lists.items]),
        (
            Table::Nodes,
            vec![stats.unique_rules.saturating_sub(1), stats.premises],
        ),
        (
            Table::Units,
            UNIT_STARTS.map(|table| end(specs, table)).to_vec(),
        ),
        (
            Table::UnitStores,
            vec![
                specs[Table::UnitStores as usize].max[0],
                end(specs, Table::UnitRuns),
                end(specs, Table::UnitObjects),
            ],
        ),
    ];
    for (table, max) in ends {
        let spec = &mut specs[table as usize];
        spec.count += 1;
        spec.max = max;
    }
}

fn columns<const N: usize>(specs: &mut [TableSpec], table: Table, records: &[[u64; N]]) {
    let spec = &mut specs[table as usize];
    spec.count = records.len() as u64;
    for record in records {
        grow(&mut spec.max, record);
    }
}
