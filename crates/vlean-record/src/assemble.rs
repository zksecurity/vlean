//! Lower units of one registry partition to one kernel certificate.
//!
//! The registry stores one derivation per unit and names every row and object by an ID that is
//! shared across its partition. A row that an earlier unit already proved is kept once. The
//! result is untrusted. Replay it, or rely on the verified kernel proof of the batch.
//!
//! Units are first checked in parallel. They are then numbered in order, which gives every
//! distinct object and row its place, and only those are decoded, again in parallel.
//!
//! [`assemble`] is the whole lowering. The rest is public for the GPU planner, which packs most
//! rows from the same numbering without a certificate row between.
mod decode;
mod pool;
mod scan;
mod table;

use crate::Registry;
use decode::{Decoder, Templates};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use pool::ordered;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use scan::{Scan, Scanner};
use std::{
    fmt,
    sync::{Mutex, PoisonError},
    thread,
};
pub use table::{Records, ShapeIndex, Tables};
use vlean_cert::{
    width::INTEGER_LIMIT, ArrayNode, AxiomSet, Certificate, ExprNode, Expression, ExpressionArray,
    Fields, Id, Import, Level, LevelArray, LevelNode, Row, RuleInstance, Slot, SlotRole, Store,
    Stores,
};
use vlean_dag::{Dag, Kind};

/// Encoded bytes that one unit may read.
const UNIT_LIMIT: u64 = 4 << 30;
/// Units scanned at a time. Each worker has a page cache and sets of the size of the partition.
const WORKERS: usize = 64;
/// Rows decoded at a time.
pub const CHUNK: usize = 1 << 13;

/// The selection cannot be one certificate, whatever the memory. Fewer units can be.
#[derive(Debug)]
pub struct Oversize;
impl fmt::Display for Oversize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "admission ranks exceed {INTEGER_LIMIT}")
    }
}
impl std::error::Error for Oversize {}

pub fn shift(rank: u64, base: u64) -> Result<u64> {
    rank.checked_add(base)
        .filter(|&rank| rank < u64::from(INTEGER_LIMIT))
        .ok_or_else(|| Oversize.into())
}

fn workers() -> usize {
    thread::available_parallelism().map_or(1, |n| n.get().min(WORKERS))
}

/// The merged certificate, or one of its units, has more rule rows than the caller allows.
#[derive(Debug)]
pub struct RowLimit {
    /// The unit that is too large on its own, counting its repeated rows.
    pub unit: Option<usize>,
    pub max_rows: usize,
}
impl fmt::Display for RowLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let max = self.max_rows;
        match self.unit {
            Some(unit) => write!(f, "registry unit {unit} exceeds {max} rule rows"),
            None => write!(f, "recording exceeds {max} rule rows"),
        }
    }
}
impl std::error::Error for RowLimit {}

/// Table entries by ID. The memory is only touched where the batch has entries.
fn dense(count: u64) -> Result<Vec<u32>> {
    ensure!(count < u64::from(u32::MAX), "the partition is too large");
    Ok(vec![0; count as usize])
}

/// The certificate IDs of the partition's objects of one kind.
pub struct Ids {
    /// One plus the certificate ID, or zero.
    pub ids: Vec<u32>,
    /// The partition ID of each certificate object.
    pub objects: Vec<u64>,
}

impl Ids {
    fn new(dag: &Dag, kind: Kind) -> Result<Self> {
        let table = kind.table().ok_or_eyre("not an object kind")?;
        Ok(Self {
            ids: dense(dag.table(table).count)?,
            objects: Vec::new(),
        })
    }
    fn assign(&mut self, object: u64) {
        let id = &mut self.ids[object as usize];
        if *id == 0 {
            self.objects.push(object);
            *id = self.objects.len() as u32;
        }
    }
    fn get(&self, object: u64) -> Option<Id> {
        let id = *self.ids.get(object as usize)?;
        id.checked_sub(1).map(Id::from)
    }
}

/// The rank of a node, in one word. Zero is left for a node that is not known.
#[derive(Clone, Copy)]
pub struct Rank(u32);

impl Rank {
    /// The rank is still relative to the unit that uses the node.
    const RELATIVE: u32 = 1 << 31;

    /// `relative` marks a row that belongs to the admission interval of its unit. A rank that is
    /// out of range is cut, so the largest one of the unit must be checked first.
    fn new(rank: Option<u64>, relative: bool) -> Self {
        let rank = rank.map_or(1, |rank| 2 + rank.min(INTEGER_LIMIT.into()) as u32);
        Self(rank | if relative { Self::RELATIVE } else { 0 })
    }
    fn relative(self) -> bool {
        self.0 & Self::RELATIVE != 0
    }
    fn stored(self) -> Option<u64> {
        (self.0 & !Self::RELATIVE).checked_sub(2).map(u64::from)
    }
    /// In a unit admitted above `base`.
    #[inline]
    pub fn within(self, base: u64) -> Option<u64> {
        let base = if self.relative() { base } else { 0 };
        self.stored().map(|rank| rank + base)
    }
}

/// Where the rows of one unit start in the certificate.
pub struct Unit {
    /// By [`Kind`].
    objects: [usize; 6],
    pub rules: usize,
    /// The unit is admitted above this rank.
    pub base: u64,
}

/// The distinct objects and rows of the batch, numbered by first use.
pub struct Numbering {
    /// By [`Kind`].
    pub ids: [Ids; 6],
    /// The [`Rank`] of each node.
    ranks: Vec<u32>,
    /// The node of each certificate row.
    pub rules: Vec<u64>,
    pub units: Vec<Unit>,
}

/// The distinct rows of a batch, as in [`Numbering`].
struct Rules {
    ranks: Vec<u32>,
    nodes: Vec<u64>,
    /// The first row of each unit.
    starts: Vec<usize>,
}

impl Rules {
    /// Every unit gets its own rank interval. A repeated derivation keeps the rank of its first
    /// occurrence, which is lower.
    fn new(dag: &Dag, scans: &[Scan], bases: &[u64]) -> Result<Self> {
        let mut rules = Self {
            ranks: dense(dag.nodes())?,
            nodes: Vec::new(),
            starts: Vec::with_capacity(scans.len()),
        };
        for (unit, base) in scans.iter().zip(bases) {
            rules.starts.push(rules.nodes.len());
            for (&node, &rank) in unit.nodes.iter().zip(&unit.ranks) {
                let known = &mut rules.ranks[node as usize];
                if rank.relative() {
                    *known = rank.0;
                } else if *known == 0 {
                    *known = Rank::new(rank.stored().map(|rank| rank + base), false).0;
                } else {
                    continue;
                }
                rules.nodes.push(node);
            }
        }
        Ok(rules)
    }
}

impl Numbering {
    /// `bases` has the rank above which each unit is admitted.
    fn new(dag: &Dag, scans: &[Scan], bases: &[u64]) -> Result<Self> {
        let kinds = [
            Kind::Expression,
            Kind::Level,
            Kind::ExpressionArray,
            Kind::LevelArray,
            Kind::Slot,
            Kind::AxiomSet,
        ];
        let objects = || {
            let ids = kinds.into_par_iter().map(|kind| {
                let mut ids = Ids::new(dag, kind)?;
                let mut starts = Vec::with_capacity(scans.len());
                for unit in scans {
                    starts.push(ids.objects.len());
                    let objects = &unit.objects[kind as usize];
                    objects.iter().for_each(|&object| ids.assign(object));
                }
                Ok((ids, starts))
            });
            ids.collect::<Result<Vec<_>>>()
        };
        let (objects, rules) = rayon::join(objects, || Rules::new(dag, scans, bases));
        let (ids, objects): (Vec<_>, Vec<_>) = objects?.into_iter().unzip();
        let rules = rules?;
        let units = bases.iter().zip(rules.starts).enumerate();
        let units = units.map(|(i, (&base, rules))| Unit {
            objects: std::array::from_fn(|kind| objects[kind][i]),
            rules,
            base,
        });
        Ok(Self {
            units: units.collect(),
            ids: ids.try_into().ok().expect("one entry for each kind"),
            ranks: rules.ranks,
            rules: rules.nodes,
        })
    }

    pub fn objects(&self, kind: Kind) -> &[u64] {
        &self.ids[kind as usize].objects
    }

    #[inline]
    pub fn get(&self, kind: Kind, object: u64) -> Result<Id> {
        self.ids
            .get(kind as usize)
            .and_then(|ids| ids.get(object))
            .ok_or_else(|| eyre!("unresolved {kind:?} id {object}"))
    }

    /// The rank of a node of the batch.
    #[inline]
    pub fn rank(&self, node: u64) -> Option<Rank> {
        self.ranks.get(node as usize).copied().map(Rank)
    }

    /// The position in `units` of the one that first used an item.
    pub fn unit_of(&self, item: usize, start: impl Fn(&Unit) -> usize) -> usize {
        self.units.partition_point(|unit| start(unit) <= item) - 1
    }
}

/// The declarations of a batch. Units share most of them, and each distinct record is read once.
#[derive(Default)]
pub struct Boundary {
    pub slots: Vec<Row<Slot>>,
    /// Openings of imported declarations that agree with `slots`.
    openings: FxHashSet<u64>,
    seen_imports: FxHashSet<u64>,
    imports: FxHashMap<Id, Import>,
    exports: Vec<Id>,
}

impl Boundary {
    /// Add a unit's slots. A declaration that an earlier unit of the batch admitted is not
    /// imported again, and several openings of one import are combined.
    fn add(&mut self, decoder: &mut Decoder<'_>, unit: &Scan, base: u64) -> Result<()> {
        decoder.reader.set_budget(UNIT_LIMIT);
        let symbols = &unit.objects[Kind::Slot as usize];
        let rows = &mut self.slots;
        for (&opening, &symbol) in unit.openings.iter().zip(symbols) {
            if self.openings.contains(&opening) {
                continue;
            }
            let id = decoder.numbering.get(Kind::Slot, symbol)?;
            let mut slot = decoder.opening(opening)?;
            if let SlotRole::Admitted { rank } | SlotRole::Private { rank } = &mut slot.role {
                *rank = shift(*rank, base)?;
            } else {
                self.openings.insert(opening);
            }
            if id as usize == rows.len() {
                rows.push(Row {
                    seq: id,
                    tag: 0,
                    node: slot,
                });
                continue;
            }
            let prior = &mut rows
                .get_mut(id as usize)
                .ok_or_eyre("missing earlier slot")?
                .node;
            ensure!(
                slot.role == SlotRole::Imported
                    && prior.name == slot.name
                    && prior.ty == slot.ty
                    && prior.u == slot.u
                    && prior.kind == slot.kind
                    && prior.ax == slot.ax,
                "incompatible declaration openings"
            );
            if let Some(value) = slot.value {
                ensure!(
                    *prior.value.get_or_insert(value) == value,
                    "inconsistent value openings"
                );
            }
        }
        for &import in &unit.imports {
            if !self.seen_imports.insert(import) {
                continue;
            }
            let import = decoder.import(import)?;
            let slot = rows
                .get(import.slot as usize)
                .ok_or_eyre("unknown import slot")?;
            if slot.node.role != SlotRole::Imported {
                continue;
            }
            if let Some(prior) = self.imports.get_mut(&import.slot) {
                ensure!(
                    prior.address == import.address
                        && prior.info == import.info
                        && prior.axioms == import.axioms
                        && prior.info_fields == import.info_fields
                        && prior.recursor_rules == import.recursor_rules,
                    "inconsistent declaration imports"
                );
                prior.bind_type |= import.bind_type;
                prior.bind_value |= import.bind_value;
            } else {
                self.imports.insert(import.slot, import);
            }
        }
        for &export in &unit.exports {
            self.exports
                .push(decoder.numbering.get(Kind::Slot, export)?);
        }
        Ok(())
    }
}

/// The items of a batch, ready to be decoded in any order.
pub struct Batch<'a> {
    pub dag: &'a Dag,
    pub tables: &'a Tables,
    /// By registry index, for errors.
    pub units: &'a [usize],
    pub numbering: &'a Numbering,
}

impl Batch<'_> {
    /// Decode `count` items in parallel. `unit` is the position of an item's unit, for errors, of
    /// which the first is returned. `empty` fills the place of an item with an error.
    fn decode<T: Send>(
        &self,
        count: usize,
        unit: impl Fn(usize) -> usize + Sync,
        empty: impl Fn() -> T + Sync,
        decode: impl Fn(&mut Decoder<'_>, usize) -> Result<T> + Sync,
    ) -> Result<Vec<T>> {
        let failed: Mutex<Option<(usize, eyre::Report)>> = Mutex::new(None);
        let mut out = Vec::new();
        (0..count)
            .into_par_iter()
            .with_min_len(CHUNK)
            .map_init(
                || self.dag.reader(),
                |reader, i| {
                    let mut decoder = Decoder {
                        reader,
                        tables: self.tables,
                        numbering: self.numbering,
                    };
                    decoder.reader.set_budget(UNIT_LIMIT);
                    decode(&mut decoder, i).unwrap_or_else(|error| {
                        let mut failed = failed.lock().unwrap_or_else(PoisonError::into_inner);
                        if failed.as_ref().is_none_or(|(first, _)| i < *first) {
                            *failed = Some((i, error));
                        }
                        empty()
                    })
                },
            )
            // In place, unlike a collection of results.
            .collect_into_vec(&mut out);
        match failed.into_inner().unwrap_or_else(PoisonError::into_inner) {
            Some((i, error)) => Err(error.wrap_err(context(self.units[unit(i)]))),
            None => Ok(out),
        }
    }

    fn objects<T: Send + Clone + Sync>(
        &self,
        kind: Kind,
        empty: T,
        decode: impl Fn(&mut Decoder<'_>, u64) -> Result<T> + Sync,
    ) -> Result<Store<T>> {
        let objects = self.numbering.objects(kind);
        let unit = |i| {
            self.numbering
                .unit_of(i, |unit| unit.objects[kind as usize])
        };
        let row = |i: usize, node| Row {
            seq: i as Id,
            tag: 0,
            node,
        };
        let rows = self.decode(
            objects.len(),
            unit,
            || row(0, empty.clone()),
            |decoder, i| Ok(row(i, decode(decoder, objects[i])?)),
        )?;
        Ok(Store { providers: 1, rows })
    }

    pub fn stores(&self) -> Result<Stores> {
        let sets = Kind::AxiomSet as usize;
        let array = || ArrayNode::Nil;
        Ok(Stores {
            axiom_sets: self.decode(
                self.numbering.ids[sets].objects.len(),
                |i| self.numbering.unit_of(i, |unit| unit.objects[sets]),
                || AxiomSet {
                    id: 0,
                    digest: [0; 8],
                    addresses: None,
                },
                |decoder, i| decoder.axiom_set(i as Id),
            )?,
            levels: self.objects(
                Kind::Level,
                Level {
                    node: LevelNode::Zero,
                    lpb: 0,
                },
                |decoder, id| decoder.level(id),
            )?,
            level_arrays: self.objects(
                Kind::LevelArray,
                LevelArray {
                    node: array(),
                    len: 0,
                    lpb: 0,
                },
                |decoder, id| decoder.level_array(id),
            )?,
            expressions: self.objects(
                Kind::Expression,
                Expression {
                    node: ExprNode::Bvar { index: 0 },
                    lbr: 0,
                    fvb: 0,
                    lpb: 0,
                    ax: 0,
                },
                |decoder, id| decoder.expression(id),
            )?,
            expression_arrays: self.objects(
                Kind::ExpressionArray,
                ExpressionArray {
                    node: array(),
                    len: 0,
                    lbr: 0,
                    fvb: 0,
                },
                |decoder, id| decoder.expression_array(id),
            )?,
        })
    }

    /// The rules at the given places of the certificate.
    pub fn rules(
        &self,
        count: usize,
        place: impl Fn(usize) -> usize + Sync,
        slots: &[Row<Slot>],
    ) -> Result<Vec<RuleInstance>> {
        let templates = &Templates::new(self.dag);
        let unit = |i| self.numbering.unit_of(place(i), |unit| unit.rules);
        let empty = || RuleInstance {
            rule: String::new(),
            fields: Fields::default(),
            rank: None,
        };
        self.decode(count, unit, empty, |decoder, i| {
            let base = self.numbering.units[unit(i)].base;
            decoder.rule(self.numbering.rules[place(i)], base, templates, slots)
        })
    }
}

pub fn context(unit: usize) -> String {
    format!("lower registry unit {unit}")
}

/// The distinct objects and rows of `units` in the given order, and their declarations. `first` is
/// the registry index of the first unit of the partition, which must have all of `units`.
pub fn number(
    dag: &Dag,
    first: usize,
    units: &[usize],
    tables: &Tables,
) -> Result<(Numbering, Boundary)> {
    ensure!(!units.is_empty(), "empty registry selection");
    let mut seen = FxHashSet::default();
    for &unit in units {
        ensure!(
            unit >= first && ((unit - first) as u64) < dag.units(),
            "unit {unit} outside recording partition"
        );
        ensure!(seen.insert(unit), "duplicate registry unit {unit}");
    }
    let mut scanners = (0..workers().min(units.len()))
        .map(|_| Scanner::new(dag, tables))
        .collect::<Result<Vec<_>>>()?;
    let mut scans = Vec::with_capacity(units.len());
    let mut bases = Vec::with_capacity(units.len());
    // The highest rank so far. The next unit is admitted above it.
    let mut last = 0;
    ordered(
        &mut scanners,
        units.len(),
        |scanner, i| {
            scanner
                .scan((units[i] - first) as u64)
                .wrap_err_with(|| context(units[i]))
        },
        |unit| {
            bases.push(last);
            last = shift(unit.last, last).wrap_err_with(|| context(units[scans.len()]))?;
            scans.push(unit);
            Ok(())
        },
    )?;
    drop(scanners);
    let numbering = Numbering::new(dag, &scans, &bases)?;
    let mut boundary = Boundary::default();
    let mut decoder = Decoder {
        reader: &mut dag.reader(),
        tables,
        numbering: &numbering,
    };
    for (i, (unit, &base)) in scans.iter().zip(&bases).enumerate() {
        boundary
            .add(&mut decoder, unit, base)
            .wrap_err_with(|| context(units[i]))?;
    }
    // Each one is several large allocations.
    scans.into_par_iter().for_each(drop);
    Ok((numbering, boundary))
}

impl Boundary {
    pub fn certificate(self, stores: Stores, rules: Vec<RuleInstance>) -> Certificate {
        let mut imports: Vec<_> = self.imports.into_values().collect();
        imports.sort_unstable_by_key(|import| import.slot);
        Certificate {
            stores,
            slots: Store {
                providers: 1,
                rows: self.slots,
            },
            imports,
            exports: self.exports,
            rules,
            boundary: None,
        }
    }
}

/// One certificate for `units` of a partition, as in [`number`]. More than `max_rows` rule rows are
/// a [`RowLimit`] error, before any row is decoded.
pub fn lower(
    dag: &Dag,
    first: usize,
    units: &[usize],
    max_rows: Option<usize>,
) -> Result<Certificate> {
    let shared = Tables::of(dag)?;
    let tables = shared.get().ok_or_eyre("the tables were not read")?;
    let (numbering, boundary) = number(dag, first, units, tables)?;
    if let Some(max_rows) = max_rows.filter(|&max| numbering.rules.len() > max) {
        let unit = None;
        return Err(RowLimit { unit, max_rows }.into());
    }
    let batch = Batch {
        dag,
        tables,
        units,
        numbering: &numbering,
    };
    let stores = batch.stores()?;
    let rules = batch.rules(numbering.rules.len(), |i| i, &boundary.slots)?;
    Ok(boundary.certificate(stores, rules))
}

/// One untrusted certificate for `units`, which are registry indices in admission order. They can
/// have gaps, but must lie in one partition, and a unit must come after those that it uses.
///
/// `max_rows` limits the rule rows of each unit as recorded and those of the certificate. The
/// error is then a [`RowLimit`]. [`Oversize`] means that the group needs fewer units.
pub fn assemble(
    registry: &Registry,
    units: &[usize],
    max_rows: Option<usize>,
) -> Result<Certificate> {
    ensure!(!units.is_empty(), "empty registry selection");
    ensure!(
        registry.same_partition(units),
        "cannot assemble across recording partitions"
    );
    for &unit in units {
        let root = registry.roots().get(unit);
        let rows = root.ok_or_eyre("unit outside registry")?.rows;
        if let Some(max_rows) = max_rows.filter(|&max| rows > max as u64) {
            let unit = Some(unit);
            return Err(RowLimit { unit, max_rows }.into());
        }
    }
    let size = registry.partition_size();
    let partition = units[0] / size;
    let dag = &registry.partitions()[partition];
    lower(dag, partition * size, units, max_rows)
}

#[cfg(test)]
mod tests;
