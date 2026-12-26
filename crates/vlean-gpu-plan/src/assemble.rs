//! Lower consecutive registry units to one kernel certificate.
//!
//! The registry stores one derivation per unit and names every row and object by an ID that is
//! shared across its partition. A row that an earlier unit already proved is kept once. The
//! result is untrusted. Fast streaming relies on the verified kernel proof for each batch.
//!
//! Units are first checked in parallel. They are then numbered in order, which gives every
//! distinct object and row its place, and only those are decoded, again in parallel.
pub(crate) mod copy;
mod decode;
mod direct;
mod pool;
mod scan;
mod table;

use crate::source::Source;
use decode::{Decoder, Templates};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
use pool::ordered;
use rustc_hash::{FxHashMap, FxHashSet};
use scan::{Scan, Scanner};
use std::{fmt, ops::Range, thread};
use vlean_cert::{
    width::INTEGER_LIMIT, Certificate, Id, Import, Row, RuleInstance, Slot, SlotRole, Store, Stores,
};
use vlean_circuit::{KernelCircuit, SC};
use vlean_dag::{Dag, Kind, Reader};
use vlean_gpu_witness::kernel::witness::compact::{self, Dimensions, KernelInputs, Programs};

/// Encoded bytes that one unit may read.
const UNIT_LIMIT: u64 = 4 << 30;
/// Each worker has a page cache, and more of them add little.
const WORKERS: usize = 16;
/// Rows decoded at a time.
const CHUNK: usize = 1 << 13;

/// The selection cannot be one certificate, whatever the memory. Fewer units can be.
#[derive(Debug)]
pub struct Oversize;
impl fmt::Display for Oversize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "admission ranks exceed {INTEGER_LIMIT}")
    }
}
impl std::error::Error for Oversize {}

fn shift(rank: u64, base: u64) -> Result<u64> {
    rank.checked_add(base)
        .filter(|&rank| rank < u64::from(INTEGER_LIMIT))
        .ok_or_else(|| Oversize.into())
}

fn workers() -> usize {
    thread::available_parallelism().map_or(1, |n| n.get().min(WORKERS))
}

/// Table entries by ID. The memory is only touched where the batch has entries.
fn dense(count: u64) -> Result<Vec<u32>> {
    ensure!(count < u64::from(u32::MAX), "the partition is too large");
    Ok(vec![0; count as usize])
}

/// The certificate IDs of the partition's objects of one kind.
struct Ids {
    /// One plus the certificate ID, or zero.
    ids: Vec<u32>,
    /// The partition ID of each certificate object.
    objects: Vec<u64>,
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
struct Rank(u32);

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
    fn within(self, base: u64) -> Option<u64> {
        let base = if self.relative() { base } else { 0 };
        self.stored().map(|rank| rank + base)
    }
}

/// Where the rows of one unit start in the certificate.
struct Unit {
    /// By [`Kind`].
    objects: [usize; 6],
    rules: usize,
    /// The unit is admitted above this rank.
    base: u64,
}

/// The distinct objects and rows of the batch, numbered by first use.
struct Numbering {
    /// By [`Kind`].
    ids: [Ids; 6],
    /// The [`Rank`] of each node.
    ranks: Vec<u32>,
    /// The node of each certificate row.
    rules: Vec<u64>,
    units: Vec<Unit>,
    /// The highest rank so far. The next unit is admitted above it.
    base: u64,
}

impl Numbering {
    fn new(dag: &Dag) -> Result<Self> {
        let ids = |kind| Ids::new(dag, kind);
        Ok(Self {
            ids: [
                ids(Kind::Expression)?,
                ids(Kind::Level)?,
                ids(Kind::ExpressionArray)?,
                ids(Kind::LevelArray)?,
                ids(Kind::Slot)?,
                ids(Kind::AxiomSet)?,
            ],
            ranks: dense(dag.nodes())?,
            rules: Vec::new(),
            units: Vec::new(),
            base: 0,
        })
    }

    fn objects(&self, kind: Kind) -> &[u64] {
        &self.ids[kind as usize].objects
    }

    fn get(&self, kind: Kind, object: u64) -> Result<Id> {
        self.ids
            .get(kind as usize)
            .and_then(|ids| ids.get(object))
            .ok_or_else(|| eyre!("unresolved {kind:?} id {object}"))
    }

    /// The rank of a node of the batch.
    fn rank(&self, node: u64) -> Option<Rank> {
        self.ranks.get(node as usize).copied().map(Rank)
    }

    fn add(&mut self, unit: &Scan) -> Result<()> {
        let base = self.base;
        self.units.push(Unit {
            objects: std::array::from_fn(|kind| self.ids[kind].objects.len()),
            rules: self.rules.len(),
            base,
        });
        for (ids, objects) in self.ids.iter_mut().zip(&unit.objects) {
            objects.iter().for_each(|&object| ids.assign(object));
        }
        // Every unit gets its own rank interval. A repeated derivation keeps the rank of its
        // first occurrence, which is lower.
        self.base = shift(unit.last, base)?;
        for (&node, &rank) in unit.nodes.iter().zip(&unit.ranks) {
            let known = &mut self.ranks[node as usize];
            if rank.relative() {
                *known = rank.0;
            } else if *known == 0 {
                *known = Rank::new(rank.stored().map(|rank| rank + base), false).0;
            } else {
                continue;
            }
            self.rules.push(node);
        }
        Ok(())
    }

    /// The position in `units` of the one that first used an item.
    fn unit_of(&self, item: usize, start: impl Fn(&Unit) -> usize) -> usize {
        self.units.partition_point(|unit| start(unit) <= item) - 1
    }
}

/// The declarations of a batch. Units share most of them, and each distinct record is read once.
#[derive(Default)]
struct Boundary {
    slots: Vec<Row<Slot>>,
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
struct Batch<'a> {
    units: Range<usize>,
    numbering: &'a Numbering,
}

impl Batch<'_> {
    /// Decode the items that `start` counts, in chunks.
    fn decode<T: Send>(
        &self,
        readers: &mut [Reader],
        count: usize,
        start: impl Fn(&Unit) -> usize + Sync,
        decode: impl Fn(&mut Decoder<'_>, usize) -> Result<T> + Sync,
    ) -> Result<Vec<T>> {
        let unit = |i| self.numbering.unit_of(i, &start);
        self.decode_in(readers, count, unit, decode)
    }

    /// `unit` is the position of an item's unit, for errors.
    fn decode_in<T: Send>(
        &self,
        readers: &mut [Reader],
        count: usize,
        unit: impl Fn(usize) -> usize + Sync,
        decode: impl Fn(&mut Decoder<'_>, usize) -> Result<T> + Sync,
    ) -> Result<Vec<T>> {
        let numbering = self.numbering;
        let mut out = Vec::with_capacity(count);
        let chunk = |reader: &mut Reader, chunk: usize| -> Result<Vec<T>> {
            reader.set_budget(UNIT_LIMIT);
            let mut decoder = Decoder { reader, numbering };
            (chunk * CHUNK..count.min((chunk + 1) * CHUNK))
                .map(|i| {
                    decode(&mut decoder, i).wrap_err_with(|| context(self.units.start + unit(i)))
                })
                .collect()
        };
        ordered(readers, count.div_ceil(CHUNK), chunk, |rows| {
            out.extend(rows);
            Ok(())
        })?;
        Ok(out)
    }

    fn objects<T: Send>(
        &self,
        readers: &mut [Reader],
        kind: Kind,
        decode: impl Fn(&mut Decoder<'_>, u64) -> Result<T> + Sync,
    ) -> Result<Store<T>> {
        let objects = self.numbering.objects(kind);
        let start = |unit: &Unit| unit.objects[kind as usize];
        let rows = self.decode(readers, objects.len(), start, |decoder, i| {
            Ok(Row {
                seq: i as Id,
                tag: 0,
                node: decode(decoder, objects[i])?,
            })
        })?;
        Ok(Store { providers: 1, rows })
    }
}

fn context(unit: usize) -> String {
    format!("lower registry unit {unit}")
}

/// The distinct objects and rows of `units`, which must lie in one partition of the registry, and
/// their declarations.
fn number(registry: &dyn Source, units: Range<usize>) -> Result<(&Dag, Numbering, Boundary)> {
    ensure!(!units.is_empty(), "empty unit range");
    let size = registry.partition_size();
    ensure!(
        units.start / size == (units.end - 1) / size,
        "units from different registry partitions"
    );
    ensure!(units.end <= registry.units(), "unit outside registry");
    let dag = registry.dag(units.start / size)?;
    let local = (units.start % size) as u64;

    let mut numbering = Numbering::new(dag)?;
    let mut boundary = Boundary::default();
    let mut scanners = (0..workers().min(units.len()))
        .map(|_| Scanner::new(dag))
        .collect::<Result<Vec<_>>>()?;
    let mut reader = dag.reader();
    ordered(
        &mut scanners,
        units.len(),
        |scanner, i| {
            scanner
                .scan(local + i as u64)
                .wrap_err_with(|| context(units.start + i))
        },
        |unit| {
            let base = numbering.base;
            let i = units.start + numbering.units.len();
            numbering
                .add(&unit)
                .and_then(|()| {
                    let mut decoder = Decoder {
                        reader: &mut reader,
                        numbering: &numbering,
                    };
                    boundary.add(&mut decoder, &unit, base)
                })
                .wrap_err_with(|| context(i))
        },
    )?;
    Ok((dag, numbering, boundary))
}

impl Batch<'_> {
    fn stores(&self, readers: &mut [Reader]) -> Result<Stores> {
        let sets = self.numbering.objects(Kind::AxiomSet).len();
        Ok(Stores {
            axiom_sets: self.decode(
                readers,
                sets,
                |unit| unit.objects[Kind::AxiomSet as usize],
                |decoder, i| decoder.axiom_set(i as Id),
            )?,
            levels: self.objects(readers, Kind::Level, |decoder, id| decoder.level(id))?,
            level_arrays: self.objects(readers, Kind::LevelArray, |decoder, id| {
                decoder.level_array(id)
            })?,
            expressions: self.objects(readers, Kind::Expression, |decoder, id| {
                decoder.expression(id)
            })?,
            expression_arrays: self.objects(readers, Kind::ExpressionArray, |decoder, id| {
                decoder.expression_array(id)
            })?,
        })
    }

    /// The rules at the given places of the certificate.
    fn rules(
        &self,
        readers: &mut [Reader],
        count: usize,
        place: impl Fn(usize) -> usize + Sync,
        templates: &Templates,
        slots: &[Row<Slot>],
    ) -> Result<Vec<RuleInstance>> {
        let unit = |i| self.numbering.unit_of(place(i), |unit| unit.rules);
        self.decode_in(readers, count, unit, |decoder, i| {
            let base = self.numbering.units[unit(i)].base;
            decoder.rule(self.numbering.rules[place(i)], base, templates, slots)
        })
    }
}

impl Boundary {
    fn certificate(self, stores: Stores, rules: Vec<RuleInstance>) -> Certificate {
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

/// One certificate for `units`, which must lie in one partition of the registry.
pub(crate) fn assemble(registry: &dyn Source, units: Range<usize>) -> Result<Certificate> {
    let (dag, numbering, boundary) = number(registry, units.clone())?;
    let mut readers: Vec<_> = (0..workers()).map(|_| dag.reader()).collect();
    let batch = Batch {
        units,
        numbering: &numbering,
    };
    let stores = batch.stores(&mut readers)?;
    let rules = batch.rules(
        &mut readers,
        numbering.rules.len(),
        |i| i,
        &Templates::new(dag),
        &boundary.slots,
    )?;
    Ok(boundary.certificate(stores, rules))
}

/// The packed witness of the certificate for `units`, the dimensions of its tables and its number
/// of rules. Only the few rules that the witness reads become certificate rows. `mark` is called with
/// a distinct name after each phase.
pub(crate) fn direct_marked(
    registry: &dyn Source,
    units: Range<usize>,
    circuit: &KernelCircuit,
    programs: &Programs,
    vk: &MultiStarkVerifyingKey<SC>,
    mut mark: impl FnMut(&'static str),
) -> Result<(Dimensions, KernelInputs, u64)> {
    let (dag, numbering, boundary) = number(registry, units.clone())?;
    mark("number");
    let count = numbering.rules.len() as u64;
    let (packed, certificate) = {
        let plans = direct::Plans::new(dag, programs);
        let tables = table::Tables::load(dag, |shape| plans.is_direct(shape))?;
        mark("load");
        let context = direct::Context::new(dag, &tables, &numbering, &boundary.slots)?;
        let (packed, kept) = direct::rules(&context, &plans, &units)?;
        mark("direct_rules");
        let mut readers: Vec<_> = (0..workers()).map(|_| dag.reader()).collect();
        let batch = Batch {
            units,
            numbering: &numbering,
        };
        let stores = batch.stores(&mut readers)?;
        mark("stores");
        let rules = batch.rules(
            &mut readers,
            kept.len(),
            |i| kept[i],
            &Templates::new(dag),
            &boundary.slots,
        )?;
        mark("other_rules");
        (packed, boundary.certificate(stores, rules))
    };
    drop(numbering);
    mark("release");
    let (dimensions, inputs) =
        compact::measure_direct(circuit, programs, certificate, packed, vk, mark)?;
    Ok((dimensions, inputs, count))
}

#[cfg(test)]
mod tests;
