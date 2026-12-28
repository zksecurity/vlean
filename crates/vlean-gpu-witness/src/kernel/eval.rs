//! Row values of a `Spec` and of a selector group, from the column descriptions of the circuit.
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use rustc_hash::FxHashMap;
use vlean_circuit::air::{Bus, Cell, Column, Group, Spec, E};
use vlean_hash::F;

/// A column or table name, as its 64-bit FNV-1a hash. Composite names such as `chain.3` extend
/// the hash of their prefix, so no row write allocates or formats a string.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Key(u64);

impl Key {
    #[inline]
    pub fn then(self, suffix: &str) -> Self {
        Self(suffix.bytes().fold(self.0, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
        }))
    }

    /// Append `i` in decimal.
    #[inline]
    pub fn index(self, i: usize) -> Self {
        let prefix = if i < 10 { self } else { self.index(i / 10) };
        let digit = [b'0' + (i % 10) as u8];
        prefix.then(std::str::from_utf8(&digit).unwrap())
    }
}

impl From<&str> for Key {
    #[inline]
    fn from(name: &str) -> Self {
        Self(0xcbf2_9ce4_8422_2325).then(name)
    }
}

impl From<&String> for Key {
    fn from(name: &String) -> Self {
        name.as_str().into()
    }
}

pub type Entry = (Key, F);

/// The named values of one row, in insertion order. The last value of a repeated name holds.
#[derive(Clone, Debug, Default)]
pub struct Inputs(Vec<Entry>);

impl Inputs {
    pub fn with_capacity(capacity: usize) -> Self {
        Self(Vec::with_capacity(capacity))
    }

    #[inline]
    pub fn insert(&mut self, key: impl Into<Key>, value: F) {
        self.0.push((key.into(), value));
    }
}

impl std::ops::Deref for Inputs {
    type Target = [Entry];

    fn deref(&self) -> &[Entry] {
        &self.0
    }
}

pub fn input(row: &[Entry], key: impl Into<Key>) -> Option<F> {
    let key = key.into();
    row.iter().rev().find(|(k, _)| *k == key).map(|(_, v)| *v)
}

/// The rows of one table, stored contiguously.
#[derive(Clone, Debug, Default)]
pub struct Rows {
    entries: Vec<Entry>,
    ends: Vec<usize>,
}

impl Rows {
    pub fn push(&mut self, row: &[Entry]) {
        self.entries.extend_from_slice(row);
        self.ends.push(self.entries.len());
    }

    /// Append the rows of `other`.
    pub fn append(&mut self, other: Self) {
        if self.is_empty() {
            *self = other;
            return;
        }
        let start = self.entries.len();
        self.entries.extend(other.entries);
        self.ends.extend(other.ends.iter().map(|end| start + end));
    }

    pub fn len(&self) -> usize {
        self.ends.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Row `i`, or the empty row past the end.
    pub fn get(&self, i: usize) -> &[Entry] {
        let Some(&end) = self.ends.get(i) else {
            return &[];
        };
        let start = i.checked_sub(1).map_or(0, |i| self.ends[i]);
        &self.entries[start..end]
    }
}

/// Provider messages by bus and identifier, stored contiguously for each bus.
#[derive(Clone, Debug, Default)]
pub struct Records {
    pub(super) buses: Vec<BusRecords>,
}

/// The records of one bus. Certificate identifiers are dense after normalization. A larger one,
/// which only a malformed certificate has, goes to the map instead of growing the array.
#[derive(Clone, Debug, Default)]
pub(super) struct BusRecords {
    pub values: Vec<F>,
    /// One more than the position of the record's first value, by identifier. Zero for none.
    pub dense: Vec<u32>,
    pub sparse: FxHashMap<u32, u32>,
    /// Values in the shortest record. A literal expression appends its hash to the common fields.
    pub width: usize,
}

pub(super) const MAX_DENSE: usize = 1 << 26;

impl BusRecords {
    /// Records of the same width, given as identifiers and all their values.
    pub fn from_parts(parts: &[(Vec<u32>, Vec<F>)]) -> Self {
        let count: usize = parts.iter().map(|(ids, _)| ids.len()).sum();
        let values: Vec<_> = parts.iter().map(|(_, values)| &values[..]).collect();
        let values = concatenate(&values);
        assert!(
            values.len() < u32::MAX as usize,
            "record values exceed 32 bits"
        );
        let width = values.len() / count.max(1);
        let ids = || parts.iter().flat_map(|(ids, _)| ids).copied();
        let dense = ids().filter(|&id| (id as usize) < MAX_DENSE).max();
        let mut dense = vec![0; dense.map_or(0, |last| last as usize + 1)];
        let mut sparse = FxHashMap::default();
        for (i, id) in ids().enumerate() {
            let at = (i * width + 1) as u32;
            match dense.get_mut(id as usize) {
                Some(place) => *place = at,
                None => {
                    sparse.insert(id, at);
                }
            }
        }
        Self {
            values,
            dense,
            sparse,
            width,
        }
    }
}

/// Copy slices one after the other into new memory.
pub(super) fn concatenate<T: Copy + Default + Send + Sync>(parts: &[&[T]]) -> Vec<T> {
    const PIECE: usize = 1 << 18;
    let mut out = vec![T::default(); parts.iter().map(|part| part.len()).sum()];
    let mut rest = &mut out[..];
    let mut jobs = Vec::new();
    for part in parts {
        let (own, tail) = rest.split_at_mut(part.len());
        rest = tail;
        jobs.extend(own.chunks_mut(PIECE).zip(part.chunks(PIECE)));
    }
    jobs.into_par_iter()
        .for_each(|(to, from)| to.copy_from_slice(from));
    out
}

impl Records {
    pub fn insert(&mut self, (bus, id): (Bus, F), fields: impl IntoIterator<Item = F>) {
        let bus = usize::from(bus.index());
        if self.buses.len() <= bus {
            self.buses.resize_with(bus + 1, BusRecords::default);
        }
        let records = &mut self.buses[bus];
        let start = records.values.len();
        records.values.extend(fields);
        let width = records.values.len() - start;
        let start = u32::try_from(start + 1).expect("record values exceed 32 bits");
        records.width = if start == 1 {
            width
        } else {
            records.width.min(width)
        };
        let id = id.as_canonical_u32();
        if id as usize >= MAX_DENSE {
            records.sparse.insert(id, start);
            return;
        }
        if records.dense.len() <= id as usize {
            records.dense.resize(id as usize + 1, 0);
        }
        records.dense[id as usize] = start;
    }

    /// The fields that every record of the bus has.
    pub fn get(&self, (bus, id): &(Bus, F)) -> Option<&[F]> {
        let records = self.buses.get(usize::from(bus.index()))?;
        let id = id.as_canonical_u32();
        let start = match records.dense.get(id as usize) {
            Some(0) => return None,
            Some(start) => start,
            None => records.sparse.get(&id)?,
        };
        let start = *start as usize - 1;
        Some(&records.values[start..start + records.width])
    }

    /// All records of a bus.
    pub(super) fn set(&mut self, bus: u16, records: BusRecords) {
        let bus = usize::from(bus);
        if self.buses.len() <= bus {
            self.buses.resize_with(bus + 1, BusRecords::default);
        }
        self.buses[bus] = records;
    }

    /// Add the records of `other`, which has no bus in common.
    pub fn merge(&mut self, other: Self) {
        for (bus, records) in other.buses.into_iter().enumerate() {
            if records.values.is_empty() {
                continue;
            }
            if self.buses.len() <= bus {
                self.buses.resize_with(bus + 1, BusRecords::default);
            }
            assert!(self.buses[bus].values.is_empty(), "bus {bus} has two parts");
            self.buses[bus] = records;
        }
    }
}

/// The position of each input column of a `Spec`.
pub type InputColumns = FxHashMap<Key, usize>;

// Variable-multiplicity provider gates in K read only the current row.
fn enabled_on(gate: &E, row: &[F]) -> bool {
    gate.eval(|cell| match cell {
        Cell::Local(i) => row[i],
        _ => unreachable!("provider enable flag must be row-local"),
    }) == F::ONE
}

pub trait SpecWitness {
    fn input_columns(&self) -> InputColumns;

    fn witness(
        &self,
        columns: &InputColumns,
        input: &[Entry],
        next_input: &[Entry],
        records: &Records,
        public: &[F],
        last: bool,
    ) -> Vec<F>;

    #[allow(clippy::too_many_arguments)]
    fn witness_into(
        &self,
        columns: &InputColumns,
        input: &[Entry],
        next_input: &[Entry],
        records: &Records,
        public: &[F],
        last: bool,
        values: &mut [F],
    );

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool;
}

impl SpecWitness for Spec {
    fn input_columns(&self) -> InputColumns {
        let mut positions = InputColumns::default();
        for (i, column) in self.columns().iter().enumerate() {
            if let Column::Input(name) = column {
                let previous = positions.insert(name.into(), i);
                assert!(previous.is_none(), "input column key collision: {name}");
            }
        }
        positions
    }

    fn witness(
        &self,
        columns: &InputColumns,
        input: &[Entry],
        next_input: &[Entry],
        records: &Records,
        public: &[F],
        last: bool,
    ) -> Vec<F> {
        let mut values = F::zero_vec(self.width());
        self.witness_into(
            columns,
            input,
            next_input,
            records,
            public,
            last,
            &mut values,
        );
        values
    }

    fn witness_into(
        &self,
        columns: &InputColumns,
        input: &[Entry],
        next_input: &[Entry],
        records: &Records,
        public: &[F],
        last: bool,
        values: &mut [F],
    ) {
        values.fill(F::ZERO);
        for (key, value) in input {
            if let Some(&i) = columns.get(key) {
                values[i] = *value;
            }
        }
        let columns = self.columns();
        debug_assert_eq!(values.len(), columns.len());
        let mut last_hash = None;
        // The columns of one record are usually adjacent.
        let mut last_record = None;
        for (index, col) in columns.iter().enumerate() {
            let eval = |e: &E| {
                e.eval(|cell| match cell {
                    Cell::Local(i) => values[..index][i],
                    Cell::Public(i) => public[i],
                    Cell::Next(i) => {
                        if let Column::Input(name) = &columns[i] {
                            self::input(next_input, name).unwrap_or(F::ZERO)
                        } else {
                            panic!("next-row witness expression must refer to an input column")
                        }
                    }
                })
            };
            let value = match col {
                Column::Input(_) => continue,
                Column::Record(bus, id, i) => {
                    let key = (*bus, eval(id));
                    let fields = match last_record {
                        Some((last, fields)) if last == key => fields,
                        _ => records.get(&key),
                    };
                    last_record = Some((key, fields));
                    fields.map_or(F::ZERO, |fields| fields[*i])
                }
                Column::Product(x, y) => eval(x) * eval(y),
                Column::Zero(x) => F::from_bool(eval(x) == F::ZERO),
                Column::Inverse(x) => eval(x).try_inverse().unwrap_or(F::ZERO),
                Column::Bit(x, i) => F::from_u32((eval(x).as_canonical_u32() >> i) & 1),
                Column::Low(x) => F::from_u32(eval(x).as_canonical_u32() & 0xffff),
                Column::High(x) => F::from_u32(eval(x).as_canonical_u32() >> 16),
                Column::Smaller(x, y) => {
                    F::from_bool(eval(x).as_canonical_u32() < eval(y).as_canonical_u32())
                }
                Column::NextRow(x) => {
                    if last {
                        F::ZERO
                    } else {
                        eval(x)
                    }
                }
                Column::Compress(inputs, i) => {
                    let (left, right) = inputs.as_ref();
                    if *i == 0 {
                        last_hash = Some(vlean_hash::compress(
                            &std::array::from_fn(|i| eval(&left[i])),
                            &std::array::from_fn(|i| eval(&right[i])),
                        ));
                    }
                    last_hash.unwrap()[*i]
                }
                Column::Mult => F::ZERO,
            };
            values[index] = value;
        }
    }

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool {
        row[0] == F::ONE && enabled_on(self.provider_gate(k).unwrap(), row)
    }
}

pub trait GroupWitness {
    /// The group row of a member row: the member's values in their group columns, followed by
    /// the member's auxiliary products.
    fn place(&self, member: usize, values: &[F]) -> Vec<F>;

    /// Place a member into a zero-initialized group row.
    fn place_into(&self, member: usize, values: &[F], row: &mut [F]);

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool;
}

impl GroupWitness for Group {
    fn place(&self, member: usize, values: &[F]) -> Vec<F> {
        let mut row = F::zero_vec(self.width());
        self.place_into(member, values, &mut row);
        row
    }

    fn place_into(&self, member: usize, values: &[F], row: &mut [F]) {
        let columns = self.member_columns(member);
        assert_eq!(values.len(), columns.len());
        for (&column, &value) in columns.iter().zip(values) {
            row[column] = value;
        }
        let base = self.aux_base();
        for (j, (left, right)) in self.member_products(member).iter().enumerate() {
            let get = |e: &E| {
                e.eval(|cell| match cell {
                    Cell::Local(k) => row[k],
                    _ => unreachable!(),
                })
            };
            row[base + j] = get(left) * get(right);
        }
    }

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool {
        row[self.interaction_member(k)] == F::ONE && enabled_on(self.provider_gate(k).unwrap(), row)
    }
}
