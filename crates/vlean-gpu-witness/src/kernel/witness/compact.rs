//! Kernel tables as packed input columns and records, for a device that expands them.
//!
//! The circuit describes every other column as a function of its row, the next row's inputs and
//! the records. The verifying key describes the lookups of a row. [`Programs`] lowers both to flat
//! arrays once per circuit, and [`build`] packs one certificate. [`KernelInputs::expand`] and
//! [`KernelInputs::assign`] do the device computation on the host.
mod direct;
mod expressions;
mod lookups;
mod requests;

use std::{cell::RefCell, mem::size_of_val, ops::Range};

use super::*;
use crate::kernel::eval::concatenate;
pub(super) use direct::Placed;
pub use direct::{check_same, measure_direct, DirectRows, DirectRule};
pub use expressions::split_rows;
pub use lookups::{Lookup, Provider};
use p3_field::Field as _;
use vlean_circuit::air::{Cell, Column, E};

/// One summand of a [`Linear`]. Device code reads this layout and the three below.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Term {
    /// A column of the table, unless a tag bit says otherwise.
    pub cell: u32,
    pub coefficient: F,
}

impl Term {
    /// The cell belongs to the next row. It is an input position in a [`Step`] and a column in a
    /// [`Lookup`] or [`Provider`].
    pub const NEXT: u32 = 1 << 31;
    /// The cell is a public value of the table.
    pub const PUBLIC: u32 = 1 << 30;
}

/// `offset` plus the terms in `start..start + len`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Linear {
    pub offset: F,
    pub start: u32,
    pub len: u32,
}

#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// Input position `a`.
    Input,
    /// Field `c` of record `a` on bus `b`.
    Record,
    /// Field `c` of the record that the last `Record` step looked up.
    SameRecord,
    Product,
    Zero,
    Inverse,
    /// Bit `c` of `a`.
    Bit,
    Low,
    High,
    Smaller,
    /// `a`, or zero on the last row.
    NextRow,
    /// Limb zero of the compression of the 16 linears from `a`.
    Compress,
    /// Limb `c` of the last compression.
    Digest,
    /// A multiplicity, assigned later.
    Mult,
}

/// Fill `column` of one row. `a` and `b` index [`Programs::linears`] unless the code says
/// otherwise.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub code: Code,
    pub column: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

/// The rows of one table that run the same program.
#[repr(C)]
#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct Span {
    pub first_step: u32,
    pub steps: u32,
    pub first_row: u32,
    pub rows: u32,
    /// Rows with inputs. The others read zeros.
    pub live: u32,
    /// Input columns per row.
    pub inputs: u32,
    /// The first input in [`KernelInputs::inputs`], which holds them row by row.
    pub first_input: u64,
    /// The first public value of the table in [`KernelInputs::public`].
    pub public: u32,
    /// In [`Programs::members`].
    pub member: u32,
}

/// Where the records of one bus are in [`KernelInputs::index`].
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct BusIndex {
    /// One position per identifier below `dense`.
    pub start: u32,
    pub dense: u32,
    /// Then `sparse` larger identifiers in increasing order, and their positions.
    pub sparse: u32,
    /// The first value of the bus in [`KernelInputs::records`].
    pub first_value: u32,
}

/// One rule, alone in its table or a member of a group.
pub struct Member {
    name: Key,
    inputs: FxHashMap<Key, u32>,
    steps: Range<usize>,
    /// Its part of [`Programs::lookups`]. The other lookups of a group count zero on its rows.
    pub lookups: Range<usize>,
    /// Its part of [`Programs::providers`].
    pub providers: Range<usize>,
}

struct TableProgram {
    width: usize,
    group: bool,
    members: Range<usize>,
}

/// The witness columns and lookups of every table of the circuit.
#[derive(Default)]
pub struct Programs {
    pub steps: Vec<Step>,
    pub linears: Vec<Linear>,
    pub terms: Vec<Term>,
    pub lookups: Vec<Lookup>,
    /// In interaction order within a member.
    pub providers: Vec<Provider>,
    pub members: Vec<Member>,
    /// Bus and least record width of every `Record` step.
    records: BTreeMap<usize, usize>,
    /// In circuit order. The AIR index is two larger.
    tables: Vec<TableProgram>,
}

impl Programs {
    pub fn new(circuit: &KernelCircuit, vk: &MultiStarkVerifyingKey<SC>) -> Result<Self> {
        let mut programs = Self::default();
        for (i, table) in circuit.tables().iter().enumerate() {
            let first = programs.members.len();
            let (width, group) = match table {
                Table::Single(spec) => {
                    let columns: Vec<_> = (0..spec.width()).collect();
                    let member = programs.member(spec, &columns, &[], spec.width());
                    programs.members.push(member);
                    (spec.width(), false)
                }
                Table::Group(group) => {
                    for (i, spec) in group.members().iter().enumerate() {
                        let member = programs.member(
                            spec,
                            group.member_columns(i),
                            group.member_products(i),
                            group.aux_base(),
                        );
                        programs.members.push(member);
                    }
                    (group.width(), true)
                }
            };
            programs
                .interactions(table, first, &vk.inner.per_air[i + 2].symbolic_constraints)
                .wrap_err_with(|| format!("lookups of table {}", table.name()))?;
            programs.tables.push(TableProgram {
                width,
                group,
                members: first..programs.members.len(),
            });
        }
        programs.balance()?;
        Ok(programs)
    }

    fn member(
        &mut self,
        spec: &Spec,
        columns: &[usize],
        products: &[(E, E)],
        aux_base: usize,
    ) -> Member {
        assert_eq!(columns.len(), spec.width());
        let distinct: BTreeSet<_> = columns.iter().collect();
        assert_eq!(
            distinct.len(),
            columns.len(),
            "{} shares a column",
            spec.name
        );
        let mut inputs = FxHashMap::default();
        // The input position of each column that has one.
        let positions: Vec<_> = spec
            .columns()
            .iter()
            .map(|column| {
                let Column::Input(name) = column else {
                    return None;
                };
                let position = inputs.len() as u32;
                let previous = inputs.insert(Key::from(name), position);
                assert!(previous.is_none(), "input column key collision: {name}");
                Some(position)
            })
            .collect();
        let start = self.steps.len();
        let mut last_record = None;
        for (i, column) in spec.columns().iter().enumerate() {
            // A column reads the ones before it. The next row is read from its inputs.
            let mut lower = |e: &E| {
                self.linear(e, |cell| match cell {
                    Cell::Local(k) => {
                        assert!(k < i, "{} column {i} reads column {k}", spec.name);
                        columns[k] as u32
                    }
                    Cell::Next(k) => {
                        Term::NEXT
                            | positions[k].expect("a next-row expression reads an input column")
                    }
                    Cell::Public(k) => Term::PUBLIC | k as u32,
                })
            };
            let (code, a, b, c) = match column {
                Column::Input(_) => (Code::Input, positions[i].unwrap(), 0, 0),
                Column::Record(bus, id, field) => {
                    let id = lower(id);
                    let bus = usize::from(bus.index());
                    let width = self.records.entry(bus).or_default();
                    *width = (*width).max(field + 1);
                    let expression = self.expression(id);
                    let same =
                        last_record.replace((bus, expression.clone())) == Some((bus, expression));
                    let code = if same { Code::SameRecord } else { Code::Record };
                    (code, id, bus as u32, *field as u32)
                }
                Column::Product(x, y) => (Code::Product, lower(x), lower(y), 0),
                Column::Zero(x) => (Code::Zero, lower(x), 0, 0),
                Column::Inverse(x) => (Code::Inverse, lower(x), 0, 0),
                Column::Bit(x, bit) => (Code::Bit, lower(x), 0, u32::from(*bit)),
                Column::Low(x) => (Code::Low, lower(x), 0, 0),
                Column::High(x) => (Code::High, lower(x), 0, 0),
                Column::Smaller(x, y) => (Code::Smaller, lower(x), lower(y), 0),
                Column::NextRow(x) => (Code::NextRow, lower(x), 0, 0),
                Column::Compress(sides, 0) => {
                    let first = lower(&sides.0[0]);
                    sides.0[1..].iter().chain(&sides.1).for_each(|e| {
                        lower(e);
                    });
                    (Code::Compress, first, 0, 0)
                }
                Column::Compress(_, limb) => (Code::Digest, 0, 0, *limb as u32),
                Column::Mult => (Code::Mult, 0, 0, 0),
            };
            self.push(code, columns[i], a, b, c);
        }
        for (j, (left, right)) in products.iter().enumerate() {
            let mut lower = |e: &E| {
                self.linear(e, |cell| match cell {
                    Cell::Local(k) => k as u32,
                    _ => unreachable!("group products are row-local"),
                })
            };
            let (a, b) = (lower(left), lower(right));
            self.push(Code::Product, aux_base + j, a, b, 0);
        }
        Member {
            name: Key::from(&spec.name),
            inputs,
            steps: start..self.steps.len(),
            lookups: 0..0,
            providers: 0..0,
        }
    }

    fn push(&mut self, code: Code, column: usize, a: u32, b: u32, c: u32) {
        self.steps.push(Step {
            code,
            column: column as u32,
            a,
            b,
            c,
        });
    }

    /// Append the linear form of `e`, with its cells renamed.
    fn linear(&mut self, e: &E, rename: impl Fn(Cell) -> u32) -> u32 {
        // The terms are private, but an evaluation reads every cell.
        let cells = RefCell::new(BTreeSet::new());
        let offset = e.eval(|cell| {
            cells.borrow_mut().insert(cell);
            F::ZERO
        });
        let start = self.terms.len();
        for cell in cells.into_inner() {
            let coefficient = e.eval(|c| F::from_bool(c == cell)) - offset;
            if coefficient != F::ZERO {
                self.terms.push(Term {
                    cell: rename(cell),
                    coefficient,
                });
            }
        }
        self.linears.push(Linear {
            offset,
            start: start as u32,
            len: (self.terms.len() - start) as u32,
        });
        (self.linears.len() - 1) as u32
    }

    /// The linear form `id` as a comparable value.
    fn expression(&self, id: u32) -> (F, Vec<(u32, F)>) {
        let linear = self.linears[id as usize];
        let terms = &self.terms[linear.start as usize..][..linear.len as usize];
        let terms = terms.iter().map(|t| (t.cell, t.coefficient)).collect();
        (linear.offset, terms)
    }
}

/// One active table.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct TableInputs {
    pub air: usize,
    pub height: usize,
    pub width: usize,
    pub public_values: Vec<F>,
    /// In [`KernelInputs::spans`]. Rows and columns outside them are zero.
    pub spans: Range<usize>,
}

/// The ordinary tables of one certificate, without range and Poseidon2.
#[derive(Clone, Debug, Default)]
pub struct KernelInputs {
    /// In AIR order.
    pub tables: Vec<TableInputs>,
    pub spans: Vec<Span>,
    pub inputs: Vec<F>,
    pub public: Vec<F>,
    /// By bus number.
    pub buses: Vec<BusIndex>,
    /// Record positions within the values of the bus, plus one. Zero for no record.
    pub index: Vec<u32>,
    pub records: Vec<F>,
    /// What the import and export commitments open to, for the host. `None` if one of them commits
    /// to a judgment.
    pub declarations: Option<Declarations>,
}

/// Upper bounds on the messages of each kind.
#[derive(Default)]
pub struct LookupBounds {
    pub provided: u64,
    pub balanced: u64,
    pub lookups: u64,
}

impl LookupBounds {
    /// Each request adds a value below 2^31 to a 64-bit accumulator.
    pub const LIMIT: u64 = 1 << 33;

    /// A table is at most half full and uses a mask for indexing.
    pub fn slots(entries: u64) -> Result<usize> {
        usize::try_from(entries.max(1))?
            .checked_mul(2)
            .and_then(usize::checked_next_power_of_two)
            .ok_or_else(|| eyre!("lookup table exceeds addressable memory"))
    }

    pub fn new<'a>(programs: &Programs, spans: impl IntoIterator<Item = &'a Span>) -> Result<Self> {
        let mut bounds = Self::default();
        for span in spans {
            ensure!(span.live <= span.rows, "a span has more inputs than rows");
            let member = &programs.members[span.member as usize];
            let requests = &programs.lookups[member.lookups.clone()];
            let rows = u64::from(span.rows);
            // The selector of a provider is the input column `valid`, which is zero on padding.
            // Padding can still have lookups.
            bounds.provided += u64::from(span.live) * member.providers.len() as u64;
            bounds.balanced += rows * requests.iter().filter(|l| l.balanced != 0).count() as u64;
            bounds.lookups += rows * requests.len() as u64;
        }
        Ok(bounds)
    }
}

impl KernelInputs {
    /// Temporary bytes in addition to the padded matrices. Expansion holds
    /// the records and packed columns. The later assignment pass replaces
    /// those buffers with four u64 arrays for each lookup table. The public
    /// values live across both passes. The planner already charges the full
    /// Poseidon matrix, which covers its smaller request buffer during assignment.
    pub fn scratch_bytes(&self, bounds: &LookupBounds) -> Result<u64> {
        let packed = size_of_val(self.inputs.as_slice())
            + size_of_val(self.buses.as_slice())
            + size_of_val(self.index.as_slice())
            + size_of_val(self.records.as_slice());
        let slots = LookupBounds::slots(bounds.provided)? as u64
            + LookupBounds::slots(bounds.balanced)? as u64;
        let temporary = (packed as u64).max(slots * 4 * size_of::<u64>() as u64);
        Ok(size_of_val(self.public.as_slice()) as u64 + temporary)
    }
}

/// Prepare and pack a certificate. No table is expanded on the host.
pub fn build(
    circuit: &KernelCircuit,
    programs: &Programs,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
    mark: impl FnMut(&'static str),
) -> Result<KernelInputs> {
    let direct = DirectRows::default();
    Ok(prepare_inputs(circuit, programs, certificate, direct, vk, false, mark)?.0)
}

/// AIR index, height and width of each table.
pub type Dimensions = Vec<(usize, usize, usize)>;

/// As [`build`], with the dimensions of every table in the proof, Poseidon2 included.
pub fn measure(
    circuit: &KernelCircuit,
    programs: &Programs,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
) -> Result<(Dimensions, KernelInputs)> {
    let direct = DirectRows::default();
    measure_direct(circuit, programs, certificate, direct, vk, |_| ())
}

/// The packed tables and the distinct inputs of all compressions if `hashes` is set.
fn prepare_inputs(
    circuit: &KernelCircuit,
    programs: &Programs,
    certificate: Certificate,
    direct: DirectRows,
    vk: &MultiStarkVerifyingKey<SC>,
    hashes: bool,
    mut mark: impl FnMut(&'static str),
) -> Result<(KernelInputs, requests::Hashed)> {
    super::super::check_certificate(&certificate)?;
    ensure!(
        vk.inner.per_air.len() == programs.tables.len() + 3,
        "the programs belong to another circuit"
    );
    mark("validate");
    let placed = programs.place(&direct)?;
    let mut inputs = direct.inputs;
    let expressions =
        |cert: &Certificate, hashes: &Hashes<'_>| programs.expressions(cert, hashes, &mut inputs);
    let (mut cert, mut witness) = prepare(certificate, expressions, &mut mark)?;
    mark("release_hashes");
    if hashes {
        // No later step reads the rules. The planner copies them on all threads. A decoded
        // certificate comes from one thread, and parallel frees would contend for its heap.
        let rules = std::mem::take(&mut cert.rules).into_par_iter();
        rules.with_min_len(super::super::RULE_CHUNK).for_each(drop);
    }
    witness.direct.extend(placed);
    let mut packed = KernelInputs {
        inputs,
        ..KernelInputs::default()
    };
    packed.append(circuit, programs, &witness, |_| true)?;
    pack_records(programs, std::mem::take(&mut witness.records), &mut packed)?;
    mark("pack");
    let hashed = packed.generate(circuit, programs, &cert, &mut witness, hashes)?;
    mark("generated_tables");
    packed.declarations = witness.declarations.take();
    Ok((packed, hashed))
}

fn pack_records(programs: &Programs, records: Records, packed: &mut KernelInputs) -> Result<()> {
    let size = programs.records.keys().last().map_or(0, |bus| bus + 1);
    packed.buses = vec![BusIndex::default(); size];
    let mut parts = Vec::new();
    let (mut index_len, mut values_len) = (0, 0);
    for (&bus, &width) in &programs.records {
        let Some(from) = records.buses.get(bus) else {
            continue;
        };
        if from.values.is_empty() {
            continue;
        }
        ensure!(
            width <= from.width,
            "a record of bus {bus} has {} fields, expected {width}",
            from.width
        );
        let mut sparse: Vec<_> = from.sparse.iter().map(|(&id, &at)| (id, at)).collect();
        sparse.sort_unstable();
        packed.buses[bus] = BusIndex {
            start: u32::try_from(index_len)?,
            dense: from.dense.len() as u32,
            sparse: sparse.len() as u32,
            first_value: u32::try_from(values_len)?,
        };
        index_len += from.dense.len() + 2 * sparse.len();
        values_len += from.values.len();
        let (ids, at): (Vec<_>, Vec<_>) = sparse.into_iter().unzip();
        parts.push((from, ids, at));
    }
    let values: Vec<&[F]> = parts.iter().map(|(bus, ..)| &bus.values[..]).collect();
    let index: Vec<&[u32]> = parts
        .iter()
        .flat_map(|(bus, ids, at)| [&bus.dense[..], ids, at])
        .collect();
    packed.records = concatenate(&values);
    packed.index = concatenate(&index);
    // The loop checks where each bus starts, not where the last one ends.
    ensure!(
        packed.records.len() <= u32::MAX as usize,
        "the records have {} values, more than a 32-bit position can address",
        packed.records.len()
    );
    Ok(())
}

impl KernelInputs {
    /// Append the selected tables that have rows.
    fn append(
        &mut self,
        circuit: &KernelCircuit,
        programs: &Programs,
        witness: &Witness,
        select: impl Fn(&str) -> bool,
    ) -> Result<()> {
        let mut members = Vec::new();
        let first_cell = self.inputs.len();
        let mut cells = first_cell;
        for (i, (table, program)) in circuit.tables().iter().zip(&programs.tables).enumerate() {
            let height = Some(table.name()).filter(|name| select(name));
            let Some(height) = height.and_then(|_| witness.padded_height(table)) else {
                continue;
            };
            let height32 = u32::try_from(height)?;
            let public_values = match table {
                Table::Single(spec) => witness.public.get(&spec.name).cloned().unwrap_or_default(),
                Table::Group(_) => vec![],
            };
            let first_span = self.spans.len();
            let mut first_row = 0;
            for index in program.members.clone() {
                let member = &programs.members[index];
                let rows = witness.rows.get(&member.name);
                let direct = witness.direct.get(&member.name);
                let (live, first_input) = match (rows, direct) {
                    (Some(rows), None) => (rows.len(), cells),
                    (None, Some(direct)) => (direct.rows, direct.first_input),
                    (None, None) => continue,
                    (Some(_), Some(_)) => bail!("a rule has direct and indirect rows"),
                };
                if program.group && live == 0 {
                    continue;
                }
                let live = live as u32;
                self.spans.push(Span {
                    first_step: member.steps.start as u32,
                    steps: member.steps.len() as u32,
                    first_row,
                    rows: if program.group { live } else { height32 },
                    live,
                    inputs: member.inputs.len() as u32,
                    first_input: first_input as u64,
                    public: self.public.len() as u32,
                    member: index as u32,
                });
                first_row += live;
                if let Some(rows) = rows {
                    cells += rows.len() * member.inputs.len();
                    members.push((member, rows));
                }
            }
            self.public.extend(&public_values);
            self.tables.push(TableInputs {
                air: i + 2,
                height,
                width: program.width,
                public_values,
                spans: first_span..self.spans.len(),
            });
        }
        if first_cell == 0 {
            self.inputs = F::zero_vec(cells);
        } else {
            self.inputs.resize(cells, F::ZERO);
        }
        let mut rest = &mut self.inputs[first_cell..];
        for (member, rows) in members {
            let width = member.inputs.len();
            let (span, tail) = rest.split_at_mut(rows.len() * width);
            rest = tail;
            if width == 0 {
                continue;
            }
            span.par_chunks_exact_mut(width)
                .enumerate()
                .with_min_len(256)
                .for_each_init(
                    Vec::new,
                    |positions: &mut Vec<(Key, Option<u32>)>, (i, out)| {
                        // Rows of one table usually name the same columns in the same order.
                        for (j, &(key, value)) in rows.get(i).iter().enumerate() {
                            if positions.get(j).is_none_or(|(known, _)| *known != key) {
                                positions.truncate(j);
                                positions.push((key, member.inputs.get(&key).copied()));
                            }
                            if let Some(position) = positions[j].1 {
                                out[position as usize] = value;
                            }
                        }
                    },
                );
        }
        self.tables.sort_unstable_by_key(|table| table.air);
        Ok(())
    }

    /// `(air, height, width)` of every table in the proof, in AIR order, when the Poseidon2 table
    /// has `poseidon_rows` rows before padding.
    pub fn dimensions(&self, vk: &MultiStarkVerifyingKey<SC>, poseidon_rows: usize) -> Dimensions {
        let width = |air: usize| vk.inner.per_air[air].params.width.common_main;
        let poseidon = vk.inner.per_air.len() - 1;
        RANGES
            .iter()
            .map(|&(air, bits)| (air, 1 << bits, width(air)))
            .chain(self.tables.iter().map(|t| (t.air, t.height, t.width)))
            .chain((poseidon_rows != 0).then(|| (poseidon, height(poseidon_rows), width(poseidon))))
            .collect()
    }

    /// The record `id` of `bus`, as its position in `records`.
    fn record(&self, bus: usize, id: u32) -> Option<usize> {
        let bus = self.buses[bus];
        let index = &self.index[bus.start as usize..];
        let (dense, rest) = index.split_at(bus.dense as usize);
        let at = match dense.get(id as usize) {
            Some(&at) => at,
            None => {
                let (ids, at) = rest.split_at(bus.sparse as usize);
                at[ids.binary_search(&id).ok()?]
            }
        };
        Some(bus.first_value as usize + (at as usize).checked_sub(1)?)
    }

    /// The device computation on the host, in the row-major layout of the CPU witness. For tests.
    pub fn expand(&self, programs: &Programs) -> Vec<(usize, Trace)> {
        self.tables
            .iter()
            .map(|table| {
                let mut values = F::zero_vec(table.height * table.width);
                for span in &self.spans[table.spans.clone()] {
                    let first = span.first_row as usize * table.width;
                    values[first..][..span.rows as usize * table.width]
                        .chunks_exact_mut(table.width)
                        .enumerate()
                        .for_each(|(i, row)| self.expand_row(programs, span, i, row));
                }
                let trace = Trace {
                    matrix: RowMajorMatrix::new(values, table.width),
                    public_values: table.public_values.clone(),
                };
                (table.air, trace)
            })
            .collect()
    }

    fn expand_row(&self, programs: &Programs, span: &Span, i: usize, row: &mut [F]) {
        let steps = &programs.steps[span.first_step as usize..][..span.steps as usize];
        self.run(programs, steps, span, i, row);
    }

    /// Run `steps` on row `i` of the span.
    fn run<'a>(
        &self,
        programs: &Programs,
        steps: impl IntoIterator<Item = &'a Step>,
        span: &Span,
        i: usize,
        row: &mut [F],
    ) {
        let input = |i: usize, position: u32| {
            if i < span.live as usize {
                let row = span.first_input as usize + i * span.inputs as usize;
                self.inputs[row + position as usize]
            } else {
                F::ZERO
            }
        };
        let mut record = None;
        let mut digest = [F::ZERO; 8];
        for step in steps {
            let eval = |id: u32| {
                let linear = programs.linears[id as usize];
                programs.terms[linear.start as usize..][..linear.len as usize]
                    .iter()
                    .fold(linear.offset, |sum, term| {
                        let value = if term.cell & Term::NEXT != 0 {
                            input(i + 1, term.cell ^ Term::NEXT)
                        } else if term.cell & Term::PUBLIC != 0 {
                            self.public[(span.public + (term.cell ^ Term::PUBLIC)) as usize]
                        } else {
                            row[term.cell as usize]
                        };
                        sum + term.coefficient * value
                    })
            };
            let field = |record: Option<usize>| {
                record.map_or(F::ZERO, |at| self.records[at + step.c as usize])
            };
            let integer = |id: u32| eval(id).as_canonical_u32();
            row[step.column as usize] = match step.code {
                Code::Input => input(i, step.a),
                Code::Record => {
                    record = self.record(step.b as usize, integer(step.a));
                    field(record)
                }
                Code::SameRecord => field(record),
                Code::Product => eval(step.a) * eval(step.b),
                Code::Zero => F::from_bool(eval(step.a) == F::ZERO),
                Code::Inverse => eval(step.a).try_inverse().unwrap_or(F::ZERO),
                Code::Bit => F::from_u32((integer(step.a) >> step.c) & 1),
                Code::Low => F::from_u32(integer(step.a) & 0xffff),
                Code::High => F::from_u32(integer(step.a) >> 16),
                Code::Smaller => F::from_bool(integer(step.a) < integer(step.b)),
                Code::NextRow if i + 1 == span.rows as usize => F::ZERO,
                Code::NextRow => eval(step.a),
                Code::Compress => {
                    digest = hash::compress(
                        &std::array::from_fn(|k| eval(step.a + k as u32)),
                        &std::array::from_fn(|k| eval(step.a + 8 + k as u32)),
                    );
                    digest[0]
                }
                Code::Digest => digest[step.c as usize],
                Code::Mult => F::ZERO,
            };
        }
    }
}

/// Compare the packed form of a certificate with the CPU witness, multiplicities and Poseidon2
/// requests included. For tests.
pub fn check(
    circuit: &KernelCircuit,
    programs: &Programs,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
) -> Result<()> {
    let (expected, _) = build_compact(
        circuit,
        certificate.clone(),
        vk,
        RangeTables::Device,
        &mut |_| (),
    )?;
    let offline = build(circuit, programs, certificate.clone(), vk, |_| ())?;
    check_inputs(programs, vk, &expected, offline).wrap_err("offline witness")?;
    let (dimensions, streamed) = measure(circuit, programs, certificate, vk)?;
    ensure!(
        dimensions == expected.dimensions().collect::<Vec<_>>(),
        "streamed dimensions differ"
    );
    check_inputs(programs, vk, &expected, streamed).wrap_err("streamed witness")
}

fn check_inputs(
    programs: &Programs,
    vk: &MultiStarkVerifyingKey<SC>,
    expected: &CompactTraces,
    inputs: KernelInputs,
) -> Result<()> {
    let mut actual = inputs.expand(programs);
    let (mut requests, missing) = inputs.assign(programs, &mut actual);
    ensure!(missing == 0, "{missing} messages have no provider");
    requests.sort_unstable_by_key(|r| r.input.map(|limb| limb.as_canonical_u32()));
    ensure!(
        expected.poseidon.as_ref().map_or(&[][..], |p| p.rows()) == requests,
        "Poseidon2 requests differ"
    );
    ensure!(
        inputs.dimensions(vk, requests.len()) == expected.dimensions().collect::<Vec<_>>(),
        "dimensions differ"
    );
    for (air, trace) in actual {
        let expected = expected.traces[air].as_ref().unwrap();
        ensure!(
            trace.public_values == expected.public_values,
            "public values of AIR {air} differ"
        );
        ensure!(
            trace.matrix.width == expected.matrix.width
                && trace.matrix.values.len() == expected.matrix.values.len(),
            "matrix dimensions of AIR {air} differ"
        );
        let cells = trace.matrix.values.iter().zip(&expected.matrix.values);
        if let Some(i) = cells
            .enumerate()
            .find_map(|(i, (a, b))| (a != b).then_some(i))
        {
            let width = expected.matrix.width;
            bail!(
                "AIR {air} differs in row {}, column {}",
                i / width,
                i % width
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scratch_charges_the_larger_phase_and_rounded_slot_capacity() -> Result<()> {
        let bounds = LookupBounds {
            provided: 5,
            balanced: 2,
            lookups: 10,
        };
        assert_eq!(LookupBounds::slots(0)?, 2);
        assert_eq!(LookupBounds::slots(4)?, 8);
        assert_eq!(LookupBounds::slots(5)?, 16);
        assert!(LookupBounds::slots(u64::MAX).is_err());
        let mut inputs = KernelInputs {
            public: vec![F::ZERO; 2],
            ..Default::default()
        };
        assert_eq!(inputs.scratch_bytes(&bounds)?, 8 + (16 + 4) * 32);
        inputs.records = vec![F::ZERO; 250];
        inputs.index = vec![0; 10];
        assert_eq!(inputs.scratch_bytes(&bounds)?, 8 + (250 + 10) * 4);
        Ok(())
    }
}
