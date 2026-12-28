//! The lookups and providers of each rule, as linear forms over its row.
use super::*;
use crate::kernel::poseidon::PoseidonRequest;
use openvm_stark_backend::air_builders::symbolic::{
    symbolic_variable::Entry as Source, SymbolicConstraintsDag, SymbolicExpressionNode as Node,
};

/// A request, or with a negative count the one row that answers a request. Range requests are not
/// listed. Device code reads this layout and the next.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Lookup {
    pub bus: u32,
    /// The first of `len` consecutive linears.
    pub message: u32,
    pub len: u32,
    /// The count is the product of two linears.
    pub counts: [u32; 2],
    /// One if no table has a multiplicity for this bus. The counts of a message must then cancel,
    /// except on the bus of the Poseidon2 table, whose rows follow from the messages.
    pub balanced: u32,
}

/// A provider with a multiplicity column. A row may provide when its `selector` column and the
/// linear `gate` are both one.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Provider {
    pub bus: u32,
    pub message: u32,
    pub len: u32,
    pub selector: u32,
    pub gate: u32,
    pub column: u32,
}

/// A linear form by cell, with its constant.
#[derive(Clone, Default)]
struct Form(F, BTreeMap<u32, F>);

impl Form {
    fn constant(value: F) -> Self {
        Self(value, BTreeMap::new())
    }

    fn plus(mut self, other: &Self, scale: F) -> Self {
        self.0 += other.0 * scale;
        for (&cell, &coefficient) in &other.1 {
            *self.1.entry(cell).or_default() += coefficient * scale;
        }
        self.1.retain(|_, coefficient| *coefficient != F::ZERO);
        self
    }
}

/// The linear form of every node that has one.
fn forms(nodes: &[Node<F>]) -> Vec<Option<Form>> {
    let mut forms: Vec<Option<Form>> = Vec::with_capacity(nodes.len());
    for node in nodes {
        let get = |i: &usize| forms[*i].clone();
        let form = match node {
            Node::Variable(v) => match v.entry {
                Source::Main {
                    part_index: 0,
                    offset: 0,
                } => Some(v.index as u32),
                Source::Main {
                    part_index: 0,
                    offset: 1,
                } => Some(Term::NEXT | v.index as u32),
                Source::Public => Some(Term::PUBLIC | v.index as u32),
                _ => None,
            }
            .map(|cell| Form(F::ZERO, [(cell, F::ONE)].into())),
            Node::Constant(value) => Some(Form::constant(*value)),
            Node::Add {
                left_idx,
                right_idx,
                ..
            } => get(left_idx)
                .zip(get(right_idx))
                .map(|(a, b)| a.plus(&b, F::ONE)),
            Node::Sub {
                left_idx,
                right_idx,
                ..
            } => get(left_idx)
                .zip(get(right_idx))
                .map(|(a, b)| a.plus(&b, F::NEG_ONE)),
            Node::Neg { idx, .. } => get(idx).map(|a| Form::default().plus(&a, F::NEG_ONE)),
            Node::Mul {
                left_idx,
                right_idx,
                ..
            } => get(left_idx).zip(get(right_idx)).and_then(|(a, b)| {
                match (a.1.is_empty(), b.1.is_empty()) {
                    (true, _) => Some(Form::default().plus(&b, a.0)),
                    (_, true) => Some(Form::default().plus(&a, b.0)),
                    _ => None,
                }
            }),
            _ => None,
        };
        forms.push(form);
    }
    forms
}

impl Programs {
    /// Lower the interactions of `table`, whose rules start at member `first`.
    pub(super) fn interactions(
        &mut self,
        table: &Table,
        first: usize,
        dag: &SymbolicConstraintsDag<F>,
    ) -> Result<()> {
        let nodes = &dag.constraints.nodes;
        let forms = forms(nodes);
        let form = |i: usize| {
            forms[i]
                .as_ref()
                .ok_or_else(|| eyre!("expected a linear form, found {:?}", nodes[i]))
        };
        let mut multiplicities = BTreeSet::new();
        let mut cells = BTreeSet::new();
        for index in first..self.members.len() {
            let (first_lookup, first_provider) = (self.lookups.len(), self.providers.len());
            for (k, interaction) in dag.interactions.iter().enumerate() {
                let member = match table {
                    Table::Single(_) => 0,
                    Table::Group(group) => group.interaction_member(k),
                };
                let ranges = [Bus::Range, Bus::Range12].map(Bus::index);
                if first + member != index
                    || interaction.count_weight > 1
                    || (interaction.count_weight == 1 && ranges.contains(&interaction.bus_index))
                {
                    continue;
                }
                let bus = interaction.bus_index.into();
                let len = interaction.message.len() as u32;
                let message = self.linears.len() as u32;
                for &node in &interaction.message {
                    let form = form(node)?;
                    cells.extend(form.1.keys().map(|cell| cell & !Term::NEXT));
                    self.push_form(form);
                }
                if interaction.count_weight == 0 {
                    let gate = match table {
                        Table::Single(spec) => spec.provider_gate(k),
                        Table::Group(group) => group.provider_gate(k),
                    }
                    .ok_or_else(|| eyre!("interaction {k} is not a provider"))?;
                    let gate = self.linear(gate, |cell| match cell {
                        Cell::Local(column) => column as u32,
                        _ => unreachable!("provider enable flag must be row-local"),
                    });
                    let count = form(interaction.count)?;
                    let column = match count.1.iter().next() {
                        Some((&column, &coefficient))
                            if count.1.len() == 1
                                && count.0 == F::ZERO
                                && coefficient == F::NEG_ONE
                                && column & (Term::NEXT | Term::PUBLIC) == 0 =>
                        {
                            column
                        }
                        _ => eyre::bail!("the count of provider {k} is not minus a column"),
                    };
                    ensure!(
                        multiplicities.insert(column),
                        "providers share multiplicity column {column}"
                    );
                    self.providers.push(Provider {
                        bus,
                        message,
                        len,
                        selector: member as u32,
                        gate,
                        column,
                    });
                    continue;
                }
                let mut count = interaction.count;
                let mut sign = F::ONE;
                while let Node::Neg { idx, .. } = &nodes[count] {
                    count = *idx;
                    sign = -sign;
                }
                let factors = match (&forms[count], &nodes[count]) {
                    (Some(count), _) => [count.clone(), Form::constant(sign)],
                    (
                        None,
                        Node::Mul {
                            left_idx,
                            right_idx,
                            ..
                        },
                    ) => [
                        Form::default().plus(form(*left_idx)?, sign),
                        form(*right_idx)?.clone(),
                    ],
                    (None, node) => eyre::bail!("the count of lookup {k} is {node:?}"),
                };
                let counts = factors.map(|factor| {
                    cells.extend(factor.1.keys().map(|cell| cell & !Term::NEXT));
                    self.push_form(&factor)
                });
                self.lookups.push(Lookup {
                    bus,
                    message,
                    len,
                    counts,
                    balanced: u32::from(sign != F::ONE),
                });
            }
            let member = &mut self.members[index];
            member.lookups = first_lookup..self.lookups.len();
            member.providers = first_provider..self.providers.len();
        }
        // Then the counts do not depend on the multiplicities they determine.
        ensure!(
            cells.is_disjoint(&multiplicities),
            "a message or a count reads a multiplicity"
        );
        Ok(())
    }

    /// Set the `balanced` flags, once every table is lowered. They mark negative counts so far.
    pub(super) fn balance(&mut self) -> Result<()> {
        let buses: BTreeSet<_> = self.providers.iter().map(|provider| provider.bus).collect();
        for lookup in &mut self.lookups {
            let balanced = !buses.contains(&lookup.bus);
            ensure!(
                balanced || lookup.balanced == 0,
                "bus {} has negative counts and multiplicities",
                lookup.bus
            );
            lookup.balanced = u32::from(balanced);
        }
        Ok(())
    }

    fn push_form(&mut self, form: &Form) -> u32 {
        let start = self.terms.len() as u32;
        self.terms.extend(
            form.1
                .iter()
                .map(|(&cell, &coefficient)| Term { cell, coefficient }),
        );
        self.linears.push(Linear {
            offset: form.0,
            start,
            len: form.1.len() as u32,
        });
        (self.linears.len() - 1) as u32
    }
}

type Message = (u32, Vec<F>);

impl KernelInputs {
    /// Assign the multiplicities of `traces`, the result of [`Self::expand`], as the CPU witness
    /// does: the first provider in AIR, row and interaction order takes the whole count. Returns
    /// the Poseidon2 requests and the number of messages without a provider. For tests.
    pub fn assign(
        &self,
        programs: &Programs,
        traces: &mut [(usize, Trace)],
    ) -> (Vec<PoseidonRequest>, usize) {
        let mut counts = FxHashMap::<Message, F>::default();
        self.for_each_row(traces, |span, row| {
            let member = &programs.members[span.member as usize];
            for lookup in &programs.lookups[member.lookups.clone()] {
                let [a, b] = lookup.counts.map(|id| row.eval(programs, id));
                if a * b != F::ZERO {
                    let message = row.message(programs, lookup.message, lookup.len);
                    *counts.entry((lookup.bus, message)).or_default() += a * b;
                }
            }
        });
        let compress = u32::from(Bus::Compress.index());
        let mut requests = Vec::new();
        counts.retain(|(bus, message), count| {
            if *bus == compress {
                requests.push(PoseidonRequest {
                    input: message[..16].try_into().unwrap(),
                    output: message[16..].try_into().unwrap(),
                    mult: *count,
                });
            }
            *bus != compress
        });
        let mut assigned = Vec::new();
        self.for_each_row(traces, |span, row| {
            let member = &programs.members[span.member as usize];
            for provider in &programs.providers[member.providers.clone()] {
                if row.local[provider.selector as usize] != F::ONE
                    || row.eval(programs, provider.gate) != F::ONE
                {
                    continue;
                }
                let message = row.message(programs, provider.message, provider.len);
                if let Some(count) = counts.remove(&(provider.bus, message)) {
                    assigned.push((row.table, row.index, provider.column as usize, count));
                }
            }
        });
        for (table, row, column, count) in assigned {
            let matrix = &mut traces[table].1.matrix;
            matrix.values[row * matrix.width + column] = count;
        }
        let missing = counts.values().filter(|count| **count != F::ZERO).count();
        (requests, missing)
    }

    fn for_each_row(&self, traces: &[(usize, Trace)], mut f: impl FnMut(&Span, &RowView<'_>)) {
        for (table, (inputs, (_, trace))) in self.tables.iter().zip(traces).enumerate() {
            let (values, width) = (&trace.matrix.values, inputs.width);
            for span in &self.spans[inputs.spans.clone()] {
                for index in span.first_row as usize..(span.first_row + span.rows) as usize {
                    let row = |i: usize| &values[i * width..][..width];
                    let view = RowView {
                        table,
                        index,
                        local: row(index),
                        next: row((index + 1) % inputs.height),
                        public: &trace.public_values,
                    };
                    f(span, &view);
                }
            }
        }
    }
}

pub(super) struct RowView<'a> {
    table: usize,
    index: usize,
    local: &'a [F],
    next: &'a [F],
    public: &'a [F],
}

impl<'a> RowView<'a> {
    /// A row whose successor is not read.
    pub(super) fn alone(local: &'a [F], public: &'a [F]) -> Self {
        Self {
            table: 0,
            index: 0,
            local,
            next: &[],
            public,
        }
    }

    pub(super) fn eval(&self, programs: &Programs, id: u32) -> F {
        let linear = programs.linears[id as usize];
        programs.terms[linear.start as usize..][..linear.len as usize]
            .iter()
            .fold(linear.offset, |sum, term| {
                let value = if term.cell & Term::NEXT != 0 {
                    self.next[(term.cell ^ Term::NEXT) as usize]
                } else if term.cell & Term::PUBLIC != 0 {
                    self.public[(term.cell ^ Term::PUBLIC) as usize]
                } else {
                    self.local[term.cell as usize]
                };
                sum + term.coefficient * value
            })
    }

    fn message(&self, programs: &Programs, first: u32, len: u32) -> Vec<F> {
        (first..first + len)
            .map(|id| self.eval(programs, id))
            .collect()
    }
}
