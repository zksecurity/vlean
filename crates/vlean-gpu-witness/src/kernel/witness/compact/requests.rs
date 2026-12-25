//! The messages of a few buses, from packed inputs. Only the columns they depend on are computed.
use super::*;

/// The distinct inputs of the compressions, which no table is generated from.
pub(super) type Hashed = FxHashSet<[F; 16]>;

/// Distinct messages.
#[derive(Default)]
struct Messages {
    /// By bus number, in canonical order.
    sorted: FxHashMap<u16, Vec<Vec<F>>>,
    /// On the compression bus, without the digest and in no order.
    hashed: Hashed,
}

#[derive(Default)]
struct Found {
    messages: FxHashSet<(u16, Vec<F>)>,
    hashed: Hashed,
}

impl Found {
    fn merge(self, other: Self) -> Self {
        Self {
            messages: union(self.messages, other.messages),
            hashed: union(self.hashed, other.hashed),
        }
    }
}

fn union<T: Eq + std::hash::Hash>(mut a: FxHashSet<T>, mut b: FxHashSet<T>) -> FxHashSet<T> {
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    a.extend(b);
    a
}

/// The linears of a message that identify it. The digest of a compression follows from its input.
fn identity(lookup: &Lookup) -> Range<u32> {
    let len = if lookup.bus == u32::from(Bus::Compress.index()) {
        16
    } else {
        lookup.len
    };
    lookup.message..lookup.message + len
}

/// The lookups of one member on the selected buses.
struct Selected<'a> {
    /// The steps they depend on, in order.
    steps: Vec<&'a Step>,
    lookups: Vec<&'a Lookup>,
}

impl Programs {
    /// The columns of the current row that a linear form reads.
    fn columns(&self, linear: u32) -> impl Iterator<Item = u32> + '_ {
        let linear = self.linears[linear as usize];
        self.terms[linear.start as usize..][..linear.len as usize]
            .iter()
            .map(|term| term.cell)
            .filter(|cell| cell & (Term::NEXT | Term::PUBLIC) == 0)
    }

    fn select(&self, member: &Member, buses: &[u16]) -> Result<Selected<'_>> {
        let lookups: Vec<_> = self.lookups[member.lookups.clone()]
            .iter()
            .filter(|lookup| buses.iter().any(|bus| u32::from(*bus) == lookup.bus))
            .collect();
        let mut needed = FxHashSet::default();
        for lookup in &lookups {
            for linear in lookup.counts.into_iter().chain(identity(lookup)) {
                let form = self.linears[linear as usize];
                let terms = &self.terms[form.start as usize..][..form.len as usize];
                ensure!(
                    terms.iter().all(|term| term.cell & Term::NEXT == 0),
                    "a lookup on bus {} reads the next row",
                    lookup.bus
                );
                needed.extend(self.columns(linear));
            }
        }
        // A step reads columns of earlier steps, and the last record or digest before it.
        let (mut record, mut digest) = (false, false);
        let mut steps = Vec::new();
        for step in self.steps[member.steps.clone()].iter().rev() {
            let open = match step.code {
                Code::Record => std::mem::take(&mut record),
                Code::Compress => std::mem::take(&mut digest),
                _ => false,
            };
            if !needed.contains(&step.column) && !open {
                continue;
            }
            let linears = match step.code {
                Code::Input | Code::Mult => 0..0,
                Code::SameRecord => {
                    record = true;
                    0..0
                }
                Code::Digest => {
                    digest = true;
                    0..0
                }
                Code::Compress => step.a..step.a + 16,
                Code::Product | Code::Smaller => {
                    needed.extend(self.columns(step.b));
                    step.a..step.a + 1
                }
                _ => step.a..step.a + 1,
            };
            for linear in linears {
                needed.extend(self.columns(linear));
            }
            steps.push(step);
        }
        steps.reverse();
        Ok(Selected { steps, lookups })
    }
}

impl KernelInputs {
    /// The messages with a non-zero count that the tables of `airs` send on `buses`.
    fn messages(
        &self,
        programs: &Programs,
        buses: &[u16],
        airs: impl Fn(usize) -> bool,
    ) -> Result<Messages> {
        let mut jobs = Vec::new();
        for table in self.tables.iter().filter(|table| airs(table.air)) {
            for span in &self.spans[table.spans.clone()] {
                let selected = programs.select(&programs.members[span.member as usize], buses)?;
                if !selected.lookups.is_empty() {
                    jobs.push((table.width, span, selected));
                }
            }
        }
        let compress = u32::from(Bus::Compress.index());
        let found = jobs
            .par_iter()
            .map(|(width, span, selected)| {
                // All padding rows but the last are equal.
                let rows = (span.live + 1).min(span.rows);
                let last = (rows < span.rows).then(|| span.rows - 1);
                let row = |(found, values, key): &mut (Found, Vec<F>, (u16, Vec<F>)), i: u32| {
                    self.run(
                        programs,
                        selected.steps.iter().copied(),
                        span,
                        i as usize,
                        values,
                    );
                    let view =
                        lookups::RowView::alone(values, &self.public[span.public as usize..]);
                    for lookup in &selected.lookups {
                        let [a, b] = lookup.counts.map(|id| view.eval(programs, id));
                        if a * b == F::ZERO {
                            continue;
                        }
                        if lookup.bus == compress {
                            found.hashed.insert(std::array::from_fn(|i| {
                                view.eval(programs, lookup.message + i as u32)
                            }));
                            continue;
                        }
                        key.0 = lookup.bus as u16;
                        key.1.clear();
                        key.1
                            .extend(identity(lookup).map(|id| view.eval(programs, id)));
                        if !found.messages.contains(key) {
                            found.messages.insert(key.clone());
                        }
                    }
                };
                (0..rows)
                    .into_par_iter()
                    .chain(last)
                    .with_min_len(1024)
                    .fold(
                        || (Found::default(), F::zero_vec(*width), (0, vec![])),
                        |mut state, i| {
                            row(&mut state, i);
                            state
                        },
                    )
                    .map(|(found, ..)| found)
                    .reduce(Found::default, Found::merge)
            })
            .reduce(Found::default, Found::merge);
        let mut sorted: FxHashMap<_, _> = buses
            .iter()
            .filter(|bus| u32::from(**bus) != compress)
            .map(|bus| (*bus, vec![]))
            .collect();
        for (bus, message) in found.messages {
            sorted.get_mut(&bus).unwrap().push(message);
        }
        for messages in sorted.values_mut() {
            sort(messages);
        }
        Ok(Messages {
            sorted,
            hashed: found.hashed,
        })
    }

    /// Append the tables whose rows answer the messages of the others. Returns the distinct
    /// inputs of all compressions if `hashes` is set.
    pub(super) fn generate(
        &mut self,
        circuit: &KernelCircuit,
        programs: &Programs,
        cert: &Certificate,
        witness: &mut Witness,
        hashes: bool,
    ) -> Result<Hashed> {
        let [scope, union, subset] =
            [Bus::AbstractionScope, Bus::AxiomUnion, Bus::AxiomSubset].map(Bus::index);
        let compress = hashes.then(|| Bus::Compress.index());
        let buses: Vec<_> = [scope, union, subset].into_iter().chain(compress).collect();
        let mut messages = self.messages(programs, &buses, |_| true)?;
        witness.scopes(cert, messages.sorted.remove(&scope).unwrap())?;
        witness.unions(messages.sorted.remove(&union).unwrap());
        // The rows of the first two tables request subsets themselves.
        self.answer(
            circuit,
            programs,
            witness,
            &["abstraction-scope", "axiom-union"],
            compress,
            &mut messages,
        )?;
        witness.subsets(messages.sorted.remove(&subset).unwrap())?;
        self.answer(
            circuit,
            programs,
            witness,
            &["axiom-subset"],
            compress,
            &mut messages,
        )?;
        Ok(messages.hashed)
    }

    /// Append the tables in `names`, and their messages on `compress` and the buses that `messages`
    /// lists.
    fn answer(
        &mut self,
        circuit: &KernelCircuit,
        programs: &Programs,
        witness: &Witness,
        names: &[&str],
        compress: Option<u16>,
        messages: &mut Messages,
    ) -> Result<()> {
        self.append(circuit, programs, witness, |name| names.contains(&name))?;
        let buses: Vec<_> = messages.sorted.keys().copied().chain(compress).collect();
        let added = |air: usize| names.contains(&circuit.tables()[air - 2].name());
        let found = self.messages(programs, &buses, added)?;
        messages.hashed.extend(found.hashed);
        for (bus, found) in found.sorted {
            let all = messages.sorted.get_mut(&bus).unwrap();
            all.extend(found);
            sort(all);
        }
        Ok(())
    }
}

fn sort(messages: &mut Vec<Vec<F>>) {
    let limbs = |message: &'_ Vec<F>| -> Vec<u32> {
        message.iter().map(|limb| limb.as_canonical_u32()).collect()
    };
    messages.par_sort_by_cached_key(limbs);
    messages.dedup();
}
