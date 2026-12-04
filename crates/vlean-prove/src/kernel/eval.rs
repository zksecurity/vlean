//! Row values of a `Spec` and of a selector group, from the column descriptions of the circuit.
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use rustc_hash::FxHashMap;
use vlean_circuit::air::{Bus, Cell, Column, Group, Spec, E};
use vlean_hash::F;

pub type Inputs = FxHashMap<String, F>;
pub type Records = FxHashMap<(Bus, F), Vec<F>>;

// Variable-multiplicity provider gates in K read only the current row.
fn enabled_on(gate: &E, row: &[F]) -> bool {
    gate.eval(|cell| match cell {
        Cell::Local(i) => row[i],
        _ => unreachable!("provider enable flag must be row-local"),
    }) == F::ONE
}

pub trait SpecWitness {
    fn witness(
        &self,
        input: &Inputs,
        next_input: &Inputs,
        records: &Records,
        public: &[F],
        last: bool,
    ) -> Vec<F>;

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool;
}

impl SpecWitness for Spec {
    fn witness(
        &self,
        input: &Inputs,
        next_input: &Inputs,
        records: &Records,
        public: &[F],
        last: bool,
    ) -> Vec<F> {
        let columns = self.columns();
        let mut values = Vec::with_capacity(columns.len());
        let mut last_hash = None;
        for col in columns {
            let eval = |e: &E| {
                e.eval(|cell| match cell {
                    Cell::Local(i) => values[i],
                    Cell::Public(i) => public[i],
                    Cell::Next(i) => {
                        if let Column::Input(name) = &columns[i] {
                            next_input.get(name).copied().unwrap_or(F::ZERO)
                        } else {
                            panic!("next-row witness expression must refer to an input column")
                        }
                    }
                })
            };
            let value = match col {
                Column::Input(key) => input.get(key).copied().unwrap_or(F::ZERO),
                Column::Record(bus, id, i) => records
                    .get(&(*bus, eval(id)))
                    .map_or(F::ZERO, |fields| fields[*i]),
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
            values.push(value);
        }
        values
    }

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool {
        row[0] == F::ONE && enabled_on(self.provider_gate(k).unwrap(), row)
    }
}

pub trait GroupWitness {
    /// The group row of a member row: the member's values in their group columns, followed by
    /// the member's auxiliary products.
    fn place(&self, member: usize, values: &[F]) -> Vec<F>;

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool;
}

impl GroupWitness for Group {
    fn place(&self, member: usize, values: &[F]) -> Vec<F> {
        let columns = self.member_columns(member);
        assert_eq!(values.len(), columns.len());
        let mut row = vec![F::ZERO; self.width()];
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
        row
    }

    fn provider_enabled(&self, k: usize, row: &[F]) -> bool {
        row[self.interaction_member(k)] == F::ONE && enabled_on(self.provider_gate(k).unwrap(), row)
    }
}
