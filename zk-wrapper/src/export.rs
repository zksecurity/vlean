//! Lower the single-context halo2-base circuit used by OpenVM to ACIR.
//! The full constraint builder records copies that the optimized witness graph omits.
use crate::circuit::Builder;
use acir::{
    circuit::{
        opcodes::{BlackBoxFuncCall, FunctionInput},
        Circuit, Opcode,
    },
    native_types::{Expression, Witness, WitnessMap},
    AcirField, FieldElement as F,
};
use eyre::{ensure, OptionExt, Result};
use halo2_base::{halo2_proofs::halo2curves::ff::PrimeField, ContextCell};
use openvm_static_verifier::Fr;

fn field(x: Fr) -> F {
    let repr = x.to_repr();
    let value = F::from_le_bytes_reduce(repr.as_ref());
    assert_eq!(value.to_le_bytes().as_slice(), repr.as_ref());
    value
}

fn find(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

#[derive(Clone, Copy)]
enum Wire {
    Var(Witness),
    Fixed(F),
}

impl Wire {
    fn add(self, e: &mut Expression<F>, coeff: F) {
        match self {
            Self::Fixed(k) => e.q_c = e.q_c + k * coeff,
            Self::Var(w) => e.linear_combinations.push((coeff, w)),
        }
    }
}

// halo2-base's enabled vertical gate is a + b * c = d.
fn gate([a, b, c, d]: [Wire; 4]) -> Opcode<F> {
    let mut e = Expression::default();
    a.add(&mut e, F::one());
    d.add(&mut e, -F::one());
    match (b, c) {
        (Wire::Var(x), Wire::Var(y)) => e.mul_terms.push((F::one(), x, y)),
        (Wire::Fixed(k), x) | (x, Wire::Fixed(k)) => x.add(&mut e, k),
    }
    Opcode::AssertZero(e)
}

pub(super) fn export(builder: Builder) -> Result<(Circuit<F>, WitnessMap<F>)> {
    let width: u32 = builder
        .lookup_bits()
        .ok_or_eyre("no range table")?
        .try_into()?;
    ensure!(
        !builder.witness_gen_only()
            && builder.core().phase_manager.len() == 1
            && builder.core().phase_manager[0].threads.len() == 1
            && builder.assigned_instances.len() == 1
            && builder.lookup_manager()[1..]
                .iter()
                .all(|l| l.total_rows() == 0),
        "expected one recording context, phase and instance column"
    );
    let ctx = &builder.core().phase_manager[0].threads[0];
    let lookup = &builder.lookup_manager()[0];
    let n = ctx.advice.len();
    ensure!(
        !ctx.witness_gen_only()
            && ctx.phase() == 0
            && ctx.selector.len() == n
            && !lookup.witness_gen_only()
            && std::sync::Arc::ptr_eq(lookup.copy_manager(), &ctx.copy_manager),
        "missing gate or lookup constraints"
    );
    let offset = |cell: ContextCell| -> Result<usize> {
        ensure!(
            (cell.type_id, cell.context_id) == ctx.tag() && cell.offset < n,
            "foreign Halo2 cell"
        );
        Ok(cell.offset)
    };

    // Flatten all copy classes before assigning any IDs, including those
    // involving a later cell that turns the entire class into a constant.
    let copies = ctx.copy_manager.lock().unwrap();
    let mut parent: Vec<_> = (0..n).collect();
    for &(x, y) in &copies.advice_equalities {
        let i = find(&mut parent, offset(x)?);
        parent[i] = find(&mut parent, offset(y)?);
    }
    let mut ids = vec![None; n];
    for &(k, cell) in &copies.constant_equalities {
        let i = find(&mut parent, offset(cell)?);
        let value = field(k);
        if let Some(Wire::Fixed(prev)) = ids[i] {
            ensure!(prev == value, "conflicting fixed values");
        }
        ids[i] = Some(Wire::Fixed(value));
    }
    drop(copies);
    let public = &builder.assigned_instances[0];
    let mut next = public.len();
    let mut map = WitnessMap::new();
    for i in 0..n {
        let j = find(&mut parent, i);
        parent[i] = j;
        let value = ctx.advice[i].evaluate();
        ensure!(value == ctx.advice[j].evaluate(), "copy mismatch");
        match ids[j] {
            None => {
                let w = Witness(next.try_into()?);
                next += 1;
                ids[j] = Some(Wire::Var(w));
                map.insert(w, field(value));
            }
            Some(Wire::Fixed(k)) => ensure!(field(value) == k, "constant mismatch"),
            Some(Wire::Var(_)) => {}
        }
    }
    let wire = |i: usize| ids[parent[i]].unwrap();
    let mut circuit = Circuit::<F>::default();
    let ops = &mut circuit.opcodes;
    ops.reserve(public.len() + ctx.selector.iter().filter(|&&s| s).count() + lookup.total_rows());
    // ACIR orders public inputs by ID. Separate slots preserve position even
    // when several output limbs are copies of one wire or fixed constants.
    for (i, instance) in public.iter().enumerate() {
        let w = Witness(i.try_into()?);
        let cell = offset(instance.cell.ok_or_eyre("unassigned instance")?)?;
        circuit.public_parameters.0.insert(w);
        map.insert(w, field(ctx.advice[cell].evaluate()));
        let mut e = Expression::default();
        wire(cell).add(&mut e, F::one());
        Wire::Var(w).add(&mut e, -F::one());
        ops.push(Opcode::AssertZero(e));
    }
    for (i, &enabled) in ctx.selector.iter().enumerate() {
        if enabled {
            ensure!(i + 3 < n, "incomplete vertical gate");
            ops.push(gate(std::array::from_fn(|j| wire(i + j))));
        }
    }
    for [value] in lookup.cells_to_lookup.lock().unwrap().values().flatten() {
        match wire(offset(value.cell.ok_or_eyre("unassigned lookup")?)?) {
            Wire::Fixed(k) => ensure!(k.num_bits() <= width, "fixed lookup out of range"),
            Wire::Var(w) => ops.push(Opcode::BlackBoxFuncCall(BlackBoxFuncCall::RANGE {
                input: FunctionInput::Witness(w),
                num_bits: width,
            })),
        }
    }
    Ok((circuit, map))
}

#[cfg(test)]
mod tests {
    use super::*;
    use halo2_base::gates::{GateInstructions, RangeInstructions};

    fn accepts(c: &Circuit<F>, m: &WitnessMap<F>) -> bool {
        c.opcodes.iter().all(|op| match op {
            Opcode::AssertZero(e) => {
                let mut sum = e.q_c;
                for (k, x, y) in &e.mul_terms {
                    sum = sum + *k * m[x] * m[y];
                }
                for (k, x) in &e.linear_combinations {
                    sum = sum + *k * m[x];
                }
                sum == F::zero()
            }
            Opcode::BlackBoxFuncCall(BlackBoxFuncCall::RANGE { input, num_bits }) => {
                m[&input.to_witness()].num_bits() <= *num_bits
            }
            _ => panic!("unsupported opcode"),
        })
    }

    fn builder() -> Builder {
        Builder::new(false)
            .use_lookup_bits(4)
            .use_instance_columns(1)
    }

    #[test]
    fn arithmetic_copies_and_instances() -> Result<()> {
        let mut b = builder();
        let range = b.range_chip();
        let ctx = b.main(0);
        let x = ctx.load_witness(Fr::from(3));
        let y = ctx.load_witness(Fr::from(5));
        let k = ctx.load_constant(Fr::from(7));
        let z = range.gate().mul_add(ctx, x, y, k);
        let out = range.gate().mul_add(ctx, k, z, y);
        let mut copy = out;
        for _ in 0..6 {
            let next = ctx.load_witness(*copy.value());
            ctx.constrain_equal(&copy, &next);
            copy = next;
        }
        b.assigned_instances[0].extend([copy, k, out]);
        let (c, m) = export(b)?;
        assert_eq!(c.public_inputs().indices(), [0, 1, 2]);
        assert_eq!(m[&Witness(0)], field(Fr::from(159)));
        assert!(accepts(&c, &m));
        // Three instance slots and exactly four private variables (x,y,z,out).
        assert_eq!(m.clone().into_iter().count(), 7);
        for i in 0..7 {
            let mut changed = m.clone();
            changed.insert(Witness(i), m[&Witness(i)] + F::one());
            assert!(!accepts(&c, &changed), "unbound wire {i}");
        }
        Ok(())
    }

    #[test]
    fn range_survives_export() -> Result<()> {
        let mut b = builder();
        let range = b.range_chip();
        let ctx = b.main(0);
        let x = ctx.load_witness(Fr::from(15));
        range.range_check(ctx, x, 4);
        let (c, mut m) = export(b)?;
        assert!(accepts(&c, &m));
        m.insert(Witness(0), field(Fr::from(16)));
        assert!(!accepts(&c, &m));
        Ok(())
    }

    #[test]
    fn fail_closed() {
        let mut b = builder();
        let range = b.range_chip();
        let ctx = b.main(0);
        let k = ctx.load_constant(Fr::from(16));
        range.range_check(ctx, k, 4);
        assert!(export(b).is_err());
        let mut b = builder();
        b.main(0);
        b.new_thread(0);
        assert!(export(b).is_err());
        assert!(export(Builder::new(true)).is_err());
    }
}
