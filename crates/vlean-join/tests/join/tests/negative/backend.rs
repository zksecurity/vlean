//! Small proof fixture using the production statement and optional join AIRs.
//! The verifier boundary is fixed. Stock lookup multiplicities follow the trace.
use super::*;
use openvm_cpu_backend::{CpuBackend, CpuProverError};
use openvm_stark_backend::{
    interaction::InteractionBuilder,
    prover::{
        error::LogupZerocheckError, AirProvingContext, DeviceDataTransporter, ProvingContext,
    },
    verifier::{batch_constraints::BatchConstraintError, VerifierError},
    AirRef, BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, BaseAir};
use p3_matrix::{dense::RowMajorMatrix, Matrix};

#[derive(Debug)]
struct BoundaryBus {
    bus: u16,
    width: usize,
    weight: u32,
}
impl BaseAir<F> for BoundaryBus {
    fn width(&self) -> usize {
        self.width
    }
}
impl BaseAirWithPublicValues<F> for BoundaryBus {}
impl PartitionedBaseAir<F> for BoundaryBus {}
impl<AB: InteractionBuilder<F = F>> Air<AB> for BoundaryBus {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let r = main.row_slice(0).unwrap();
        b.push_interaction(self.bus, r[1..].iter().copied(), r[0], self.weight);
    }
}
type Ctx = AirProvingContext<CpuBackend<SC>>;
fn table(mut rows: Vec<F>, width: usize, pvs: Vec<F>) -> Ctx {
    rows.resize((rows.len() / width).next_power_of_two() * width, F::ZERO);
    Ctx::simple(RowMajorMatrix::new(rows, width), pvs)
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    Accept,
    Bus,
    Equation,
}

fn prove(airs: &[AirRef<SC>], ctx: Vec<Ctx>) -> Outcome {
    let engine = Engine::new(openvm_stark_backend::test_utils::default_test_params_small());
    let (pk, vk) = engine.keygen(airs);
    match engine.prove(
        &engine.device().transport_pk_to_device(&pk),
        ProvingContext::new(ctx.into_iter().enumerate().collect()),
    ) {
        Err(CpuProverError::LogupZerocheck(LogupZerocheckError::NonZeroRootSum)) => Outcome::Bus,
        Err(e) => panic!("unexpected prover error: {e:?}"),
        Ok(p) => match engine.verify(&vk, &p) {
            Ok(()) => Outcome::Accept,
            Err(VerifierError::BatchConstraintError(
                BatchConstraintError::SumClaimMismatch { .. }
                | BatchConstraintError::InconsistentClaims,
            )) => Outcome::Equation,
            Err(e) => panic!("unexpected verifier error: {e:?}"),
        },
    }
}

// Run AIR 0 against fixed child PV, cache and pre-hash senders. Each slot
// advertises distinct limbs. Changing an actual commitment leaves the PVs fixed.
pub(super) fn profile(
    key: &JoinKey,
    rows: &[Window],
    actual: &[(Vec<F>, Vec<F>, Vec<F>)],
) -> Outcome {
    let mut airs = vec![join_airs(&key.sub(), key.flag())[0].clone()];
    let mut ctx = vec![table(
        rows.iter().flat_map(|r| r.row.clone()).collect(),
        71,
        rows[0].pv.clone(),
    )];
    let mut pv = vec![];
    let mut cache = vec![];
    let mut pre = vec![];
    let mut consistency = vec![];
    for (slot, (limbs, c, h)) in actual.iter().enumerate() {
        let i = F::from_usize(slot);
        for (j, x) in limbs.iter().enumerate() {
            pv.extend([F::ONE, i, F::ZERO, F::from_usize(j), *x]);
        }
        cache.extend([F::ONE, i, F::from_u8(3), F::ZERO, F::ZERO]);
        cache.extend_from_slice(c);
        pre.extend([F::ONE, i]);
        pre.extend_from_slice(h);
        consistency.extend([F::ONE, i, F::ZERO, F::ONE]);
    }
    for (bus, width, rows) in [
        (PV, 5, pv),
        (35, 13, cache),
        (36, 10, pre),
        (key.sub().next_bus_idx(), 4, consistency),
    ] {
        airs.push(Arc::new(BoundaryBus {
            bus,
            width,
            weight: 1,
        }));
        ctx.push(table(rows, width, vec![]));
    }
    prove(&airs, ctx)
}

impl Fixture {
    pub(super) fn backend_outcome(&self, key: &JoinKey) -> Outcome {
        use openvm_recursion_circuit::primitives::{pow::PowerCheckerAir, range::RangeCheckerAir};
        let stock = key.sub().bus_inventory();
        let all = join_airs(&key.sub(), key.flag());
        let mut airs: Vec<AirRef<SC>> = Vec::new();
        let mut ctx = Vec::new();
        for id in [1, 42, 43, 44] {
            if !self.rows.iter().any(|(t, _)| *t == id) {
                continue;
            }
            airs.push(all[id].clone());
            let rows = self
                .rows
                .iter()
                .filter(|(t, _)| *t == id)
                .flat_map(|(_, w)| w.row.clone())
                .collect();
            ctx.push(table(
                rows,
                key.proving_key().per_air[id].vk.params.width.common_main,
                if id == 1 {
                    self.rows[0].1.pv.clone()
                } else {
                    vec![]
                },
            ));
        }
        let mut pvs = vec![];
        let mut presence = vec![];
        for (i, c) in self.children.iter().enumerate() {
            let slot = F::from_usize(i);
            presence.extend([-F::ONE, slot, F::ZERO, F::ONE]);
            for (j, x) in c.iter().flatten().enumerate() {
                pvs.extend([F::ONE, slot, F::ONE, F::from_usize(j), *x]);
            }
        }
        let mut hashes = BTreeMap::new();
        let mut bytes = (0..256)
            .flat_map(|i| [F::from_usize(i), F::ZERO])
            .collect::<Vec<_>>();
        let mut powers = (0..32)
            .flat_map(|i| [F::from_usize(i), F::TWO.exp_u64(i as u64), F::ZERO, F::ZERO])
            .collect::<Vec<_>>();
        for (t, w) in &self.rows {
            let d = dag(key, *t);
            for Message(bus, _, n, msg) in registered_messages(d, &w.values(d)) {
                if n == 0 {
                    continue;
                }
                let count = F::from_u32(n);
                let i = msg[0] as usize;
                match bus {
                    RANGE if i < 256 && msg[1] == 8 => bytes[2 * i + 1] += count,
                    RANGE if i < 32 && msg[1] == 5 => powers[4 * i + 3] += count,
                    18 if i < 32 && msg[1] == powers[4 * i + 1].as_canonical_u32() => {
                        powers[4 * i + 2] += count
                    }
                    HASH => {
                        *hashes
                            .entry(<[u32; 16]>::try_from(&msg[..16]).unwrap())
                            .or_insert(F::ZERO) += count
                    }
                    _ => {}
                }
            }
        }
        let mut item = vec![];
        for (fields, n) in &self.item_boundary {
            item.push(*n);
            item.extend_from_slice(fields);
        }
        let mut permutations = vec![];
        for (input, count) in hashes {
            let input = input.map(F::from_u32);
            permutations.push(-count);
            permutations.extend(input);
            permutations.extend_from_slice(&hash::permute(input)[..8]);
        }
        for (bus, width, weight, rows) in [
            (PV, 5, 1, pvs),
            (key.sub().next_bus_idx(), 4, 0, presence),
            (HASH, 25, 0, permutations),
            (key.sub().next_bus_idx() + 5, 19, 1, item),
        ] {
            airs.push(Arc::new(BoundaryBus { bus, width, weight }));
            ctx.push(table(rows, width, vec![]));
        }
        airs.push(Arc::new(RangeCheckerAir::<8> {
            bus: stock.range_checker_bus,
        }));
        ctx.push(table(bytes, 2, vec![]));
        airs.push(Arc::new(PowerCheckerAir::<2, 32> {
            pow_bus: stock.power_checker_bus,
            range_bus: stock.range_checker_bus,
        }));
        ctx.push(table(powers, 4, vec![]));
        prove(&airs, ctx)
    }
}
