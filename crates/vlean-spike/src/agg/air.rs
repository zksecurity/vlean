//! `VleanPvsAir`: the spike's own aggregation logic, at AIR index 1 of every aggregation layer.
//!
//! One row per child proof (at most two). The node's public values are a subject digest S and a
//! context digest C:
//! * link layer (child is a kernel proof): the child's S is K's `exports`, its C is K's `imports`;
//! * join layers (child is an aggregation proof): the child's S and C are its own public values.
//!
//! In both cases `S = compress(S_0, S_1)` with `S_1 = EMPTY` (all zeros) for a missing second
//! child, and all children must have the same C, which becomes the node's C. This is a toy version
//! of `Cov(H(S1, S2), C)` (DESIGN.md Appendix A.2, row 18); `vlean-link` builds leaves and checks
//! Merkle paths instead of passing K's digests through.
//!
//! The layer is detected from `has_verifier_pvs`, which `VerifierPvsAir` pins through the
//! consistency bus, and selects the AIR and public-value indices to read from the child, as
//! OpenVM's `VmPvsAir` does. The constraints are therefore identical in every layer.

use std::{array::from_fn, borrow::Borrow};

use openvm_continuations::circuit::inner::bus::{PvsAirConsistencyBus, PvsAirConsistencyMessage};
use openvm_recursion_circuit::bus::{
    Poseidon2CompressBus, Poseidon2CompressMessage, PublicValuesBus, PublicValuesBusMessage,
};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::InteractionBuilder, BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::Matrix;

use crate::kernel::air_id as k_air;

pub const DIGEST: usize = 8;
pub const VLEAN_PVS_AIR_ID: usize = 1;

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct VleanPvs<T> {
    pub subject: [T; DIGEST],
    pub context: [T; DIGEST],
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct VleanPvsCols<T> {
    pub proof_idx: T,
    pub is_valid: T,
    pub is_first: T,
    pub has_verifier_pvs: T,
    pub child: VleanPvs<T>,
}

#[derive(Clone, Copy, Debug)]
pub struct VleanPvsAir {
    pub public_values_bus: PublicValuesBus,
    pub poseidon2_compress_bus: Poseidon2CompressBus,
    pub pvs_air_consistency_bus: PvsAirConsistencyBus,
}

impl<F> BaseAir<F> for VleanPvsAir {
    fn width(&self) -> usize {
        VleanPvsCols::<u8>::width()
    }
}
impl<F> BaseAirWithPublicValues<F> for VleanPvsAir {
    fn num_public_values(&self) -> usize {
        VleanPvs::<u8>::width()
    }
}
impl<F> PartitionedBaseAir<F> for VleanPvsAir {}

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for VleanPvsAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0).unwrap(), main.row_slice(1).unwrap());
        let l: &VleanPvsCols<AB::Var> = (*local).borrow();
        let n: &VleanPvsCols<AB::Var> = (*next).borrow();

        // Row bookkeeping, as in VmPvsAir: valid rows form a non-empty prefix, numbered from 0.
        builder.assert_bool(l.is_valid);
        builder.when_first_row().assert_one(l.is_valid);
        builder
            .when_transition()
            .assert_bool(l.is_valid.into() - n.is_valid.into());
        builder.when_first_row().assert_zero(l.proof_idx);
        builder
            .when_transition()
            .when(l.is_valid.into() * n.is_valid.into())
            .assert_eq(l.proof_idx.into() + AB::Expr::ONE, n.proof_idx);
        builder.assert_bool(l.is_first);
        builder.when_first_row().assert_one(l.is_first);
        builder.when_transition().assert_zero(n.is_first);
        builder.assert_bool(l.has_verifier_pvs);
        builder.when(l.has_verifier_pvs).assert_one(l.is_valid);
        builder
            .when(l.is_valid.into() * n.is_valid.into())
            .assert_eq(l.has_verifier_pvs, n.has_verifier_pvs);

        // The layer flag comes from VerifierPvsAir, once per child proof.
        self.pvs_air_consistency_bus.lookup_key(
            builder,
            l.proof_idx,
            PvsAirConsistencyMessage {
                deferral_flag: AB::Expr::ZERO,
                has_verifier_pvs: l.has_verifier_pvs.into(),
            },
            l.is_valid,
        );

        // Read the child's S and C. Link layer: K's export and import AIRs. Join layer: our own
        // AIR index in the child.
        let is_link: AB::Expr = AB::Expr::ONE - l.has_verifier_pvs.into();
        let is_join: AB::Expr = l.has_verifier_pvs.into();
        let s_air = is_link.clone() * AB::Expr::from_usize(k_air::EXPORT)
            + is_join.clone() * AB::Expr::from_usize(VLEAN_PVS_AIR_ID);
        let c_air = is_link * AB::Expr::from_usize(k_air::IMPORT)
            + is_join.clone() * AB::Expr::from_usize(VLEAN_PVS_AIR_ID);
        for j in 0..DIGEST {
            self.public_values_bus.receive(
                builder,
                l.proof_idx,
                PublicValuesBusMessage {
                    air_idx: s_air.clone(),
                    pv_idx: AB::Expr::from_usize(j),
                    value: l.child.subject[j].into(),
                },
                l.is_valid,
            );
            self.public_values_bus.receive(
                builder,
                l.proof_idx,
                PublicValuesBusMessage {
                    air_idx: c_air.clone(),
                    pv_idx: AB::Expr::from_usize(j)
                        + is_join.clone() * AB::Expr::from_usize(DIGEST),
                    value: l.child.context[j].into(),
                },
                l.is_valid,
            );
        }

        for j in 0..DIGEST {
            builder
                .when(l.is_valid.into() * n.is_valid.into())
                .assert_eq(l.child.context[j], n.child.context[j]);
        }

        let pvs: VleanPvs<AB::Expr> = {
            let p = builder.public_values();
            VleanPvs {
                subject: from_fn(|j| p[j].into()),
                context: from_fn(|j| p[DIGEST + j].into()),
            }
        };
        for j in 0..DIGEST {
            builder
                .when(l.is_first)
                .assert_eq(l.child.context[j], pvs.context[j].clone());
        }
        let input: [AB::Expr; 2 * DIGEST] = from_fn(|i| {
            if i < DIGEST {
                l.child.subject[i].into()
            } else {
                n.is_valid.into() * n.child.subject[i - DIGEST].into()
            }
        });
        self.poseidon2_compress_bus.lookup_key(
            builder,
            Poseidon2CompressMessage {
                output: from_fn(|i| pvs.subject[i].clone() - input[i].clone()),
                input,
            },
            l.is_first,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{interactions::eval_all, Engine, F};
    use openvm_stark_backend::{test_utils::default_test_params_small, StarkEngine};
    use std::sync::Arc;
    use vlean_hash::{compress, permute, ZERO};

    #[test]
    fn spike_aggregation_lookup_rejects_raw_poseidon_output() {
        let air = VleanPvsAir {
            public_values_bus: PublicValuesBus::new(0),
            poseidon2_compress_bus: Poseidon2CompressBus::new(1),
            pvs_air_consistency_bus: PvsAirConsistencyBus::new(2),
        };
        // The PVS AIR has constraint degree 4.
        let mut params = default_test_params_small();
        params.max_constraint_degree = 4;
        let engine = Engine::new(params);
        let (_, vk) = engine.keygen(&[Arc::new(air)]);
        let dag = &vk.inner.per_air[0].symbolic_constraints;
        let lookup = dag
            .interactions
            .iter()
            .find(|port| port.bus_index == 1)
            .unwrap();
        let left = from_fn(|i| F::from_usize(i + 1));
        let row = [[F::ZERO, F::ONE, F::ONE, F::ZERO].as_slice(), &left, &ZERO].concat();
        let next = [F::ZERO; 20];
        let raw = permute([left, ZERO].concat().try_into().unwrap());
        let evaluate = |digest: &[F]| {
            let pvs = [digest, &ZERO].concat();
            let values = eval_all(&dag.constraints.nodes, &row, &next, &pvs, true, false);
            assert!(dag
                .constraints
                .constraint_idx
                .iter()
                .all(|&i| values[i] == F::ZERO));
            assert_eq!(values[lookup.count], F::ONE);
            lookup.message[16..]
                .iter()
                .map(|&i| values[i])
                .collect::<Vec<_>>()
        };
        assert_eq!(evaluate(&compress(&left, &ZERO)), raw[..8]);
        assert_ne!(evaluate(&raw[..8]), raw[..8]);
    }
}
