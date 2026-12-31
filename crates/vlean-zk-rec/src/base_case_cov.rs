//! BaseCase mask covector generator AIR (`additive_mask_eval_covector` & `switch_mask_covector`).
//!
//! Generates geometric power streams `term_next = term * point` (degree 2) and emits each
//! `(proof_idx, poly_id, coeff_idx, cov_val)` contribution directly onto `BaseCaseTargetTermBus`
//! (matching `BaseCaseTargetAir`: `poly_id = 0` for source `f*`, `poly_id = 1 + mask_id` for mask
//! `mask_id`).

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{D_EF, EF, F};

use crate::{assert_ext_eq, base_case_target::BaseCaseTargetTermBus, ef_to_array, ext_mul};

/// Bus receiving authenticated geometric stream headers
/// `(proof_idx, poly_id, start_coeff_idx, len, init_term[4], point[4])` from `ZkWhirDriverAir`.
#[derive(Clone, Copy, Debug)]
pub struct CovectorStartBus(pub PermutationCheckBus);
impl CovectorStartBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct BaseCaseCovectorCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    /// `0` = source `f*`, `1 + mask_id` = blinded mask `mask_id`.
    pub poly_id: T,
    pub start_coeff_idx: T,
    pub coeff_idx: T,
    pub step_idx: T,
    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,
    /// Authenticated starting term `init_term` carried to `is_last` for `CovectorStartBus`.
    pub init_term: [T; D_EF],
    /// Constant multiplier `point` for this geometric stream (`r_j`, `z0`, or `zi`).
    pub point: [T; D_EF],
    /// Current term `init * point^{step}`, emitted to `BaseCaseTargetTermBus`.
    pub cur_term: [T; D_EF],
    /// Next term `cur_term * point` (degree 2).
    pub next_term: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct BaseCaseCovectorAir {
    pub start_bus: CovectorStartBus,
    pub term_bus: BaseCaseTargetTermBus,
}

impl BaseAir<F> for BaseCaseCovectorAir {
    fn width(&self) -> usize {
        BaseCaseCovectorCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for BaseCaseCovectorAir {}
impl PartitionedBaseAir<F> for BaseCaseCovectorAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for BaseCaseCovectorAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &BaseCaseCovectorCols<AB::Var> = (*loc).borrow();
            let nr: &BaseCaseCovectorCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.step_idx);
        builder
            .when(l.is_first)
            .assert_eq(l.coeff_idx, l.start_coeff_idx);
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.cur_term.map(Into::into),
            l.init_term.map(Into::into),
        );

        // Geometric step: next_term == cur_term * point (degree 3 with is_valid)
        let prod = ext_mul(l.cur_term.map(Into::into), l.point.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.next_term.map(Into::into),
            prod,
        );

        // Stream continuation (all <= degree 3)
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_zero(l.is_last);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.poly_id, l.poly_id);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.start_coeff_idx, l.start_coeff_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.coeff_idx, l.coeff_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.step_idx, l.step_idx + AB::Expr::ONE);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.init_term.map(Into::into),
            l.init_term.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.point.map(Into::into),
            l.point.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.cur_term.map(Into::into),
            l.next_term.map(Into::into),
        );
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        let mut smsg = Vec::with_capacity(4 + 2 * D_EF);
        smsg.push(l.proof_idx.into());
        smsg.push(l.poly_id.into());
        smsg.push(l.start_coeff_idx.into());
        smsg.push(l.step_idx + AB::Expr::ONE);
        smsg.extend(l.init_term.map(Into::into));
        smsg.extend(l.point.map(Into::into));
        self.start_bus.0.receive(builder, smsg, l.is_last);

        let mut msg = Vec::with_capacity(3 + D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.poly_id.into());
        msg.push(l.coeff_idx.into());
        msg.extend(l.cur_term.map(Into::into));
        self.term_bus.0.send(builder, msg, l.is_valid);
    }
}

/// One geometric covector stream starting at `(proof_idx, poly_id, start_coeff_idx, init_term)`.
#[derive(Clone, Debug)]
pub struct CovectorStream {
    pub proof_idx: usize,
    /// `0` = source `f*`, `1 + mask_id` = blinded mask `mask_id`.
    pub poly_id: usize,
    pub start_coeff_idx: usize,
    pub init_term: EF,
    pub point: EF,
    pub len: usize,
}

/// Typed covector term `(proof_idx, poly_id, coeff_idx, cov_val)` matching `BaseCaseTargetTermBus`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CovectorTerm {
    pub proof_idx: usize,
    pub poly_id: usize,
    pub coeff_idx: usize,
    pub cov_val: EF,
}

pub fn generate_covector_trace(
    streams: &[CovectorStream],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<CovectorTerm>)> {
    let mut rows: Vec<BaseCaseCovectorCols<F>> = Vec::new();
    let mut emitted = Vec::new();

    for st in streams {
        ensure!(st.len >= 1, "empty covector stream");
        let mut cur = st.init_term;
        for step in 0..st.len {
            let next = cur * st.point;
            emitted.push(CovectorTerm {
                proof_idx: st.proof_idx,
                poly_id: st.poly_id,
                coeff_idx: st.start_coeff_idx + step,
                cov_val: cur,
            });
            rows.push(BaseCaseCovectorCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(st.proof_idx),
                poly_id: F::from_usize(st.poly_id),
                start_coeff_idx: F::from_usize(st.start_coeff_idx),
                coeff_idx: F::from_usize(st.start_coeff_idx + step),
                step_idx: F::from_usize(step),
                is_first: F::from_bool(step == 0),
                is_last: F::from_bool(step + 1 == st.len),
                is_cont: F::from_bool(step > 0),
                init_term: ef_to_array(st.init_term),
                point: ef_to_array(st.point),
                cur_term: ef_to_array(cur),
                next_term: ef_to_array(next),
            });
            cur = next;
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, BaseCaseCovectorCols::default());
    let width = BaseCaseCovectorCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.poly_id,
            r.start_coeff_idx,
            r.coeff_idx,
            r.step_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
        ]);
        flat.extend_from_slice(&r.init_term);
        flat.extend_from_slice(&r.point);
        flat.extend_from_slice(&r.cur_term);
        flat.extend_from_slice(&r.next_term);
    }
    Ok((RowMajorMatrix::new(flat, width), emitted))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_ef, random_f},
    };
    use vlean_zk_verify::params::{additive_mask_eval_covector, dot_ef, switch_mask_covector};

    use super::*;

    #[test]
    fn test_base_case_covector_two_children_matches_native() {
        let mut rng = os_rng().expect("os rng");
        let msg_len = 128usize;
        let r_len = 3usize;
        let mut streams = Vec::new();
        let mut ref_by_proof: Vec<(Vec<EF>, Vec<EF>, Vec<EF>, Vec<EF>)> = Vec::new();

        // Two distinct child proofs sharing the exact same mask indices (`poly_id = 1` and `poly_id = 6`)
        for proof_idx in 0..2usize {
            let rs: Vec<EF> = (0..4).map(|_| random_ef(&mut rng)).collect();
            let scale = random_ef(&mut rng);
            let z0 = random_ef(&mut rng);
            let gamma = random_ef(&mut rng);
            let zs: Vec<F> = (0..r_len).map(|_| random_f(&mut rng)).collect();
            let xi0: Vec<EF> = (0..32).map(|_| random_ef(&mut rng)).collect();
            let xi5: Vec<EF> = (0..(r_len + 1)).map(|_| random_ef(&mut rng)).collect();

            // poly_id = 1 + 0 = 1 (Libra mask 0)
            for (j, &rj) in rs.iter().enumerate() {
                streams.push(CovectorStream {
                    proof_idx,
                    poly_id: 1,
                    start_coeff_idx: j * 8,
                    init_term: scale,
                    point: rj,
                    len: 8,
                });
            }
            // poly_id = 1 + 5 = 6 (Code-switch mask 5)
            streams.push(CovectorStream {
                proof_idx,
                poly_id: 6,
                start_coeff_idx: 0,
                init_term: gamma * z0.exp_u64(msg_len as u64),
                point: z0,
                len: r_len + 1,
            });
            for (&zi, gp) in zs.iter().zip(gamma.powers().skip(2)) {
                streams.push(CovectorStream {
                    proof_idx,
                    poly_id: 6,
                    start_coeff_idx: 0,
                    init_term: gp * zi.exp_u64(msg_len as u64),
                    point: EF::from(zi),
                    len: r_len,
                });
            }
            let ref_m0: Vec<EF> = additive_mask_eval_covector(&rs, 7)
                .into_iter()
                .map(|x| x * scale)
                .collect();
            let ref_m5 = switch_mask_covector(msg_len, r_len, 1, z0, gamma, &zs);
            ref_by_proof.push((ref_m0, ref_m5, xi0, xi5));
        }

        let (trace, emitted) = generate_covector_trace(&streams, 128).expect("trace");

        // Accumulate emitted terms per proof_idx and verify exact match with native accumulator
        for proof_idx in 0..2usize {
            let (ref ref_m0, ref ref_m5, ref xi0, ref xi5) = ref_by_proof[proof_idx];
            let mut got_m0 = vec![EF::ZERO; 32];
            let mut got_m5 = vec![EF::ZERO; r_len + 1];
            let mut streamed_dot = EF::ZERO;
            for t in emitted.iter().filter(|t| t.proof_idx == proof_idx) {
                if t.poly_id == 1 {
                    got_m0[t.coeff_idx] += t.cov_val;
                    streamed_dot += xi0[t.coeff_idx] * t.cov_val;
                } else if t.poly_id == 6 {
                    got_m5[t.coeff_idx] += t.cov_val;
                    streamed_dot += xi5[t.coeff_idx] * t.cov_val;
                } else {
                    panic!("unexpected poly_id {}", t.poly_id);
                }
            }
            assert_eq!(&got_m0, ref_m0);
            assert_eq!(&got_m5, ref_m5);
            assert_eq!(streamed_dot, dot_ef(xi0, ref_m0) + dot_ef(xi5, ref_m5));
        }

        let air = BaseCaseCovectorAir {
            start_bus: CovectorStartBus::new(0),
            term_bus: BaseCaseTargetTermBus::new(1),
        };
        let air_ref: AirRef<SC> = Arc::new(air);
        let h = trace.height();
        let air_vk = extract_air_vk(0, &air_ref, h, h, (2 * h).max(128), None).expect("extract");

        for r in 0..h {
            let vals = eval_row_base_raw(
                &air_vk,
                &[],
                &trace.values,
                &[],
                r,
                (r + 1) % h,
                F::from_bool(r == 0),
                F::from_bool(r + 1 == h),
                F::from_bool(r + 1 < h),
            );
            for (ci, &cid) in air_vk.constraints.iter().enumerate() {
                assert_eq!(vals[cid], F::ZERO, "constraint {ci} failed at row {r}");
            }
        }
    }
}
