//! BaseCase mask covector generator AIR (`additive_mask_eval_covector` & `switch_mask_covector`).
//!
//! Generates geometric power streams `term_next = term * point` (degree 2) and emits each
//! `(proof_idx, mask_id, coeff_idx, cov_val)` contribution onto `BaseCaseCovBus`, where
//! `BaseCaseTargetAir` accumulates `joint_mask_covs` matching native `verifier.rs:416-430`.
//!
//! Covers:
//! - `additive_mask_eval_covector(r, deg)` scaled by `scale` (`beta_base^k` for Libra/Stacking;
//!   `eps_r^{-1} * 2^{-k_whir * later_rounds}` for carried WHIR sumcheck evals): `r_j^0 .. r_j^deg`.
//! - `switch_mask_covector(msg_len, r_len, pad_len, z0, gamma, zs)` scaled by `2^{-k_whir * later_rounds}`:
//!   one stream for `z0` (`length r_len + pad_len`, starting at `scale * gamma * z0^{msg_len}`) and
//!   one stream per query `zi` (`length r_len`, starting at `scale * gamma^{i+2} * zi^{msg_len}`).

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

use crate::{assert_ext_eq, ef_to_array, ext_mul};

#[derive(Clone, Copy, Debug)]
pub struct BaseCaseCovBus(pub PermutationCheckBus);

impl BaseCaseCovBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct BaseCaseCovectorCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub mask_id: T,
    pub coeff_idx: T,
    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,
    /// Constant multiplier `point` for this geometric stream (`r_j`, `z0`, or `zi`).
    pub point: [T; D_EF],
    /// Current term `init * point^{step}`, emitted to `BaseCaseCovBus`.
    pub cur_term: [T; D_EF],
    /// Next term `cur_term * point` (degree 2).
    pub next_term: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct BaseCaseCovectorAir {
    pub cov_bus: BaseCaseCovBus,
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
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);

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
            .assert_zero(l.is_last);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.mask_id, l.mask_id);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.coeff_idx, l.coeff_idx + AB::Expr::ONE);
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

        let mut msg = Vec::with_capacity(3 + D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.mask_id.into());
        msg.push(l.coeff_idx.into());
        msg.extend(l.cur_term.map(Into::into));
        self.cov_bus.0.send(builder, msg, l.is_valid);
    }
}

/// One geometric covector stream starting at `(mask_id, start_coeff_idx, init_term)` of `len` terms.
#[derive(Clone, Debug)]
pub struct CovectorStream {
    pub proof_idx: usize,
    pub mask_id: usize,
    pub start_coeff_idx: usize,
    pub init_term: EF,
    pub point: EF,
    pub len: usize,
}

pub fn generate_covector_trace(
    streams: &[CovectorStream],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<(usize, usize, EF)>)> {
    let mut rows: Vec<BaseCaseCovectorCols<F>> = Vec::new();
    let mut emitted = Vec::new();

    for st in streams {
        ensure!(st.len >= 1, "empty covector stream");
        let mut cur = st.init_term;
        for step in 0..st.len {
            let next = cur * st.point;
            emitted.push((st.mask_id, st.start_coeff_idx + step, cur));
            rows.push(BaseCaseCovectorCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(st.proof_idx),
                mask_id: F::from_usize(st.mask_id),
                coeff_idx: F::from_usize(st.start_coeff_idx + step),
                is_first: F::from_bool(step == 0),
                is_last: F::from_bool(step + 1 == st.len),
                is_cont: F::from_bool(step > 0),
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
            r.mask_id,
            r.coeff_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
        ]);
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
    use vlean_zk_verify::params::{additive_mask_eval_covector, switch_mask_covector};

    use super::*;

    #[test]
    fn test_base_case_covector_matches_native_additive_and_switch() {
        let mut rng = os_rng().expect("os rng");
        let rs: Vec<EF> = (0..4).map(|_| random_ef(&mut rng)).collect();
        let scale = random_ef(&mut rng);
        let z0 = random_ef(&mut rng);
        let gamma = random_ef(&mut rng);
        let zs: Vec<F> = (0..3).map(|_| random_f(&mut rng)).collect();
        let msg_len = 128usize;
        let r_len = 3usize;

        let mut streams = Vec::new();
        // Mask 0: additive_mask_eval_covector(&rs, 7) * scale
        for (j, &rj) in rs.iter().enumerate() {
            streams.push(CovectorStream {
                proof_idx: 0,
                mask_id: 0,
                start_coeff_idx: j * 8,
                init_term: scale,
                point: rj,
                len: 8,
            });
        }
        // Mask 5: switch_mask_covector(msg_len, r_len, 1, z0, gamma, &zs)
        streams.push(CovectorStream {
            proof_idx: 0,
            mask_id: 5,
            start_coeff_idx: 0,
            init_term: gamma * z0.exp_u64(msg_len as u64),
            point: z0,
            len: r_len + 1,
        });
        for (&zi, gp) in zs.iter().zip(gamma.powers().skip(2)) {
            streams.push(CovectorStream {
                proof_idx: 0,
                mask_id: 5,
                start_coeff_idx: 0,
                init_term: gp * zi.exp_u64(msg_len as u64),
                point: EF::from(zi),
                len: r_len,
            });
        }

        let (trace, emitted) = generate_covector_trace(&streams, 64).expect("trace");

        // Compare accumulated emitted values against native `vlean-zk-verify` functions!
        let mut got_m0 = vec![EF::ZERO; 32];
        let mut got_m5 = vec![EF::ZERO; r_len + 1];
        for (mid, idx, val) in emitted {
            if mid == 0 {
                got_m0[idx] += val;
            } else {
                got_m5[idx] += val;
            }
        }
        let ref_m0: Vec<EF> = additive_mask_eval_covector(&rs, 7)
            .into_iter()
            .map(|x| x * scale)
            .collect();
        let ref_m5 = switch_mask_covector(msg_len, r_len, 1, z0, gamma, &zs);
        assert_eq!(got_m0, ref_m0);
        assert_eq!(got_m5, ref_m5);

        let air = BaseCaseCovectorAir {
            cov_bus: BaseCaseCovBus::new(0),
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
