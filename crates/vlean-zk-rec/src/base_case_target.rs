//! BaseCaseZkProof terminal joint-target accumulator AIR (`Construction 7.2`).
//!
//! Uses inner-product linearity:
//!   `<f*, W_final> + sum_id <xi*_id, sum_s cov_{id,s}> == sum_{poly, s, idx} coeff[poly, idx] * cov[poly, s, idx]`
//! to avoid any random-access memory staging table. Each row receives one `(poly_id, coeff_idx, cov_val)`
//! term (from `W_final` for `poly_id = 0` or `BaseCaseCovBus` for `poly_id = 1 + mask_id`), looks up
//! the transcript-observed blinded coefficient `coeff` on `BlindedCoeffLookupBus` (shared with
//! `BaseCaseSpotCheckAir`), accumulates `dot_acc = prev_dot_acc + coeff * cov_val` (degree 2),
//! and on `is_last == 1` enforces:
//!   `dot_acc == mu_g + gamma_fin * joint_target`
//! where `joint_target = claim + sum_{k >= 1} beta_base^k * extra_target[k]` matches native
//! `vlean_zk_verify::verifier` exactly (`carried_whir_masks` are already folded into `claim` with
//! no `beta_base` factor).

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{D_EF, EF, F};

use crate::{assert_ext_eq, ef_to_array, ext_add, ext_mul};

/// Shared lookup table of transcript-observed blinded coefficients `(proof_idx, poly_id, coeff_idx, val)`
/// consumed by both `BaseCaseTargetAir` (message prefix) and `BaseCaseSpotCheckAir` (message + randomness).
#[derive(Clone, Copy, Debug)]
pub struct BlindedCoeffLookupBus(pub LookupBus);

impl BlindedCoeffLookupBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct BaseCaseTargetTermBus(pub PermutationCheckBus);

impl BaseCaseTargetTermBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct BaseCaseTargetResultBus(pub PermutationCheckBus);

impl BaseCaseTargetResultBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct BaseCaseTargetCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    /// `0` = source `blinded_message`, `1 + mask_id` = `blinded_masks[mask_id].0`.
    pub poly_id: T,
    pub coeff_idx: T,
    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,

    pub coeff_val: [T; D_EF],
    pub cov_val: [T; D_EF],
    pub prev_dot_acc: [T; D_EF],
    pub dot_acc: [T; D_EF],

    /// Checked on `is_last == 1`: `dot_acc == mu_g + gamma_fin * joint_target`.
    pub mu_g: [T; D_EF],
    pub gamma_fin: [T; D_EF],
    pub joint_target: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct BaseCaseTargetAir {
    pub coeff_lookup_bus: BlindedCoeffLookupBus,
    pub term_bus: BaseCaseTargetTermBus,
    pub result_bus: BaseCaseTargetResultBus,
}

impl BaseAir<F> for BaseCaseTargetAir {
    fn width(&self) -> usize {
        BaseCaseTargetCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for BaseCaseTargetAir {}
impl PartitionedBaseAir<F> for BaseCaseTargetAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for BaseCaseTargetAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &BaseCaseTargetCols<AB::Var> = (*loc).borrow();
            let nr: &BaseCaseTargetCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);

        let zero_ef = [
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_dot_acc.map(Into::into),
            zero_ef,
        );

        // Linear inner-product accumulation step (degree 3 with is_valid)
        let step = ext_add(
            l.prev_dot_acc.map(Into::into),
            ext_mul(l.coeff_val.map(Into::into), l.cov_val.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.dot_acc.map(Into::into),
            step,
        );

        // Terminal check: dot_acc == mu_g + gamma_fin * joint_target (degree 3)
        let rhs = ext_add(
            l.mu_g.map(Into::into),
            ext_mul(l.gamma_fin.map(Into::into), l.joint_target.map(Into::into)),
        );
        assert_ext_eq(&mut builder.when(l.is_last), l.dot_acc.map(Into::into), rhs);

        // Transitions across rows of one proof (all <= degree 3)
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
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_dot_acc.map(Into::into),
            l.dot_acc.map(Into::into),
        );
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        // Look up blinded coefficient in shared transcript-observed table
        let mut cmsg = Vec::with_capacity(3 + D_EF);
        cmsg.push(l.proof_idx.into());
        cmsg.push(l.poly_id.into());
        cmsg.push(l.coeff_idx.into());
        cmsg.extend(l.coeff_val.map(Into::into));
        self.coeff_lookup_bus
            .0
            .lookup_key(builder, cmsg, l.is_valid);

        // Receive covector term `(proof_idx, poly_id, coeff_idx, cov_val)`
        let mut tmsg = Vec::with_capacity(3 + D_EF);
        tmsg.push(l.proof_idx.into());
        tmsg.push(l.poly_id.into());
        tmsg.push(l.coeff_idx.into());
        tmsg.extend(l.cov_val.map(Into::into));
        self.term_bus.0.receive(builder, tmsg, l.is_valid);

        // Emit verified terminal equation record on `is_last == 1`
        let mut rmsg = Vec::with_capacity(1 + 3 * D_EF);
        rmsg.push(l.proof_idx.into());
        rmsg.extend(l.mu_g.map(Into::into));
        rmsg.extend(l.gamma_fin.map(Into::into));
        rmsg.extend(l.joint_target.map(Into::into));
        self.result_bus.0.send(builder, rmsg, l.is_last);
    }
}

/// Witness for one proof's BaseCase terminal joint-target check.
#[derive(Clone, Debug)]
pub struct BaseCaseTargetWitness {
    pub proof_idx: usize,
    /// `(poly_id, coeff_idx, coeff_val, cov_val)` for every linear covector term.
    pub terms: Vec<(usize, usize, EF, EF)>,
    pub mu_g: EF,
    pub gamma_fin: EF,
    pub joint_target: EF,
}

pub fn generate_base_case_target_trace(
    witnesses: &[BaseCaseTargetWitness],
    min_height: usize,
) -> Result<RowMajorMatrix<F>> {
    let mut rows: Vec<BaseCaseTargetCols<F>> = Vec::new();
    for w in witnesses {
        ensure!(!w.terms.is_empty(), "empty base-case target terms");
        let mut acc = EF::ZERO;
        let len = w.terms.len();
        for (i, &(poly_id, coeff_idx, coeff_val, cov_val)) in w.terms.iter().enumerate() {
            let prev = acc;
            acc = prev + coeff_val * cov_val;
            let is_last = i + 1 == len;
            if is_last {
                ensure!(
                    acc == w.mu_g + w.gamma_fin * w.joint_target,
                    "BaseCaseTargetAir joint target mismatch for proof {}",
                    w.proof_idx
                );
            }
            rows.push(BaseCaseTargetCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                poly_id: F::from_usize(poly_id),
                coeff_idx: F::from_usize(coeff_idx),
                is_first: F::from_bool(i == 0),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(i > 0),
                coeff_val: ef_to_array(coeff_val),
                cov_val: ef_to_array(cov_val),
                prev_dot_acc: ef_to_array(prev),
                dot_acc: ef_to_array(acc),
                mu_g: ef_to_array(if is_last { w.mu_g } else { EF::ZERO }),
                gamma_fin: ef_to_array(if is_last { w.gamma_fin } else { EF::ZERO }),
                joint_target: ef_to_array(if is_last { w.joint_target } else { EF::ZERO }),
            });
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, BaseCaseTargetCols::default());
    let width = BaseCaseTargetCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.poly_id,
            r.coeff_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
        ]);
        for arr in [
            r.coeff_val,
            r.cov_val,
            r.prev_dot_acc,
            r.dot_acc,
            r.mu_g,
            r.gamma_fin,
            r.joint_target,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok(RowMajorMatrix::new(flat, width))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_ef},
    };
    use vlean_zk_verify::params::dot_ef;

    use super::*;

    #[test]
    fn test_base_case_target_linearity_and_tamper() {
        let mut rng = os_rng().expect("os rng");
        let f_star: Vec<EF> = (0..8).map(|_| random_ef(&mut rng)).collect();
        let w_final: Vec<EF> = (0..8).map(|_| random_ef(&mut rng)).collect();
        let xi_star: Vec<EF> = (0..4).map(|_| random_ef(&mut rng)).collect();
        // Two overlapping covector streams for mask 0 (simulating sum + eval covectors!)
        let cov_a: Vec<EF> = (0..4).map(|_| random_ef(&mut rng)).collect();
        let cov_b: Vec<EF> = (0..4).map(|_| random_ef(&mut rng)).collect();
        let cov_sum: Vec<EF> = cov_a
            .iter()
            .zip(cov_b.iter())
            .map(|(&a, &b)| a + b)
            .collect();

        let gamma_fin = random_ef(&mut rng);
        let joint_target = random_ef(&mut rng);
        let expected_lhs = dot_ef(&f_star, &w_final) + dot_ef(&xi_star, &cov_sum);
        let mu_g = expected_lhs - gamma_fin * joint_target;

        // Stream individual covector contributions without pre-merging cov_a + cov_b!
        let mut terms = Vec::new();
        for (i, (&c, &w)) in f_star.iter().zip(w_final.iter()).enumerate() {
            terms.push((0, i, c, w));
        }
        for (i, (&c, &w)) in xi_star.iter().zip(cov_a.iter()).enumerate() {
            terms.push((1, i, c, w));
        }
        for (i, (&c, &w)) in xi_star.iter().zip(cov_b.iter()).enumerate() {
            terms.push((1, i, c, w));
        }

        let trace = generate_base_case_target_trace(
            &[BaseCaseTargetWitness {
                proof_idx: 0,
                terms,
                mu_g,
                gamma_fin,
                joint_target,
            }],
            32,
        )
        .expect("trace");

        let air = BaseCaseTargetAir {
            coeff_lookup_bus: BlindedCoeffLookupBus::new(0),
            term_bus: BaseCaseTargetTermBus::new(1),
            result_bus: BaseCaseTargetResultBus::new(2),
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

        // Tamper with mu_g on final active row (row 15) -> fails terminal equation!
        let mut bad = trace.values.clone();
        let w = BaseCaseTargetCols::<u8>::width();
        let mu_g_off = 7 + 4 * D_EF;
        bad[15 * w + mu_g_off] += F::ONE;
        let vals = eval_row_base_raw(&air_vk, &[], &bad, &[], 15, 16, F::ZERO, F::ZERO, F::ONE);
        assert!(air_vk.constraints.iter().any(|&cid| vals[cid] != F::ZERO));
    }
}
