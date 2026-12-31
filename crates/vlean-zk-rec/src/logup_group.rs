//! Low-degree (degree <= 3) Committed LogUp group residual AIR.
//!
//! Processes one interaction per row using running `EF` accumulators:
//!   `prod_acc = prev_prod_acc * d`
//!   `num_acc  = prev_num_acc * d + nu * prev_prod_acc`
//! so that on the last row of a group `G` of any size (1..=8),
//!   `r_g = fr_g * prod_acc - num_acc`
//! equals `fr_G * prod_l d_l - sum_l nu_l * prod_{j != l} d_j` with maximum constraint degree 3,
//! and folds `rg_sum += gamma_rg_pow * r_g` and `fr_sum += fr_g` across all groups of an AIR.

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

use crate::{assert_ext_eq, ef_to_array, ext_add, ext_mul, ext_sub};

#[derive(Clone, Copy, Debug)]
pub struct LogUpInteractionInputBus(pub PermutationCheckBus);

impl LogUpInteractionInputBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Keyed fraction opening input bus: `(proof_idx, air_idx, group_idx, fr_g[0..4])`.
#[derive(Clone, Copy, Debug)]
pub struct LogUpFractionInputBus(pub PermutationCheckBus);

impl LogUpFractionInputBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct LogUpAirOutputBus(pub PermutationCheckBus);

impl LogUpAirOutputBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct CommittedLogUpGroupCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub air_idx: T,
    /// `1` when this AIR has zero LogUp groups (single sentinel row emitting `(0, 0)` with `num_groups = 0`).
    pub is_empty_air: T,
    pub group_idx: T,
    pub pos_in_group: T,
    pub is_first_in_air: T,
    pub is_last_in_air: T,
    pub is_first_in_group: T,
    pub is_last_in_group: T,
    /// `is_valid * (1 - is_first_in_group)` (precomputed boolean to keep transition checks <= deg 3).
    pub is_cont_group: T,
    /// `is_valid * (1 - is_first_in_air)` (precomputed boolean to keep transition checks <= deg 3).
    pub is_cont_air: T,

    pub d: [T; D_EF],
    pub nu: [T; D_EF],
    pub prev_prod_acc: [T; D_EF],
    pub prev_num_acc: [T; D_EF],
    pub prod_acc: [T; D_EF],
    pub num_acc: [T; D_EF],

    pub fr_g: [T; D_EF],
    pub r_g: [T; D_EF],
    pub gamma_rg: [T; D_EF],
    pub gamma_rg_pow: [T; D_EF],
    pub prev_rg_sum: [T; D_EF],
    pub prev_fr_sum: [T; D_EF],
    pub rg_sum_acc: [T; D_EF],
    pub fr_sum_acc: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct CommittedLogUpGroupAir {
    pub input_bus: LogUpInteractionInputBus,
    pub fraction_bus: LogUpFractionInputBus,
    pub output_bus: LogUpAirOutputBus,
}

impl BaseAir<F> for CommittedLogUpGroupAir {
    fn width(&self) -> usize {
        CommittedLogUpGroupCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for CommittedLogUpGroupAir {}
impl PartitionedBaseAir<F> for CommittedLogUpGroupAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for CommittedLogUpGroupAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &CommittedLogUpGroupCols<AB::Var> = (*loc).borrow();
            let nr: &CommittedLogUpGroupCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [
            l.is_valid,
            l.is_empty_air,
            l.is_first_in_air,
            l.is_last_in_air,
            l.is_first_in_group,
            l.is_last_in_group,
            l.is_cont_group,
            l.is_cont_air,
        ] {
            builder.assert_bool(bit);
        }

        // Physical row 0 must start fresh (never continue an uninitialized recurrence)
        builder.when_first_row().assert_zero(l.is_cont_group);
        builder.when_first_row().assert_zero(l.is_cont_air);

        // Exact definitions of helper booleans (degree 2)
        builder.assert_eq(
            l.is_cont_group,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_group),
        );
        builder.assert_eq(
            l.is_cont_air,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_air),
        );

        // Start/end flags require is_valid; air boundaries imply group boundaries;
        // empty-group AIR occupies one single row with group_idx = 0, pos_in_group = 0.
        builder.when(l.is_empty_air).assert_one(l.is_first_in_air);
        builder.when(l.is_empty_air).assert_one(l.is_last_in_air);
        builder.when(l.is_first_in_air).assert_one(l.is_valid);
        builder.when(l.is_last_in_air).assert_one(l.is_valid);
        builder.when(l.is_first_in_group).assert_one(l.is_valid);
        builder.when(l.is_last_in_group).assert_one(l.is_valid);
        builder
            .when(l.is_first_in_air)
            .assert_one(l.is_first_in_group);
        builder
            .when(l.is_last_in_air)
            .assert_one(l.is_last_in_group);
        builder.when(l.is_first_in_air).assert_zero(l.group_idx);
        builder
            .when(l.is_first_in_group)
            .assert_zero(l.pos_in_group);

        let one_ef = [
            AB::Expr::ONE,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        let zero_ef = [
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];

        // Group start: prev_prod_acc = 1, prev_num_acc = 0
        assert_ext_eq(
            &mut builder.when(l.is_first_in_group),
            l.prev_prod_acc.map(Into::into),
            one_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_group),
            l.prev_num_acc.map(Into::into),
            zero_ef.clone(),
        );

        // Group step (unconditional degree 2 when is_valid == 1 -> degree 3)
        let d = l.d.map(Into::into);
        let nu = l.nu.map(Into::into);
        let prev_p = l.prev_prod_acc.map(Into::into);
        let prev_n = l.prev_num_acc.map(Into::into);
        let next_p = ext_mul(prev_p.clone(), d.clone());
        let next_n = ext_add(ext_mul(prev_n, d), ext_mul(nu, prev_p));
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.prod_acc.map(Into::into),
            next_p,
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.num_acc.map(Into::into),
            next_n,
        );

        // Empty-group AIR row forces fr_g = 0, r_g = 0 so rg_sum_acc = fr_sum_acc = 0
        assert_ext_eq(
            &mut builder.when(l.is_empty_air),
            l.fr_g.map(Into::into),
            zero_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_empty_air),
            l.r_g.map(Into::into),
            zero_ef.clone(),
        );

        // Group end (non-empty AIR): r_g = fr_g * prod_acc - num_acc (degree 3)
        let r_g_expr = ext_sub(
            ext_mul(l.fr_g.map(Into::into), l.prod_acc.map(Into::into)),
            l.num_acc.map(Into::into),
        );
        let non_empty_group_end = l.is_last_in_group - l.is_empty_air;
        assert_ext_eq(
            &mut builder.when(non_empty_group_end.clone()),
            l.r_g.map(Into::into),
            r_g_expr,
        );

        // AIR start: prev_rg_sum = 0, prev_fr_sum = 0, gamma_rg_pow = 1
        assert_ext_eq(
            &mut builder.when(l.is_first_in_air),
            l.prev_rg_sum.map(Into::into),
            zero_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_air),
            l.prev_fr_sum.map(Into::into),
            zero_ef,
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_air),
            l.gamma_rg_pow.map(Into::into),
            one_ef,
        );

        // Fold rg_sum & fr_sum on group end, otherwise carry unchanged
        let rg_step = ext_add(
            l.prev_rg_sum.map(Into::into),
            ext_mul(l.gamma_rg_pow.map(Into::into), l.r_g.map(Into::into)),
        );
        let fr_step = ext_add(l.prev_fr_sum.map(Into::into), l.fr_g.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_last_in_group),
            l.rg_sum_acc.map(Into::into),
            rg_step,
        );
        assert_ext_eq(
            &mut builder.when(l.is_last_in_group),
            l.fr_sum_acc.map(Into::into),
            fr_step,
        );
        let mid_group = l.is_valid - l.is_last_in_group;
        assert_ext_eq(
            &mut builder.when(mid_group.clone()),
            l.rg_sum_acc.map(Into::into),
            l.prev_rg_sum.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(mid_group),
            l.fr_sum_acc.map(Into::into),
            l.prev_fr_sum.map(Into::into),
        );

        // Transitions between consecutive rows (all <= degree 3!)
        // Continuing same group: predecessor must be valid, not group end; carry indices & accumulators
        builder
            .when_transition()
            .when(n.is_cont_group)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_group)
            .assert_zero(l.is_last_in_group);
        builder
            .when_transition()
            .when(n.is_cont_group)
            .assert_eq(n.group_idx, l.group_idx);
        builder
            .when_transition()
            .when(n.is_cont_group)
            .assert_eq(n.pos_in_group, l.pos_in_group + AB::Expr::ONE);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_group),
            n.prev_prod_acc.map(Into::into),
            l.prod_acc.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_group),
            n.prev_num_acc.map(Into::into),
            l.num_acc.map(Into::into),
        );
        // Continuing same AIR: predecessor must be valid, not AIR end; keep proof_idx, air_idx, gamma_rg
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_zero(l.is_last_in_air);
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_eq(n.air_idx, l.air_idx);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_air),
            n.gamma_rg.map(Into::into),
            l.gamma_rg.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_air),
            n.prev_rg_sum.map(Into::into),
            l.rg_sum_acc.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_air),
            n.prev_fr_sum.map(Into::into),
            l.fr_sum_acc.map(Into::into),
        );
        // Within same group, gamma_rg_pow stays constant; on next group in same AIR, increment group_idx and multiply by gamma_rg
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_group),
            n.gamma_rg_pow.map(Into::into),
            l.gamma_rg_pow.map(Into::into),
        );
        let next_gpow = ext_mul(l.gamma_rg_pow.map(Into::into), l.gamma_rg.map(Into::into));
        // Note: `n.is_cont_air - n.is_cont_group` == 1 iff `n` starts a new group in the same AIR!
        let new_group_same_air = n.is_cont_air - n.is_cont_group;
        builder
            .when_transition()
            .when(new_group_same_air.clone())
            .assert_one(l.is_last_in_group);
        builder
            .when_transition()
            .when(new_group_same_air.clone())
            .assert_eq(n.group_idx, l.group_idx + AB::Expr::ONE);
        assert_ext_eq(
            &mut builder.when_transition().when(new_group_same_air),
            n.gamma_rg_pow.map(Into::into),
            next_gpow,
        );
        // If current row is valid and next row is not continuing the same AIR, current must end its AIR
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont_air)
            .assert_one(l.is_last_in_air);
        // On last row of table, any valid row must end its AIR
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last_in_air);

        // Bus interactions:
        // 1. Keyed interaction input `(proof_idx, air_idx, group_idx, pos_in_group, d, nu)` on non-empty valid rows
        let mut in_msg = Vec::with_capacity(4 + 2 * D_EF);
        in_msg.push(l.proof_idx.into());
        in_msg.push(l.air_idx.into());
        in_msg.push(l.group_idx.into());
        in_msg.push(l.pos_in_group.into());
        in_msg.extend(l.d.map(Into::into));
        in_msg.extend(l.nu.map(Into::into));
        self.input_bus
            .0
            .receive(builder, in_msg, l.is_valid - l.is_empty_air);

        // 2. Keyed fraction opening input `(proof_idx, air_idx, group_idx, fr_g)` on non-empty group ends
        let mut fr_msg = Vec::with_capacity(3 + D_EF);
        fr_msg.push(l.proof_idx.into());
        fr_msg.push(l.air_idx.into());
        fr_msg.push(l.group_idx.into());
        fr_msg.extend(l.fr_g.map(Into::into));
        self.fraction_bus
            .0
            .receive(builder, fr_msg, non_empty_group_end);

        // 3. Per-AIR output `(proof_idx, air_idx, num_groups, gamma_rg, rg_sum, fr_sum)` on AIR end
        let num_groups: AB::Expr = l.group_idx + AB::Expr::ONE - l.is_empty_air;
        let mut out_msg = Vec::with_capacity(3 + 3 * D_EF);
        out_msg.push(l.proof_idx.into());
        out_msg.push(l.air_idx.into());
        out_msg.push(num_groups);
        out_msg.extend(l.gamma_rg.map(Into::into));
        out_msg.extend(l.rg_sum_acc.map(Into::into));
        out_msg.extend(l.fr_sum_acc.map(Into::into));
        self.output_bus.0.send(builder, out_msg, l.is_last_in_air);
    }
}

/// Witness for one AIR's Committed LogUp groups.
#[derive(Clone, Debug)]
pub struct AirLogUpWitness {
    pub proof_idx: usize,
    pub air_idx: usize,
    pub gamma_rg: EF,
    /// Per group: `(fr_g, vec_of_(d, nu))`.
    pub groups: Vec<(EF, Vec<(EF, EF)>)>,
}

/// Generate padded power-of-two trace rows for `CommittedLogUpGroupAir`.
pub fn generate_logup_group_trace(
    witnesses: &[AirLogUpWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<(EF, EF)>)> {
    let mut rows: Vec<CommittedLogUpGroupCols<F>> = Vec::new();
    let mut outputs = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        if w.groups.is_empty() {
            rows.push(CommittedLogUpGroupCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                air_idx: F::from_usize(w.air_idx),
                is_empty_air: F::ONE,
                group_idx: F::ZERO,
                pos_in_group: F::ZERO,
                is_first_in_air: F::ONE,
                is_last_in_air: F::ONE,
                is_first_in_group: F::ONE,
                is_last_in_group: F::ONE,
                is_cont_group: F::ZERO,
                is_cont_air: F::ZERO,
                d: ef_to_array(EF::ZERO),
                nu: ef_to_array(EF::ZERO),
                prev_prod_acc: ef_to_array(EF::ONE),
                prev_num_acc: ef_to_array(EF::ZERO),
                prod_acc: ef_to_array(EF::ZERO),
                num_acc: ef_to_array(EF::ZERO),
                fr_g: ef_to_array(EF::ZERO),
                r_g: ef_to_array(EF::ZERO),
                gamma_rg: ef_to_array(w.gamma_rg),
                gamma_rg_pow: ef_to_array(EF::ONE),
                prev_rg_sum: ef_to_array(EF::ZERO),
                prev_fr_sum: ef_to_array(EF::ZERO),
                rg_sum_acc: ef_to_array(EF::ZERO),
                fr_sum_acc: ef_to_array(EF::ZERO),
            });
            outputs.push((EF::ZERO, EF::ZERO));
            continue;
        }
        let mut rg_sum = EF::ZERO;
        let mut fr_sum = EF::ZERO;
        let mut gpow = EF::ONE;
        let mut first_in_air = true;
        let num_groups = w.groups.len();

        for (gi, (fr_g, items)) in w.groups.iter().enumerate() {
            ensure!(!items.is_empty(), "empty LogUp group {gi}");
            let mut prod_acc = EF::ONE;
            let mut num_acc = EF::ZERO;
            let is_last_group = gi + 1 == num_groups;

            for (ii, &(d, nu)) in items.iter().enumerate() {
                let first_in_group = ii == 0;
                let last_in_group = ii + 1 == items.len();
                let last_in_air = is_last_group && last_in_group;
                let prev_prod = prod_acc;
                let prev_num = num_acc;
                prod_acc = prev_prod * d;
                num_acc = prev_num * d + nu * prev_prod;

                let r_g = if last_in_group {
                    *fr_g * prod_acc - num_acc
                } else {
                    EF::ZERO
                };
                let prev_rg = rg_sum;
                let prev_fr = fr_sum;
                if last_in_group {
                    rg_sum = prev_rg + gpow * r_g;
                    fr_sum = prev_fr + *fr_g;
                }

                rows.push(CommittedLogUpGroupCols {
                    is_valid: F::ONE,
                    proof_idx: F::from_usize(w.proof_idx),
                    air_idx: F::from_usize(w.air_idx),
                    is_empty_air: F::ZERO,
                    group_idx: F::from_usize(gi),
                    pos_in_group: F::from_usize(ii),
                    is_first_in_air: F::from_bool(first_in_air),
                    is_last_in_air: F::from_bool(last_in_air),
                    is_first_in_group: F::from_bool(first_in_group),
                    is_last_in_group: F::from_bool(last_in_group),
                    is_cont_group: F::from_bool(!first_in_group),
                    is_cont_air: F::from_bool(!first_in_air),
                    d: ef_to_array(d),
                    nu: ef_to_array(nu),
                    prev_prod_acc: ef_to_array(prev_prod),
                    prev_num_acc: ef_to_array(prev_num),
                    prod_acc: ef_to_array(prod_acc),
                    num_acc: ef_to_array(num_acc),
                    fr_g: ef_to_array(if last_in_group { *fr_g } else { EF::ZERO }),
                    r_g: ef_to_array(r_g),
                    gamma_rg: ef_to_array(w.gamma_rg),
                    gamma_rg_pow: ef_to_array(gpow),
                    prev_rg_sum: ef_to_array(prev_rg),
                    prev_fr_sum: ef_to_array(prev_fr),
                    rg_sum_acc: ef_to_array(rg_sum),
                    fr_sum_acc: ef_to_array(fr_sum),
                });
                first_in_air = false;
            }
            gpow *= w.gamma_rg;
        }
        outputs.push((rg_sum, fr_sum));
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, CommittedLogUpGroupCols::default());
    let width = CommittedLogUpGroupCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.air_idx,
            r.is_empty_air,
            r.group_idx,
            r.pos_in_group,
            r.is_first_in_air,
            r.is_last_in_air,
            r.is_first_in_group,
            r.is_last_in_group,
            r.is_cont_group,
            r.is_cont_air,
        ]);
        for arr in [
            r.d,
            r.nu,
            r.prev_prod_acc,
            r.prev_num_acc,
            r.prod_acc,
            r.num_acc,
            r.fr_g,
            r.r_g,
            r.gamma_rg,
            r.gamma_rg_pow,
            r.prev_rg_sum,
            r.prev_fr_sum,
            r.rg_sum_acc,
            r.fr_sum_acc,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok((RowMajorMatrix::new(flat, width), outputs))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use p3_field::Field;
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_ef},
    };

    use super::*;

    #[test]
    fn test_committed_logup_group_air_size_1_to_8_and_tamper() {
        let mut rng = os_rng().expect("os rng");
        let gamma_rg = random_ef(&mut rng);

        // Build groups of sizes 1, 3, and 8 with exact `fr_g = sum nu_i / d_i` and one non-zero R_G!
        let mut groups = Vec::new();
        let mut expected_rg_sum = EF::ZERO;
        let mut expected_fr_sum = EF::ZERO;
        let mut gpow = EF::ONE;

        for (gi, sz) in [1usize, 3, 8].into_iter().enumerate() {
            let items: Vec<(EF, EF)> = (0..sz)
                .map(|_| (random_ef(&mut rng), random_ef(&mut rng)))
                .collect();
            let mut fr_g = EF::ZERO;
            for &(d, nu) in &items {
                fr_g += nu * d.inverse();
            }
            if gi == 1 {
                fr_g += EF::ONE; // intentionally non-zero residual to test R_G arithmetic!
            }
            // Reference formula `eval_group_rg`: fr_g * prod d_l - sum nu_l * prod_{j!=l} d_j
            let mut prod_all = EF::ONE;
            for &(d, _) in &items {
                prod_all *= d;
            }
            let mut rhs = EF::ZERO;
            for i in 0..sz {
                let mut t = items[i].1;
                for j in 0..sz {
                    if j != i {
                        t *= items[j].0;
                    }
                }
                rhs += t;
            }
            let rg_ref = fr_g * prod_all - rhs;
            expected_rg_sum += gpow * rg_ref;
            expected_fr_sum += fr_g;
            gpow *= gamma_rg;
            groups.push((fr_g, items));
        }

        let (trace, outputs) = generate_logup_group_trace(
            &[
                AirLogUpWitness {
                    proof_idx: 0,
                    air_idx: 7,
                    gamma_rg,
                    groups,
                },
                AirLogUpWitness {
                    proof_idx: 0,
                    air_idx: 8,
                    gamma_rg,
                    groups: vec![],
                },
            ],
            32,
        )
        .expect("trace");
        assert_eq!(outputs[0], (expected_rg_sum, expected_fr_sum));
        assert_eq!(outputs[1], (EF::ZERO, EF::ZERO));

        let air = CommittedLogUpGroupAir {
            input_bus: LogUpInteractionInputBus::new(0),
            fraction_bus: LogUpFractionInputBus::new(1),
            output_bus: LogUpAirOutputBus::new(2),
        };
        let air_ref: AirRef<SC> = Arc::new(air);
        let h = trace.height();
        let air_vk = extract_air_vk(0, &air_ref, h, h, (2 * h).max(128), None).expect("extract");
        assert!(air_vk.need_rot);

        // Honest trace satisfies all constraints on every row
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

        // Negative test: tampering with r_g on last row of size-8 group fails constraint!
        let mut bad = trace.values.clone();
        let w = CommittedLogUpGroupCols::<u8>::width();
        let last_row = 1 + 3 + 8 - 1;
        let rg_col_off = 12 + 7 * D_EF; // r_g starts after 12 scalars + 7 EF arrays
        bad[last_row * w + rg_col_off] += F::ONE;
        let vals = eval_row_base_raw(
            &air_vk,
            &[],
            &bad,
            &[],
            last_row,
            last_row + 1,
            F::ZERO,
            F::ZERO,
            F::ONE,
        );
        assert!(air_vk.constraints.iter().any(|&cid| vals[cid] != F::ZERO));
    }
}
