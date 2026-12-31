//! Unified multilinear equality, cyclic rotation, and Mobius-equality evaluation AIR (`EqPolyAir`).
//!
//! Evaluates in a single 1-bit-per-row forward pass (all constraints degree <= 3):
//! - `eq_mle(u, r)` (`is_mobius == 0`)
//! - `rot_cube(u, r)` simultaneously alongside `eq_mle(u, r)` via the exact 3-state forward
//!   recurrence:
//!     `eq'   = eq * eq_k`
//!     `rot'  = rot * eq_k + carry * (u_k - u_k * r_k)`
//!     `carry'= carry * (r_k - u_k * r_k)`
//!   returning `(eq, rot + carry)` on `is_last == 1` (matches `vlean_zk_verify::params::eval_eq_rot_cube`
//!   bit-for-bit!).
//! - `mobius_eq_mle(u, alpha)` (`is_mobius == 1`, `step_k = 1 - 2*u_k - alpha_k + 3*u_k*alpha_k`,
//!   matches `vlean_zk_verify::params::eval_mobius_eq_mle` bit-for-bit!).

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

use crate::{assert_ext_eq, ef_to_array, ext_add, ext_mul, ext_scale, ext_sub};

/// Bus emitting completed `(proof_idx, tag, eval_id, len, is_mobius, eq_out[4], rot_out[4])`.
#[derive(Clone, Copy, Debug)]
pub struct EqPolyResultBus(pub PermutationCheckBus);
impl EqPolyResultBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct EqPolyCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub tag: T,
    pub eval_id: T,
    pub bit_idx: T,
    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,
    /// `0` = standard `eq_mle` + `rot_cube`; `1` = `mobius_eq_mle`.
    pub is_mobius: T,

    pub u_k: [T; D_EF],
    pub r_k: [T; D_EF],
    /// `u_k * r_k` (degree 2)
    pub ur_k: [T; D_EF],
    /// `eq_k` (if `is_mobius == 0`) or `mobius_k` (if `is_mobius == 1`) (degree 2).
    pub step_k: [T; D_EF],

    pub prev_eq: [T; D_EF],
    pub eq_acc: [T; D_EF],
    pub prev_rot: [T; D_EF],
    pub rot_acc: [T; D_EF],
    pub prev_carry: [T; D_EF],
    pub carry_acc: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct EqPolyAir {
    pub result_bus: EqPolyResultBus,
}

impl BaseAir<F> for EqPolyAir {
    fn width(&self) -> usize {
        EqPolyCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for EqPolyAir {}
impl PartitionedBaseAir<F> for EqPolyAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for EqPolyAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &EqPolyCols<AB::Var> = (*loc).borrow();
            let nr: &EqPolyCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont, l.is_mobius] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.bit_idx);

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

        // Init on is_first: prev_eq = 1, prev_rot = 0, prev_carry = 1
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_eq.map(Into::into),
            one_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_rot.map(Into::into),
            zero_ef,
        );
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_carry.map(Into::into),
            one_ef.clone(),
        );

        let u = l.u_k.map(Into::into);
        let r = l.r_k.map(Into::into);
        let ur = l.ur_k.map(Into::into);
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            ur.clone(),
            ext_mul(u.clone(), r.clone()),
        );

        // step_k = (1 - u - r + 2*ur) + is_mobius * (ur - u) (degree 2!)
        let eq_k = ext_add(
            ext_sub(ext_sub(one_ef, u.clone()), r.clone()),
            ext_scale(ur.clone(), AB::Expr::TWO),
        );
        let mob_diff = ext_sub(ur.clone(), u.clone());
        let step_expr = ext_add(eq_k, ext_scale(mob_diff, l.is_mobius.into()));
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.step_k.map(Into::into),
            step_expr,
        );

        let step = l.step_k.map(Into::into);
        let stop_step = ext_sub(u, ur.clone()); // u_k * (1 - r_k)
        let carry_step = ext_sub(r, ur); // r_k * (1 - u_k)

        // All 3 recurrence updates are degree 3 (is_valid * degree-2 product)!
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.eq_acc.map(Into::into),
            ext_mul(l.prev_eq.map(Into::into), step.clone()),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.rot_acc.map(Into::into),
            ext_add(
                ext_mul(l.prev_rot.map(Into::into), step),
                ext_mul(l.prev_carry.map(Into::into), stop_step),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.carry_acc.map(Into::into),
            ext_mul(l.prev_carry.map(Into::into), carry_step),
        );

        // Transitions
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_zero(l.is_last);
        for (nv, lv) in [
            (n.proof_idx, l.proof_idx),
            (n.tag, l.tag),
            (n.eval_id, l.eval_id),
            (n.is_mobius, l.is_mobius),
        ] {
            builder.when_transition().when(n.is_cont).assert_eq(nv, lv);
        }
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.bit_idx, l.bit_idx + AB::Expr::ONE);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_eq.map(Into::into),
            l.eq_acc.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_rot.map(Into::into),
            l.rot_acc.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_carry.map(Into::into),
            l.carry_acc.map(Into::into),
        );
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        // Emit completed `(proof_idx, tag, eval_id, len = bit_idx + 1, is_mobius, eq_acc, rot_acc + carry_acc)`
        let rot_final = ext_add(l.rot_acc.map(Into::into), l.carry_acc.map(Into::into));
        let mut msg = Vec::with_capacity(5 + 2 * D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.tag.into());
        msg.push(l.eval_id.into());
        msg.push(l.bit_idx + AB::Expr::ONE);
        msg.push(l.is_mobius.into());
        msg.extend(l.eq_acc.map(Into::into));
        msg.extend(rot_final);
        self.result_bus.0.send(builder, msg, l.is_last);
    }
}

/// Witness for one `EqPolyAir` evaluation.
#[derive(Clone, Debug)]
pub struct EqPolyWitness {
    pub proof_idx: usize,
    pub tag: usize,
    pub eval_id: usize,
    pub is_mobius: bool,
    pub u: Vec<EF>,
    pub r: Vec<EF>,
}

/// Generate padded power-of-two trace for `EqPolyAir`, returning `(matrix, Vec<(eq, rot)>)`.
pub fn generate_eq_poly_trace(
    witnesses: &[EqPolyWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<(EF, EF)>)> {
    let mut rows: Vec<EqPolyCols<F>> = Vec::new();
    let mut outputs = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        ensure!(
            !w.u.is_empty() && w.u.len() == w.r.len(),
            "invalid EqPolyWitness len"
        );
        let n = w.u.len();
        let mut eq_acc = EF::ONE;
        let mut rot_acc = EF::ZERO;
        let mut carry_acc = EF::ONE;

        for k in 0..n {
            let is_first = k == 0;
            let is_last = k + 1 == n;
            let uk = w.u[k];
            let rk = w.r[k];
            let ur = uk * rk;
            let step_k = if w.is_mobius {
                (EF::ONE - uk.double()) * (EF::ONE - rk) + ur
            } else {
                ur + (EF::ONE - uk) * (EF::ONE - rk)
            };
            let prev_eq = eq_acc;
            let prev_rot = rot_acc;
            let prev_carry = carry_acc;
            eq_acc = prev_eq * step_k;
            rot_acc = prev_rot * step_k + prev_carry * (uk - ur);
            carry_acc = prev_carry * (rk - ur);

            rows.push(EqPolyCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                tag: F::from_usize(w.tag),
                eval_id: F::from_usize(w.eval_id),
                bit_idx: F::from_usize(k),
                is_first: F::from_bool(is_first),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(!is_first),
                is_mobius: F::from_bool(w.is_mobius),
                u_k: ef_to_array(uk),
                r_k: ef_to_array(rk),
                ur_k: ef_to_array(ur),
                step_k: ef_to_array(step_k),
                prev_eq: ef_to_array(prev_eq),
                eq_acc: ef_to_array(eq_acc),
                prev_rot: ef_to_array(prev_rot),
                rot_acc: ef_to_array(rot_acc),
                prev_carry: ef_to_array(prev_carry),
                carry_acc: ef_to_array(carry_acc),
            });
        }
        outputs.push((eq_acc, rot_acc + carry_acc));
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, EqPolyCols::default());
    let width = EqPolyCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.tag,
            r.eval_id,
            r.bit_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
            r.is_mobius,
        ]);
        for arr in [
            r.u_k,
            r.r_k,
            r.ur_k,
            r.step_k,
            r.prev_eq,
            r.eq_acc,
            r.prev_rot,
            r.rot_acc,
            r.prev_carry,
            r.carry_acc,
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
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_ef},
    };
    use vlean_zk_verify::params::{eval_eq_rot_cube, eval_mobius_eq_mle};

    use super::*;

    #[test]
    fn test_eq_poly_air_matches_eq_rot_cube_and_mobius() {
        let mut rng = os_rng().expect("os rng");
        let u1: Vec<EF> = (0..11).map(|_| random_ef(&mut rng)).collect();
        let r1: Vec<EF> = (0..11).map(|_| random_ef(&mut rng)).collect();
        let u2: Vec<EF> = (0..12).map(|_| random_ef(&mut rng)).collect();
        let a2: Vec<EF> = (0..12).map(|_| random_ef(&mut rng)).collect();

        let (trace, outs) = generate_eq_poly_trace(
            &[
                EqPolyWitness {
                    proof_idx: 0,
                    tag: 0,
                    eval_id: 0,
                    is_mobius: false,
                    u: u1.clone(),
                    r: r1.clone(),
                },
                EqPolyWitness {
                    proof_idx: 1,
                    tag: 1,
                    eval_id: 0,
                    is_mobius: true,
                    u: u2.clone(),
                    r: a2.clone(),
                },
            ],
            32,
        )
        .expect("trace");

        assert_eq!(outs[0], eval_eq_rot_cube(&u1, &r1));
        assert_eq!(outs[1].0, eval_mobius_eq_mle(&u2, &a2));

        let air = EqPolyAir {
            result_bus: EqPolyResultBus::new(0),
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
