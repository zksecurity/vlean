//! Unified multilinear equality, cyclic rotation, and Mobius-equality evaluation AIR (`EqPolyAir`),
//! plus the shared `ChallengeVecLookupBus` binding every evaluation directly to transcript challenges.
//!
//! Evaluates in a single 1-bit-per-row forward pass (all constraints degree <= 3):
//! - `eq_mle(u, r)` (`is_mobius == 0`)
//! - `rot_cube(u, r)` simultaneously alongside `eq_mle(u, r)` via the exact 3-state forward
//!   recurrence (`eq' = eq * eq_k`, `rot' = rot * eq_k + carry * (u_k - u_k * r_k)`,
//!   `carry' = carry * (r_k - u_k * r_k)`),
//!   returning `(eq, rot + carry)` on `is_last == 1` (matches `vlean_zk_verify::params::eval_eq_rot_cube`
//!   bit-for-bit!).
//! - `mobius_eq_mle(u, alpha)` (`is_mobius == 1`, `step_k = 1 - 2*u_k - alpha_k + 3*u_k*alpha_k`,
//!   matches `vlean_zk_verify::params::eval_mobius_eq_mle` bit-for-bit!).

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit::primitives::bus::{PowerCheckerBus, PowerCheckerBusMessage};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{D_EF, EF, F};

use crate::{assert_ext_eq, ef_to_array, ext_add, ext_mul, ext_scale, ext_sub};

/// Shared challenge-vector IDs served on `ChallengeVecLookupBus`:
/// `(proof_idx, vec_id, idx, val[4])`.
pub const VEC_XI: usize = 0;
pub const VEC_R: usize = 1;
pub const VEC_U: usize = 2;
pub const VEC_WHIR_ALPHA: usize = 3;

/// Lookup bus serving `(proof_idx, vec_id, idx, val[4])` from transcript-consuming AIRs
/// (`ZkHeaderAndOpeningsAir` for `xi`, `LibraZeroCheckAir` for `r`,
/// `StackingMaskedSumcheckAir` for `u`, `ZkWhirSumcheckAir` for `whir_alpha`)
/// to `EqPolyAir`, `EqWrapBaseAir`, and `ZkWhirDriverAir`.
#[derive(Clone, Copy, Debug)]
pub struct ChallengeVecLookupBus(pub LookupBus);
impl ChallengeVecLookupBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Bus emitting completed `(proof_idx, tag, eval_id, len, is_mobius, u_vec_id, r_vec_id, u_offset,
/// r_is_bits, eq_out[4], rot_out[4])`.
#[derive(Clone, Copy, Debug)]
pub struct EqPolyResultBus(pub PermutationCheckBus);
impl EqPolyResultBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Lookup bus serving shared `(proof_idx, tag, eval_id, len, u_vec_id, r_vec_id, u_offset,
/// r_is_bits, eq_out[4], rot_out[4])` directly from `EqPolyAir` to `ZkStackingQAir`
/// (`tag = 1` for `eq_hi`, `tag = 2` for `(eq_lo, rot_lo)`).
#[derive(Clone, Copy, Debug)]
pub struct EqPolyLookupBus(pub LookupBus);
impl EqPolyLookupBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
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
    /// `0` = emit on `result_bus`; `1` = serve on `lookup_bus`.
    pub is_lookup_mode: T,
    pub emit_perm: T,
    pub num_lookups: T,

    /// Challenge-vector bindings for `u_k` (always looked up at `u_offset + bit_idx`) and `r_k`
    /// (looked up at `bit_idx` when `r_is_bits == 0`, or constrained as boolean bits reconstructing
    /// `eval_id = sum_{k} r_k[0] * 2^{u_offset + k}` when `r_is_bits == 1`).
    pub u_vec_id: T,
    pub r_vec_id: T,
    pub u_offset: T,
    pub r_is_bits: T,
    /// `is_first * r_is_bits` and `is_last * r_is_bits` (keeps all gates <= degree 3).
    pub is_first_bits: T,
    pub is_last_bits: T,
    pub pow2: T,
    pub prev_bits_acc: T,
    pub bits_acc: T,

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
    pub challenge_bus: ChallengeVecLookupBus,
    pub pow_bus: PowerCheckerBus,
    pub result_bus: EqPolyResultBus,
    pub lookup_bus: EqPolyLookupBus,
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

        for bit in [
            l.is_valid,
            l.is_first,
            l.is_last,
            l.is_cont,
            l.is_mobius,
            l.is_lookup_mode,
            l.emit_perm,
            l.r_is_bits,
            l.is_first_bits,
            l.is_last_bits,
        ] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.assert_eq(l.emit_perm, l.is_last * (AB::Expr::ONE - l.is_lookup_mode));
        builder.assert_eq(l.is_first_bits, l.is_first * l.r_is_bits);
        builder.assert_eq(l.is_last_bits, l.is_last * l.r_is_bits);
        builder.when(l.r_is_bits).assert_one(l.is_valid);
        builder
            .when(AB::Expr::ONE - l.is_last)
            .assert_zero(l.num_lookups);
        builder
            .when(AB::Expr::ONE - l.is_lookup_mode)
            .assert_zero(l.num_lookups);
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.bit_idx);

        // When r_is_bits == 1, enforce r_k is a boolean scalar bit reconstructing eval_id with 2^{u_offset} weight
        builder.when(l.r_is_bits).assert_bool(l.r_k[0]);
        for j in 1..D_EF {
            builder.when(l.r_is_bits).assert_zero(l.r_k[j]);
        }
        builder.when(l.is_first_bits).assert_zero(l.prev_bits_acc);
        builder
            .when(l.r_is_bits)
            .assert_eq(l.bits_acc, l.prev_bits_acc + l.r_k[0] * l.pow2);
        builder
            .when(l.is_last_bits)
            .assert_eq(l.bits_acc, l.eval_id);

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
            (n.u_vec_id, l.u_vec_id),
            (n.r_vec_id, l.r_vec_id),
            (n.u_offset, l.u_offset),
            (n.r_is_bits, l.r_is_bits),
        ] {
            builder.when_transition().when(n.is_cont).assert_eq(nv, lv);
        }
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.bit_idx, l.bit_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.pow2, l.pow2 * AB::Expr::TWO);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.prev_bits_acc, l.bits_acc);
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

        // Bind u_k and r_k (when r_is_bits == 0) directly to ChallengeVecLookupBus
        let mut um = Vec::with_capacity(3 + D_EF);
        um.push(l.proof_idx.into());
        um.push(l.u_vec_id.into());
        um.push(l.u_offset + l.bit_idx);
        um.extend(l.u_k.map(Into::into));
        self.challenge_bus.0.lookup_key(builder, um, l.is_valid);

        let mut rm = Vec::with_capacity(3 + D_EF);
        rm.push(l.proof_idx.into());
        rm.push(l.r_vec_id.into());
        rm.push(l.bit_idx.into());
        rm.extend(l.r_k.map(Into::into));
        self.challenge_bus
            .0
            .lookup_key(builder, rm, l.is_valid - l.r_is_bits);

        // Bind initial pow2 == 2^{u_offset} on PowerCheckerBus when r_is_bits == 1
        self.pow_bus.lookup_key(
            builder,
            PowerCheckerBusMessage {
                log: l.u_offset.into(),
                exp: l.pow2.into(),
            },
            l.is_first_bits,
        );

        // Emit completed `(proof_idx, tag, eval_id, len, is_mobius, u_vec_id, r_vec_id, u_offset,
        // r_is_bits, eq_acc, rot_acc + carry_acc)`
        let rot_final = ext_add(l.rot_acc.map(Into::into), l.carry_acc.map(Into::into));
        let mut msg = Vec::with_capacity(9 + 2 * D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.tag.into());
        msg.push(l.eval_id.into());
        msg.push(l.bit_idx + AB::Expr::ONE);
        msg.push(l.is_mobius.into());
        msg.push(l.u_vec_id.into());
        msg.push(l.r_vec_id.into());
        msg.push(l.u_offset.into());
        msg.push(l.r_is_bits.into());
        msg.extend(l.eq_acc.map(Into::into));
        msg.extend(rot_final.clone());
        self.result_bus.0.send(builder, msg, l.emit_perm);

        // Serve lookup keys on EqPolyLookupBus `(proof_idx, tag, eval_id, len, u_vec_id, r_vec_id,
        // u_offset, r_is_bits, eq_acc, rot_final)`
        let mut lmsg = Vec::with_capacity(8 + 2 * D_EF);
        lmsg.push(l.proof_idx.into());
        lmsg.push(l.tag.into());
        lmsg.push(l.eval_id.into());
        lmsg.push(l.bit_idx + AB::Expr::ONE);
        lmsg.push(l.u_vec_id.into());
        lmsg.push(l.r_vec_id.into());
        lmsg.push(l.u_offset.into());
        lmsg.push(l.r_is_bits.into());
        lmsg.extend(l.eq_acc.map(Into::into));
        lmsg.extend(rot_final);
        self.lookup_bus
            .0
            .add_key_with_lookups(builder, lmsg, l.num_lookups);
    }
}

/// Witness for one `EqPolyAir` evaluation.
#[derive(Clone, Debug)]
pub struct EqPolyWitness {
    pub proof_idx: usize,
    pub tag: usize,
    pub eval_id: usize,
    pub is_mobius: bool,
    pub u_vec_id: usize,
    pub r_vec_id: usize,
    pub u_offset: usize,
    pub r_is_bits: bool,
    /// `None` = emit on `result_bus`; `Some(mult)` = serve on `lookup_bus` with multiplicity `mult`.
    pub lookup_mult: Option<usize>,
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
        let mut pow2 = if w.r_is_bits {
            ensure!(w.u_offset < 31, "u_offset {} out of range", w.u_offset);
            F::from_u64(1u64 << w.u_offset)
        } else {
            F::ZERO
        };
        let mut bits_acc = F::ZERO;

        for k in 0..n {
            let is_first = k == 0;
            let is_last = k + 1 == n;
            let uk = w.u[k];
            let rk = w.r[k];
            let urk = uk * rk;
            let eq_k = EF::ONE - uk - rk + urk.double();
            let step_k = if w.is_mobius { eq_k + urk - uk } else { eq_k };
            let prev_eq = eq_acc;
            let prev_rot = rot_acc;
            let prev_carry = carry_acc;
            eq_acc = prev_eq * step_k;
            rot_acc = prev_rot * step_k + prev_carry * (uk - urk);
            carry_acc = prev_carry * (rk - urk);

            let prev_bits_acc = bits_acc;
            if w.r_is_bits {
                let r_arr = ef_to_array(rk);
                ensure!(
                    (r_arr[0] == F::ZERO || r_arr[0] == F::ONE)
                        && r_arr[1] == F::ZERO
                        && r_arr[2] == F::ZERO
                        && r_arr[3] == F::ZERO,
                    "EqPolyWitness r_is_bits requires boolean scalar r_k"
                );
                bits_acc += r_arr[0] * pow2;
            }
            if is_last && w.r_is_bits {
                ensure!(
                    bits_acc == F::from_usize(w.eval_id),
                    "EqPolyWitness r_is_bits mismatch: reconstructed {bits_acc:?} != eval_id {}",
                    w.eval_id
                );
            }

            let is_lookup_mode = w.lookup_mult.is_some();
            let emit_perm = is_last && !is_lookup_mode;
            let num_lookups = if is_last {
                w.lookup_mult.unwrap_or(0)
            } else {
                0
            };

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
                is_lookup_mode: F::from_bool(is_lookup_mode),
                emit_perm: F::from_bool(emit_perm),
                num_lookups: F::from_usize(num_lookups),
                u_vec_id: F::from_usize(w.u_vec_id),
                r_vec_id: F::from_usize(w.r_vec_id),
                u_offset: F::from_usize(w.u_offset),
                r_is_bits: F::from_bool(w.r_is_bits),
                is_first_bits: F::from_bool(is_first && w.r_is_bits),
                is_last_bits: F::from_bool(is_last && w.r_is_bits),
                pow2,
                prev_bits_acc,
                bits_acc,
                u_k: ef_to_array(uk),
                r_k: ef_to_array(rk),
                ur_k: ef_to_array(urk),
                step_k: ef_to_array(step_k),
                prev_eq: ef_to_array(prev_eq),
                eq_acc: ef_to_array(eq_acc),
                prev_rot: ef_to_array(prev_rot),
                rot_acc: ef_to_array(rot_acc),
                prev_carry: ef_to_array(prev_carry),
                carry_acc: ef_to_array(carry_acc),
            });
            pow2 = pow2.double();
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
            r.is_lookup_mode,
            r.emit_perm,
            r.num_lookups,
            r.u_vec_id,
            r.r_vec_id,
            r.u_offset,
            r.r_is_bits,
            r.is_first_bits,
            r.is_last_bits,
            r.pow2,
            r.prev_bits_acc,
            r.bits_acc,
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
    use vlean_zk_verify::params::{eval_eq_mle, eval_eq_rot_cube, eval_mobius_eq_mle};

    use super::*;

    #[test]
    fn test_eq_poly_air_matches_native_eq_rot_and_mobius() {
        let mut rng = os_rng().expect("os rng");
        let u: Vec<EF> = (0..12).map(|_| random_ef(&mut rng)).collect();
        let r: Vec<EF> = (0..12).map(|_| random_ef(&mut rng)).collect();

        let (exp_eq, exp_rot) = eval_eq_rot_cube(&u, &r);
        let exp_mob = eval_mobius_eq_mle(&u, &r);
        assert_eq!(exp_eq, eval_eq_mle(&u, &r));

        // Also test r_is_bits mode (`eq_hi` at u_offset = 7, slice_row = 5 << 7 = 640)
        let slice_row = 5usize << 7;
        let bits: Vec<EF> = (7..12)
            .map(|j| EF::from_bool(((slice_row >> j) & 1) == 1))
            .collect();
        let exp_hi = eval_eq_mle(&u[7..12], &bits);

        let (trace, outs) = generate_eq_poly_trace(
            &[
                EqPolyWitness {
                    proof_idx: 0,
                    tag: 0,
                    eval_id: 0,
                    is_mobius: false,
                    u_vec_id: VEC_U,
                    r_vec_id: VEC_R,
                    u_offset: 0,
                    r_is_bits: false,
                    lookup_mult: None,
                    u: u.clone(),
                    r: r.clone(),
                },
                EqPolyWitness {
                    proof_idx: 0,
                    tag: 3,
                    eval_id: 1,
                    is_mobius: true,
                    u_vec_id: VEC_U,
                    r_vec_id: VEC_WHIR_ALPHA,
                    u_offset: 0,
                    r_is_bits: false,
                    lookup_mult: None,
                    u: u.clone(),
                    r,
                },
                EqPolyWitness {
                    proof_idx: 0,
                    tag: 1,
                    eval_id: slice_row,
                    is_mobius: false,
                    u_vec_id: VEC_U,
                    r_vec_id: 0,
                    u_offset: 7,
                    r_is_bits: true,
                    lookup_mult: Some(3),
                    u: u[7..12].to_vec(),
                    r: bits,
                },
            ],
            32,
        )
        .expect("trace");
        assert_eq!(outs[0], (exp_eq, exp_rot));
        assert_eq!(outs[1].0, exp_mob);
        assert_eq!(outs[2].0, exp_hi);

        let air = EqPolyAir {
            challenge_bus: ChallengeVecLookupBus::new(0),
            pow_bus: PowerCheckerBus::new(1),
            result_bus: EqPolyResultBus::new(2),
            lookup_bus: EqPolyLookupBus::new(3),
        };
        let air_ref: AirRef<SC> = Arc::new(air);
        let h = trace.height();
        let air_vk = extract_air_vk(0, &air_ref, h, h, (2 * h).max(128), None).expect("extract");

        for row in 0..h {
            let vals = eval_row_base_raw(
                &air_vk,
                &[],
                &trace.values,
                &[],
                row,
                (row + 1) % h,
                F::from_bool(row == 0),
                F::from_bool(row + 1 == h),
                F::from_bool(row + 1 < h),
            );
            for (ci, &cid) in air_vk.constraints.iter().enumerate() {
                assert_eq!(vals[cid], F::ZERO, "constraint {ci} failed at row {row}");
            }
        }
    }
}
