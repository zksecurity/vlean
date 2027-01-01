//! `l_skip = 0` masked Stacking Reduction AIRs with sound `W_wrap` support:
//! - `StackingMaskedSumcheckAir`: `m_stack` degree-2 masked sumcheck rounds starting at
//!   `eps_stack * raw_stack_target + stacking_mu_tilde`, enforcing `eps_stack != 0`, and emitting
//!   `h_u_target = stack_claim - eps_stack * qw_at_u` for `BaseCaseTargetAir`.
//! - `EqWrapBaseAir`: computes `eq(u[..n], bits(h_eff))` and `eq(u[..n], 0)` in `n` bit steps
//!   (`wrap_delta = eq_h_eff - eq_0`) matching `vlean_zk_verify::params::eval_eq_index` bit-for-bit.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit::bus::{TranscriptBus, TranscriptBusMessage};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::{
    params::{eval_eq_index, interpolate_quadratic_at_012},
    transcript::{D_EF, EF, F},
};

use crate::{
    assert_ext_eq, ef_to_array,
    eq_eval::{ChallengeVecLookupBus, VEC_U},
    ext_add, ext_mul, ext_scale, ext_sub,
};

#[derive(Clone, Copy, Debug)]
pub struct StackingEndBus(pub PermutationCheckBus);

impl StackingEndBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct StackingMaskedSumcheckCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub round_idx: T,
    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,
    /// Transcript offset at start of this round, and carried start offset for the proof.
    pub tidx: T,
    pub tidx_start: T,
    /// Multiplicity of `(proof_idx, VEC_U, round_idx, u_j)` served on `ChallengeVecLookupBus`.
    pub u_num_lookups: T,

    pub cur_sum: [T; D_EF],
    pub next_sum: [T; D_EF],
    /// Monomial quadratic coeffs `c0, c1, c2` of `s(X) = c0 + c1*X + c2*X^2`.
    pub c0: [T; D_EF],
    pub c1: [T; D_EF],
    pub c2: [T; D_EF],
    /// Transcript-observed `[s(1), s(2)]`.
    pub s1: [T; D_EF],
    pub s2: [T; D_EF],
    /// Challenge `u_j` and `u_j^2`.
    pub u_j: [T; D_EF],
    pub u_j_sq: [T; D_EF],

    /// Initial & final masking bindings (`eps_stack != 0` enforced via `eps_stack_inv`).
    pub eps_stack: [T; D_EF],
    pub eps_stack_inv: [T; D_EF],
    pub raw_stack_target: [T; D_EF],
    pub stacking_mu_tilde: [T; D_EF],
    pub qw_at_u: [T; D_EF],
    pub h_u_target: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct StackingMaskedSumcheckAir {
    pub transcript_bus: TranscriptBus,
    pub challenge_bus: ChallengeVecLookupBus,
    pub end_bus: StackingEndBus,
}

impl BaseAir<F> for StackingMaskedSumcheckAir {
    fn width(&self) -> usize {
        StackingMaskedSumcheckCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for StackingMaskedSumcheckAir {}
impl PartitionedBaseAir<F> for StackingMaskedSumcheckAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for StackingMaskedSumcheckAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &StackingMaskedSumcheckCols<AB::Var> = (*loc).borrow();
            let nr: &StackingMaskedSumcheckCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.round_idx);
        builder.when(l.is_first).assert_eq(l.tidx, l.tidx_start);

        let one_ef = [
            AB::Expr::ONE,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        // Enforce eps_stack != 0 on first row (matches verifier.rs:227)
        let eps_prod = ext_mul(l.eps_stack.map(Into::into), l.eps_stack_inv.map(Into::into));
        assert_ext_eq(&mut builder.when(l.is_first), eps_prod, one_ef);

        // Initial sum: cur_sum == eps_stack * raw_stack_target + stacking_mu_tilde
        let init_sum = ext_add(
            ext_mul(
                l.eps_stack.map(Into::into),
                l.raw_stack_target.map(Into::into),
            ),
            l.stacking_mu_tilde.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.cur_sum.map(Into::into),
            init_sum,
        );

        // Quadratic consistency:
        //   s(0) + s(1) = 2*c0 + c1 + c2 == cur_sum
        //   s(1) = c0 + c1 + c2
        //   s(2) = c0 + 2*c1 + 4*c2
        let c0 = l.c0.map(Into::into);
        let c1 = l.c1.map(Into::into);
        let c2 = l.c2.map(Into::into);
        let s1_expr = ext_add(ext_add(c0.clone(), c1.clone()), c2.clone());
        let s0_plus_s1 = ext_add(c0.clone(), s1_expr.clone());
        let s2_expr = ext_add(
            c0.clone(),
            ext_add(
                ext_scale(c1.clone(), AB::Expr::TWO),
                ext_scale(c2.clone(), AB::Expr::from_u32(4)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            s0_plus_s1,
            l.cur_sum.map(Into::into),
        );
        assert_ext_eq(&mut builder.when(l.is_valid), s1_expr, l.s1.map(Into::into));
        assert_ext_eq(&mut builder.when(l.is_valid), s2_expr, l.s2.map(Into::into));

        // Evaluate s(u_j) = c0 + c1*u_j + c2*u_j^2 == next_sum
        let u_sq = ext_mul(l.u_j.map(Into::into), l.u_j.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.u_j_sq.map(Into::into),
            u_sq,
        );
        let next_expr = ext_add(
            c0,
            ext_add(
                ext_mul(c1, l.u_j.map(Into::into)),
                ext_mul(c2, l.u_j_sq.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.next_sum.map(Into::into),
            next_expr,
        );

        // Final check: h_u_target == next_sum - eps_stack * qw_at_u
        let h_u_expr = ext_sub(
            l.next_sum.map(Into::into),
            ext_mul(l.eps_stack.map(Into::into), l.qw_at_u.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_last),
            l.h_u_target.map(Into::into),
            h_u_expr,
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
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.round_idx, l.round_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_usize(3 * D_EF));
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.tidx_start, l.tidx_start);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.cur_sum.map(Into::into),
            l.next_sum.map(Into::into),
        );
        for (na, la) in [
            (n.eps_stack, l.eps_stack),
            (n.raw_stack_target, l.raw_stack_target),
            (n.stacking_mu_tilde, l.stacking_mu_tilde),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(n.is_cont),
                na.map(Into::into),
                la.map(Into::into),
            );
        }
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        // Consume s1, s2 (8 F observes) and u_j (4 F samples) directly from TranscriptBus
        for j in 0..D_EF {
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(j),
                    value: l.s1[j].into(),
                    is_sample: AB::Expr::ZERO,
                },
                l.is_valid,
            );
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(D_EF + j),
                    value: l.s2[j].into(),
                    is_sample: AB::Expr::ZERO,
                },
                l.is_valid,
            );
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(2 * D_EF + j),
                    value: l.u_j[j].into(),
                    is_sample: AB::Expr::ONE,
                },
                l.is_valid,
            );
        }

        builder
            .when(AB::Expr::ONE - l.is_valid)
            .assert_zero(l.u_num_lookups);

        let mut ucm = Vec::with_capacity(3 + D_EF);
        ucm.push(l.proof_idx.into());
        ucm.push(AB::Expr::from_usize(VEC_U));
        ucm.push(l.round_idx.into());
        ucm.extend(l.u_j.map(Into::into));
        self.challenge_bus
            .0
            .add_key_with_lookups(builder, ucm, l.u_num_lookups);

        let mut msg = Vec::with_capacity(3 + 5 * D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.tidx_start.into());
        msg.push(l.round_idx + AB::Expr::ONE);
        msg.extend(l.eps_stack.map(Into::into));
        msg.extend(l.raw_stack_target.map(Into::into));
        msg.extend(l.stacking_mu_tilde.map(Into::into));
        msg.extend(l.qw_at_u.map(Into::into));
        msg.extend(l.h_u_target.map(Into::into));
        self.end_bus.0.send(builder, msg, l.is_last);
    }
}

/// Lookup bus serving `(proof_idx, n_bits, h_eff, wrap_delta[4])` directly from `EqWrapBaseAir`
/// to `ZkStackingQAir` (with multiplicity `num_lookups` on `is_last`).
#[derive(Clone, Copy, Debug)]
pub struct EqWrapDeltaBus(pub LookupBus);

impl EqWrapDeltaBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct EqWrapBaseCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub n_bits: T,
    pub bit_idx: T,
    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,
    /// Lookup multiplicity served on `EqWrapDeltaBus` (forced `0` whenever `is_last == 0`).
    pub num_lookups: T,
    /// Bit `bit_idx` of `h_eff` (`0` or `1`), plus running reconstructed `h_eff_acc` and `pow2 = 2^bit_idx`.
    pub h_eff_bit: T,
    pub pow2: T,
    pub prev_h_eff_acc: T,
    pub h_eff_acc: T,

    pub u_bit: [T; D_EF],
    pub prev_eq_h: [T; D_EF],
    pub prev_eq_0: [T; D_EF],
    pub eq_h: [T; D_EF],
    pub eq_0: [T; D_EF],
    pub wrap_delta: [T; D_EF],
}

/// Computes `wrap_delta = eq(u[..n], bits(h_eff)) - eq(u[..n], 0)` for `W_wrap` in `n` rows.
#[derive(Clone, Debug)]
pub struct EqWrapBaseAir {
    pub challenge_bus: ChallengeVecLookupBus,
    pub delta_bus: EqWrapDeltaBus,
}

impl BaseAir<F> for EqWrapBaseAir {
    fn width(&self) -> usize {
        EqWrapBaseCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for EqWrapBaseAir {}
impl PartitionedBaseAir<F> for EqWrapBaseAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for EqWrapBaseAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &EqWrapBaseCols<AB::Var> = (*loc).borrow();
            let nr: &EqWrapBaseCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont, l.h_eff_bit] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.bit_idx);
        builder.when(l.is_first).assert_one(l.pow2);
        builder.when(l.is_first).assert_zero(l.prev_h_eff_acc);
        builder
            .when(l.is_last)
            .assert_eq(l.bit_idx + AB::Expr::ONE, l.n_bits);

        let one_ef = [
            AB::Expr::ONE,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_eq_h.map(Into::into),
            one_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_eq_0.map(Into::into),
            one_ef.clone(),
        );

        // Reconstruct h_eff from its bits
        builder
            .when(l.is_valid)
            .assert_eq(l.h_eff_acc, l.prev_h_eff_acc + l.h_eff_bit * l.pow2);

        // Step eq_0 *= (1 - u_bit), eq_h *= (h_eff_bit ? u_bit : 1 - u_bit) = (1 - u_bit) + h_eff_bit*(2*u_bit - 1)
        let u = l.u_bit.map(Into::into);
        let one_minus_u = ext_sub(one_ef.clone(), u.clone());
        let eq0_next = ext_mul(l.prev_eq_0.map(Into::into), one_minus_u.clone());
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.eq_0.map(Into::into),
            eq0_next,
        );

        // Separate bit=1 / bit=0 branches to stay strictly <= degree 3!
        let eq_h_if1 = ext_mul(l.prev_eq_h.map(Into::into), u);
        let eq_h_if0 = ext_mul(l.prev_eq_h.map(Into::into), one_minus_u);
        assert_ext_eq(
            &mut builder.when(l.h_eff_bit),
            l.eq_h.map(Into::into),
            eq_h_if1,
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid - l.h_eff_bit),
            l.eq_h.map(Into::into),
            eq_h_if0,
        );
        builder.when(l.h_eff_bit).assert_one(l.is_valid);

        let delta = ext_sub(l.eq_h.map(Into::into), l.eq_0.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_last),
            l.wrap_delta.map(Into::into),
            delta,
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
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.n_bits, l.n_bits);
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
            .assert_eq(n.prev_h_eff_acc, l.h_eff_acc);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_eq_h.map(Into::into),
            l.eq_h.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_eq_0.map(Into::into),
            l.eq_0.map(Into::into),
        );
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);
        builder
            .when(AB::Expr::ONE - l.is_last)
            .assert_zero(l.num_lookups);

        // Bind u_bit directly to StackingMaskedSumcheckAir's u[bit_idx] on ChallengeVecLookupBus
        let mut um = Vec::with_capacity(3 + D_EF);
        um.push(l.proof_idx.into());
        um.push(AB::Expr::from_usize(VEC_U));
        um.push(l.bit_idx.into());
        um.extend(l.u_bit.map(Into::into));
        self.challenge_bus.0.lookup_key(builder, um, l.is_valid);

        let mut msg = Vec::with_capacity(3 + D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.n_bits.into());
        msg.push(l.h_eff_acc.into());
        msg.extend(l.wrap_delta.map(Into::into));
        self.delta_bus
            .0
            .add_key_with_lookups(builder, msg, l.num_lookups);
    }
}

/// Witness for one proof's `m_stack`-round masked stacking sumcheck.
#[derive(Clone, Debug)]
pub struct StackingSumcheckWitness {
    pub proof_idx: usize,
    pub tidx_start: usize,
    pub eps_stack: EF,
    pub raw_stack_target: EF,
    pub stacking_mu_tilde: EF,
    pub polys: Vec<[EF; 2]>,
    pub us: Vec<EF>,
    /// Multiplicity of each `u[round]` served on `ChallengeVecLookupBus` (`len == us.len()`).
    pub u_lookups: Vec<usize>,
    pub qw_at_u: EF,
}

pub fn generate_stacking_sumcheck_trace(
    witnesses: &[StackingSumcheckWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<EF>)> {
    let two_inv = F::TWO.inverse();
    let mut rows = Vec::new();
    let mut h_u_targets = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        let m = w.polys.len();
        ensure!(
            m >= 1 && w.us.len() == m && w.u_lookups.len() == m,
            "m_stack mismatch"
        );
        ensure!(w.eps_stack != EF::ZERO, "degenerate eps_stack == 0");
        let eps_inv = w.eps_stack.inverse();
        let mut cur_sum = w.eps_stack * w.raw_stack_target + w.stacking_mu_tilde;
        let mut h_u_target = EF::ZERO;

        for r in 0..m {
            let [s1, s2] = w.polys[r];
            let s0 = cur_sum - s1;
            let c0 = s0;
            let c2 = (s2 - s1.double() + s0) * two_inv;
            let c1 = s1 - s0 - c2;
            let u = w.us[r];
            let next_sum = interpolate_quadratic_at_012(&[s0, s1, s2], u);
            let is_last = r + 1 == m;
            if is_last {
                h_u_target = next_sum - w.eps_stack * w.qw_at_u;
            }
            rows.push(StackingMaskedSumcheckCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                round_idx: F::from_usize(r),
                is_first: F::from_bool(r == 0),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(r > 0),
                tidx: F::from_usize(w.tidx_start + r * 3 * D_EF),
                tidx_start: F::from_usize(w.tidx_start),
                u_num_lookups: F::from_usize(w.u_lookups[r]),
                cur_sum: ef_to_array(cur_sum),
                next_sum: ef_to_array(next_sum),
                c0: ef_to_array(c0),
                c1: ef_to_array(c1),
                c2: ef_to_array(c2),
                s1: ef_to_array(s1),
                s2: ef_to_array(s2),
                u_j: ef_to_array(u),
                u_j_sq: ef_to_array(u * u),
                eps_stack: ef_to_array(w.eps_stack),
                eps_stack_inv: ef_to_array(if r == 0 { eps_inv } else { EF::ZERO }),
                raw_stack_target: ef_to_array(w.raw_stack_target),
                stacking_mu_tilde: ef_to_array(w.stacking_mu_tilde),
                qw_at_u: ef_to_array(if is_last { w.qw_at_u } else { EF::ZERO }),
                h_u_target: ef_to_array(if is_last { h_u_target } else { EF::ZERO }),
            });
            cur_sum = next_sum;
        }
        h_u_targets.push(h_u_target);
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, StackingMaskedSumcheckCols::default());
    let width = StackingMaskedSumcheckCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.round_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
            r.tidx,
            r.tidx_start,
            r.u_num_lookups,
        ]);
        for arr in [
            r.cur_sum,
            r.next_sum,
            r.c0,
            r.c1,
            r.c2,
            r.s1,
            r.s2,
            r.u_j,
            r.u_j_sq,
            r.eps_stack,
            r.eps_stack_inv,
            r.raw_stack_target,
            r.stacking_mu_tilde,
            r.qw_at_u,
            r.h_u_target,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok((RowMajorMatrix::new(flat, width), h_u_targets))
}

/// Witness for one proof's `EqWrapBaseAir` entries: `(proof_idx, u, Vec<(n_bits, h_eff, num_lookups)>)`.
#[derive(Clone, Debug)]
pub struct ProofEqWrapWitness {
    pub proof_idx: usize,
    pub u: Vec<EF>,
    pub specs: Vec<(usize, usize, usize)>,
}

pub fn generate_eq_wrap_trace(
    witnesses: &[ProofEqWrapWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<EF>)> {
    let mut rows = Vec::new();
    let mut deltas = Vec::new();
    for w in witnesses {
        for &(n_bits, h_eff, num_lookups) in &w.specs {
            ensure!(n_bits >= 1 && n_bits <= w.u.len(), "bad n_bits {n_bits}");
            ensure!(h_eff < (1usize << n_bits), "h_eff out of range");
            let mut eq_h = EF::ONE;
            let mut eq_0 = EF::ONE;
            let mut acc_h = 0usize;
            let mut pow2 = 1usize;
            for b in 0..n_bits {
                let bit = (h_eff >> b) & 1;
                let prev_h = eq_h;
                let prev_0 = eq_0;
                let prev_acc = acc_h;
                acc_h += bit * pow2;
                eq_0 = prev_0 * (EF::ONE - w.u[b]);
                eq_h = prev_h * if bit == 1 { w.u[b] } else { EF::ONE - w.u[b] };
                let is_last = b + 1 == n_bits;
                let delta = if is_last { eq_h - eq_0 } else { EF::ZERO };
                if is_last {
                    ensure!(
                        delta
                            == eval_eq_index(&w.u[..n_bits], h_eff)
                                - eval_eq_index(&w.u[..n_bits], 0),
                        "eq_wrap mismatch"
                    );
                    deltas.push(delta);
                }
                rows.push(EqWrapBaseCols {
                    is_valid: F::ONE,
                    proof_idx: F::from_usize(w.proof_idx),
                    n_bits: F::from_usize(n_bits),
                    bit_idx: F::from_usize(b),
                    is_first: F::from_bool(b == 0),
                    is_last: F::from_bool(is_last),
                    is_cont: F::from_bool(b > 0),
                    num_lookups: F::from_usize(if is_last { num_lookups } else { 0 }),
                    h_eff_bit: F::from_usize(bit),
                    pow2: F::from_usize(pow2),
                    prev_h_eff_acc: F::from_usize(prev_acc),
                    h_eff_acc: F::from_usize(acc_h),
                    u_bit: ef_to_array(w.u[b]),
                    prev_eq_h: ef_to_array(prev_h),
                    prev_eq_0: ef_to_array(prev_0),
                    eq_h: ef_to_array(eq_h),
                    eq_0: ef_to_array(eq_0),
                    wrap_delta: ef_to_array(delta),
                });
                pow2 <<= 1;
            }
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, EqWrapBaseCols::default());
    let width = EqWrapBaseCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.n_bits,
            r.bit_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
            r.num_lookups,
            r.h_eff_bit,
            r.pow2,
            r.prev_h_eff_acc,
            r.h_eff_acc,
        ]);
        for arr in [
            r.u_bit,
            r.prev_eq_h,
            r.prev_eq_0,
            r.eq_h,
            r.eq_0,
            r.wrap_delta,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok((RowMajorMatrix::new(flat, width), deltas))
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

    use super::*;

    #[test]
    fn test_stacking_masked_sumcheck_and_eq_wrap_airs() {
        let mut rng = os_rng().expect("os rng");
        let m_stack = 19usize;
        let eps = random_ef(&mut rng);
        let raw_t = random_ef(&mut rng);
        let mu_tilde = random_ef(&mut rng);
        let polys: Vec<[EF; 2]> = (0..m_stack)
            .map(|_| [random_ef(&mut rng), random_ef(&mut rng)])
            .collect();
        let us: Vec<EF> = (0..m_stack).map(|_| random_ef(&mut rng)).collect();
        let qw = random_ef(&mut rng);

        let (sc_trace, _h_u) = generate_stacking_sumcheck_trace(
            &[StackingSumcheckWitness {
                proof_idx: 0,
                tidx_start: 200,
                eps_stack: eps,
                raw_stack_target: raw_t,
                stacking_mu_tilde: mu_tilde,
                polys,
                us: us.clone(),
                u_lookups: vec![1; m_stack],
                qw_at_u: qw,
            }],
            32,
        )
        .expect("sc trace");
        let sc_air: AirRef<SC> = Arc::new(StackingMaskedSumcheckAir {
            transcript_bus: TranscriptBus::new(0),
            challenge_bus: ChallengeVecLookupBus::new(1),
            end_bus: StackingEndBus::new(2),
        });
        let h = sc_trace.height();
        let sc_vk = extract_air_vk(0, &sc_air, h, h, (2 * h).max(128), None).expect("extract");
        for r in 0..h {
            let vals = eval_row_base_raw(
                &sc_vk,
                &[],
                &sc_trace.values,
                &[],
                r,
                (r + 1) % h,
                F::from_bool(r == 0),
                F::from_bool(r + 1 == h),
                F::from_bool(r + 1 < h),
            );
            for (ci, &cid) in sc_vk.constraints.iter().enumerate() {
                assert_eq!(vals[cid], F::ZERO, "sc constraint {ci} failed at row {r}");
            }
        }

        // Test EqWrapBaseAir across both UniformDouble (n=7, h_eff=4) and ReuseTrailing (n=14, h_eff=16320)
        let (eq_trace, deltas) = generate_eq_wrap_trace(
            &[ProofEqWrapWitness {
                proof_idx: 0,
                u: us,
                specs: vec![(7, 4, 2), (14, 16320, 5), (16, 32768, 1)],
            }],
            64,
        )
        .expect("eq trace");
        assert_eq!(deltas.len(), 3);
        let eq_air: AirRef<SC> = Arc::new(EqWrapBaseAir {
            challenge_bus: ChallengeVecLookupBus::new(0),
            delta_bus: EqWrapDeltaBus::new(1),
        });
        let eh = eq_trace.height();
        let eq_vk = extract_air_vk(0, &eq_air, eh, eh, (2 * eh).max(128), None).expect("extract");
        for r in 0..eh {
            let vals = eval_row_base_raw(
                &eq_vk,
                &[],
                &eq_trace.values,
                &[],
                r,
                (r + 1) % eh,
                F::from_bool(r == 0),
                F::from_bool(r + 1 == eh),
                F::from_bool(r + 1 < eh),
            );
            for (ci, &cid) in eq_vk.constraints.iter().enumerate() {
                assert_eq!(
                    vals[cid],
                    F::ZERO,
                    "eq_wrap constraint {ci} failed at row {r}"
                );
            }
        }
    }
}
