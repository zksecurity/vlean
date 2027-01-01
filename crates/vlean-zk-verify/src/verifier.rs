//! Standalone zero-panic ZK-SWIRL verifier (`vlean-z0-2`).

use eyre::{ensure, Result};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, TwoAdicField};

use crate::{
    air::{eval_dag_ef, eval_group_rg},
    codec::{decode_proof, ZkProof},
    params::{
        additive_mask_eval_covector, additive_mask_sum_covector, binary_k_fold,
        build_terminal_source_covector, dot_ef, eval_eq_index, eval_eq_mle, eval_eq_rot_cube,
        eval_poly_horner, interpolate_at_0_to_d, interpolate_quadratic_at_012, precompute_inv_fact,
        switch_mask_covector,
    },
    transcript::{verify_salted_merkle, DuplexTranscript, Poseidon2MerkleHasher, EF, F},
    vk::ZkVerifyingKey,
};

struct ExtraMaskEquation {
    mask_id: usize,
    covector: Vec<EF>,
    target: EF,
}

/// Verify a `vlean-z0-2` ZK-SWIRL proof against a verifying key and public values.
///
/// Guarantees:
/// - Recomputes and absorbs the full verifying-key digest at the start of the transcript.
/// - Refuses malformed encodings, non-canonical field limbs, wrong lengths, and trailing bytes.
/// - Never panics on untrusted proof bytes or mismatched public-value shapes.
pub fn verify(vk: &ZkVerifyingKey, public_values: &[Vec<F>], proof_bytes: &[u8]) -> Result<()> {
    let _ = verify_and_decode(vk, public_values, proof_bytes)?;
    Ok(())
}

/// Verify a `vlean-z0-2` ZK-SWIRL proof and return the decoded `ZkProof` only after full
/// validation, strict decoding, and cryptographic verification succeed.
pub fn verify_and_decode(
    vk: &ZkVerifyingKey,
    public_values: &[Vec<F>],
    proof_bytes: &[u8],
) -> Result<ZkProof> {
    vk.validate()?;
    ensure!(
        public_values.len() == vk.airs.len(),
        "public_values AIR count mismatch: expected {}, got {}",
        vk.airs.len(),
        public_values.len()
    );
    for (i, (a, pvs)) in vk.airs.iter().zip(public_values.iter()).enumerate() {
        ensure!(
            pvs.len() == a.num_public_values,
            "AIR {i} public_values len mismatch: expected {}, got {}",
            a.num_public_values,
            pvs.len()
        );
    }

    let proof = decode_proof(vk, proof_bytes)?;
    verify_decoded(vk, public_values, &proof)?;
    Ok(proof)
}

pub(crate) fn verify_decoded(
    vk: &ZkVerifyingKey,
    public_values: &[Vec<F>],
    proof: &ZkProof,
) -> Result<()> {
    let p = &vk.params;
    let hasher = Poseidon2MerkleHasher::new();
    let mut transcript = DuplexTranscript::new();

    // 0. Bind the ENTIRE public statement (VK digest, pre_commit, sorted per-AIR heights + PVs,
    // aligned trailer), then wire transcript_salt, then the first prover commitment.
    let vk_digest = vk.compute_digest();
    let pre_commit = vk.pre_commit_digest()?;
    let pub_limbs = vk.public_stmt_limbs(public_values);
    transcript.observe_public_stmt_and_salt(
        vk_digest,
        pre_commit,
        &pub_limbs,
        proof.transcript_salt,
    );
    transcript.observe_commit(proof.common_main_commit);

    // 1. Committed LogUp challenges
    ensure!(
        transcript.check_witness(p.logup_pow_bits, proof.logup_pow_witness),
        "invalid LogUp PoW witness"
    );
    let alpha = transcript.sample_ext();
    let beta = transcript.sample_ext();
    let max_msg_len = vk
        .airs
        .iter()
        .flat_map(|a| a.interactions.iter().map(|it| it.message.len()))
        .max()
        .unwrap_or(0);
    let beta_pows: Vec<EF> = beta.powers().take(max_msg_len + 2).collect();

    transcript.observe_commit(proof.fraction_commit);
    transcript.observe_commit(proof.sumcheck_masks_commit);

    // 2. Libra-masked ZeroCheck (l_skip = 0)
    let n_max = p.n_max;
    let s_deg = p.s_deg();
    let xi: Vec<EF> = (0..n_max).map(|_| transcript.sample_ext()).collect();
    let gamma_cstr = transcript.sample_ext();
    let gamma_rg = transcript.sample_ext();
    let lambda_logup = transcript.sample_ext();
    let mu_air = transcript.sample_ext();

    transcript.observe_ext(proof.zerocheck_libra_g);
    let lambda_g = transcript.sample_ext();
    ensure!(lambda_g != EF::ZERO, "degenerate lambda_g == 0");

    let max_cstrs = vk
        .airs
        .iter()
        .map(|a| a.constraints.len())
        .max()
        .unwrap_or(0);
    let max_groups = vk
        .airs
        .iter()
        .map(|a| a.logup_groups.len())
        .max()
        .unwrap_or(0);
    let gamma_cstr_pows: Vec<EF> = gamma_cstr.powers().take(max_cstrs + 1).collect();
    let gamma_rg_pows: Vec<EF> = gamma_rg.powers().take(max_groups + 1).collect();
    let mu_air_pows: Vec<EF> = mu_air.powers().take(vk.airs.len()).collect();

    let inv_fact = precompute_inv_fact(s_deg);
    let mut cur_sum = lambda_g * proof.zerocheck_libra_g;
    let mut rs = Vec::with_capacity(n_max);
    for round in 0..n_max {
        let evals_1_to_d = &proof.zerocheck_polys[round];
        for &e in evals_1_to_d {
            transcript.observe_ext(e);
        }
        let r_j = transcript.sample_ext();
        rs.push(r_j);
        let s0 = cur_sum - evals_1_to_d[0];
        let mut all_evals = Vec::with_capacity(s_deg + 1);
        all_evals.push(s0);
        all_evals.extend_from_slice(evals_1_to_d);
        cur_sum = interpolate_at_0_to_d(&all_evals, r_j, &inv_fact);
    }

    for (m, pr, fr) in &proof.column_openings {
        for &v in m.iter().chain(pr.iter()).chain(fr.iter()) {
            transcript.observe_ext(v);
        }
    }

    let two_inv = F::TWO.inverse();
    let basis = [
        EF::from_basis_coefficients_slice(&[F::ONE, F::ZERO, F::ZERO, F::ZERO]).unwrap(),
        EF::from_basis_coefficients_slice(&[F::ZERO, F::ONE, F::ZERO, F::ZERO]).unwrap(),
        EF::from_basis_coefficients_slice(&[F::ZERO, F::ZERO, F::ONE, F::ZERO]).unwrap(),
        EF::from_basis_coefficients_slice(&[F::ZERO, F::ZERO, F::ZERO, F::ONE]).unwrap(),
    ];

    let mut f_at_r = EF::ZERO;
    for (sidx, &air_idx) in vk.sorted_order.iter().enumerate() {
        let a = &vk.airs[air_idx];
        let n_a = a.log_height;
        let cached_len = a.total_cached_width();
        let num_cached_parts = a.cached_widths.len();
        let (ref mo, ref po, ref fro) = proof.column_openings[sidx];
        let (mc, mn): (Vec<EF>, Vec<EF>) = if a.need_rot {
            mo.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])).unzip()
        } else {
            (mo.clone(), Vec::new())
        };
        let (pc, pn): (Vec<EF>, Vec<EF>) = if a.need_rot {
            po.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])).unzip()
        } else {
            (po.clone(), Vec::new())
        };
        let mut nvals = Vec::with_capacity(a.nodes.len());
        eval_dag_ef(
            &a.nodes,
            &public_values[air_idx],
            cached_len,
            num_cached_parts,
            &pc,
            &pn,
            &mc,
            &mn,
            &mut nvals,
        );

        let sel_r = pc[cached_len];
        let eq_r = eval_eq_mle(&xi[..n_a], &rs[..n_a]);
        let mut c_sum = EF::ZERO;
        for (ci, &cid) in a.constraints.iter().enumerate() {
            c_sum += gamma_cstr_pows[ci] * nvals[cid];
        }
        let mut rg_sum = EF::ZERO;
        let mut fr_sum = EF::ZERO;
        for (gi, grp) in a.logup_groups.iter().enumerate() {
            let fr_r = fro[4 * gi] * basis[0]
                + fro[4 * gi + 1] * basis[1]
                + fro[4 * gi + 2] * basis[2]
                + fro[4 * gi + 3] * basis[3];
            fr_sum += fr_r;
            let rg = eval_group_rg(grp, &a.interactions, &nvals, fr_r, alpha, &beta_pows);
            rg_sum += gamma_rg_pows[gi] * rg;
        }
        let cstr_shift = gamma_cstr_pows[a.constraints.len()];
        let val = mu_air_pows[sidx] * eq_r * sel_r * (c_sum + cstr_shift * rg_sum)
            + lambda_logup * sel_r * fr_sum;
        let scale = two_inv.exp_u64((n_max - n_a) as u64);
        f_at_r += val * scale;
    }

    let g_r_target = (cur_sum - f_at_r) * lambda_g.inverse();
    let mut extra_mask_eqs = vec![
        ExtraMaskEquation {
            mask_id: 0,
            covector: additive_mask_sum_covector(n_max, s_deg),
            target: proof.zerocheck_libra_g,
        },
        ExtraMaskEquation {
            mask_id: 0,
            covector: additive_mask_eval_covector(&rs, s_deg),
            target: g_r_target,
        },
    ];

    // 3. Masked Stacking Reduction + sound `W_wrap` (`row[h_eff] == row[0]` on `need_rot` AIRs)
    let lambda_stack = transcript.sample_ext();
    let gamma_wrap = transcript.sample_ext();
    let lambda_wrap = transcript.sample_ext();
    transcript.observe_ext(proof.stacking_mu_tilde);
    let eps_stack = transcript.sample_ext();
    ensure!(eps_stack != EF::ZERO, "degenerate eps_stack == 0");

    let layouts = [&vk.main_layout, &vk.pre_layout, &vk.fr_layout];
    let need_rot_sorted: Vec<bool> = vk
        .sorted_order
        .iter()
        .map(|&i| vk.airs[i].need_rot)
        .collect();
    let commit_has_rot = [true, true, false];

    let mut t_claims: Vec<(EF, EF)> = Vec::new();
    for (sidx, (mo, _, _)) in proof.column_openings.iter().enumerate() {
        if need_rot_sorted[sidx] {
            t_claims.extend(mo.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])));
        } else {
            t_claims.extend(mo.iter().map(|&v| (v, EF::ZERO)));
        }
    }
    for (sidx, (_, po, _)) in proof.column_openings.iter().enumerate() {
        if need_rot_sorted[sidx] {
            t_claims.extend(po.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])));
        } else {
            t_claims.extend(po.iter().map(|&v| (v, EF::ZERO)));
        }
    }
    for (_, _, fro) in &proof.column_openings {
        t_claims.extend(fro.iter().map(|&v| (v, EF::ZERO)));
    }

    let lam_sq_pows: Vec<EF> = (lambda_stack * lambda_stack)
        .powers()
        .take(t_claims.len())
        .collect();
    let raw_stack_target: EF = t_claims
        .iter()
        .zip(lam_sq_pows.iter())
        .map(|(&(plain, rot), &l)| (plain + rot * lambda_stack) * l)
        .sum();
    let mut stack_claim = eps_stack * raw_stack_target + proof.stacking_mu_tilde;

    let m_stack = p.m_stack;
    let mut u = Vec::with_capacity(m_stack);
    for round in 0..m_stack {
        let [s1, s2] = proof.stacking_polys[round];
        transcript.observe_ext(s1);
        transcript.observe_ext(s2);
        let u_j = transcript.sample_ext();
        u.push(u_j);
        let s0 = stack_claim - s1;
        stack_claim = interpolate_quadratic_at_012(&[s0, s1, s2], u_j);
    }

    let mut q_coeffs: Vec<Vec<EF>> = layouts.iter().map(|l| vec![EF::ZERO; l.width]).collect();
    let mut global_t_idx = 0usize;
    for (c_idx, layout) in layouts.iter().enumerate() {
        for &(mat_idx, _col_idx, slice) in &layout.sorted_cols {
            let lam_i = lam_sq_pows[global_t_idx];
            global_t_idx += 1;
            let n = slice.log_height;
            let b: Vec<F> = (n..m_stack)
                .map(|j| F::from_bool((slice.row_idx >> j) & 1 == 1))
                .collect();
            let eq_hi = eval_eq_mle(&u[n..], &b);
            let (eq_lo, rot_lo) = eval_eq_rot_cube(&u[..n], &rs[..n]);
            let use_rot = commit_has_rot[c_idx] && need_rot_sorted[mat_idx];
            let mut w = lam_i * eq_lo;
            if use_rot {
                w += lam_i * lambda_stack * rot_lo;
            }
            q_coeffs[c_idx][slice.col_idx] += eq_hi * w;
        }
    }

    // Wrap-around boundary check `W_wrap`: `gamma_wrap * sum_k lambda_wrap^k * (t_k(h_eff) - t_k(0)) == 0`.
    let wrap_delta_by_sidx: Vec<EF> = vk
        .sorted_order
        .iter()
        .map(|&air_idx| {
            let a = &vk.airs[air_idx];
            if a.need_rot {
                let n = a.log_height;
                eval_eq_index(&u[..n], a.effective_live_height) - eval_eq_index(&u[..n], 0)
            } else {
                EF::ZERO
            }
        })
        .collect();
    let mut wrap_pow = gamma_wrap;
    for &(mat_idx, _col_idx, slice) in &vk.main_layout.sorted_cols {
        if need_rot_sorted[mat_idx] {
            let n = slice.log_height;
            let b: Vec<F> = (n..m_stack)
                .map(|j| F::from_bool((slice.row_idx >> j) & 1 == 1))
                .collect();
            let eq_hi = eval_eq_mle(&u[n..], &b);
            q_coeffs[0][slice.col_idx] += eq_hi * wrap_pow * wrap_delta_by_sidx[mat_idx];
            wrap_pow *= lambda_wrap;
        }
    }

    let mut qw_at_u = EF::ZERO;
    for (qc, qo) in q_coeffs.iter().zip(proof.stacking_openings.iter()) {
        for (&c, &v) in qc.iter().zip(qo.iter()) {
            transcript.observe_ext(v);
            qw_at_u += c * v;
        }
    }

    let h_u_target = stack_claim - eps_stack * qw_at_u;
    extra_mask_eqs.push(ExtraMaskEquation {
        mask_id: 1,
        covector: additive_mask_sum_covector(m_stack, 2),
        target: proof.stacking_mu_tilde,
    });
    extra_mask_eqs.push(ExtraMaskEquation {
        mask_id: 1,
        covector: additive_mask_eval_covector(&u, 2),
        target: h_u_target,
    });

    // 4. HVZK-WHIR + Construction 7.2 Masked Base Case
    let wp = &proof.whir_proof;
    ensure!(
        transcript.check_witness(p.mu_pow_bits, wp.mu_pow_witness),
        "invalid WHIR mu PoW witness"
    );
    let mu = transcript.sample_ext();
    let widths = [
        vk.main_layout.width,
        vk.pre_layout.width,
        vk.fr_layout.width,
    ];
    let total_width: usize = widths.iter().sum();
    let mu_pows: Vec<EF> = mu.powers().take(total_width).collect();

    let mut claim: EF = proof
        .stacking_openings
        .iter()
        .flatten()
        .zip(mu_pows.iter())
        .fold(EF::ZERO, |acc, (&op, &mp)| acc + mp * op);

    let k_whir = p.k_whir;
    let num_rounds = p.num_whir_rounds();
    let sumcheck_mask_lens = p.sumcheck_mask_lens();
    let mut mask_lens = sumcheck_mask_lens.clone();
    let mut carried_whir_masks: Vec<(usize, Vec<EF>)> = Vec::new();

    let mut log_rs_domain_size = m_stack + p.log_blowup;
    let mut sc_poly_iter = wp.whir_sumcheck_polys.iter();
    let mut fold_pow_iter = wp.folding_pow_witnesses.iter();

    let mut all_alphas = Vec::with_capacity(num_rounds * k_whir);
    let mut z0s = Vec::with_capacity(num_rounds - 1);
    let mut zs_all = Vec::with_capacity(num_rounds - 1);
    let mut gammas = Vec::with_capacity(num_rounds - 1);
    let mut last_alphas_round = Vec::new();

    let commitments = [proof.common_main_commit, pre_commit, proof.fraction_commit];
    let initial_salted = [true, false, true];

    for r in 0..num_rounds {
        let is_last = r == num_rounds - 1;
        let sc_mask_id = 2 + r;
        let mu_tilde_r = wp.whir_sumcheck_mu_tildes[r];
        transcript.observe_ext(mu_tilde_r);
        extra_mask_eqs.push(ExtraMaskEquation {
            mask_id: sc_mask_id,
            covector: additive_mask_sum_covector(k_whir, 2),
            target: mu_tilde_r,
        });

        let eps_r = transcript.sample_ext();
        ensure!(eps_r != EF::ZERO, "degenerate WHIR eps_r == 0");
        let mut sc_claim = eps_r * claim + mu_tilde_r;
        let mut alphas_round = Vec::with_capacity(k_whir);
        for _ in 0..k_whir {
            let &[s1, s2] = sc_poly_iter.next().unwrap();
            transcript.observe_ext(s1);
            transcript.observe_ext(s2);
            let fp = *fold_pow_iter.next().unwrap();
            ensure!(
                transcript.check_witness(p.folding_pow_bits, fp),
                "invalid WHIR folding PoW witness"
            );
            let alpha = transcript.sample_ext();
            alphas_round.push(alpha);
            let s0 = sc_claim - s1;
            sc_claim = interpolate_quadratic_at_012(&[s0, s1, s2], alpha);
        }

        let eps_inv = eps_r.inverse();
        let inv_2k = two_inv.exp_u64(k_whir as u64);
        claim = eps_inv * sc_claim;
        for (_, cov) in &mut carried_whir_masks {
            for c in cov.iter_mut() {
                *c *= inv_2k;
            }
        }
        let mut sc_eval_cov = additive_mask_eval_covector(&alphas_round, 2);
        for c in &mut sc_eval_cov {
            *c *= eps_inv;
        }
        carried_whir_masks.push((sc_mask_id, sc_eval_cov));
        all_alphas.extend_from_slice(&alphas_round);

        let t_r = p.round_queries[r];
        let msg_len_after = 1usize << (m_stack - (r + 1) * k_whir);

        if !is_last {
            transcript.observe_commit(wp.codeword_commits[r]);
            transcript.observe_commit(wp.cs_mask_commits[r]);
            let cs_mask_id = mask_lens.len();
            mask_lens.push(t_r + 1);

            let z0 = transcript.sample_ext();
            ensure!(z0 != EF::ZERO, "degenerate WHIR OOD point z0 == 0");
            let y0 = wp.ood_values[r];
            transcript.observe_ext(y0);
            z0s.push(z0);

            ensure!(
                transcript.check_witness(p.query_pow_bits, wp.query_phase_pow_witnesses[r]),
                "invalid WHIR round {r} query PoW witness"
            );
            let query_bits = log_rs_domain_size - k_whir;
            let omega = F::two_adic_generator(log_rs_domain_size);
            let mut zs_round = Vec::with_capacity(t_r);
            let mut ys_round = Vec::with_capacity(t_r);

            for q_idx in 0..t_r {
                let index = transcript.sample_bits(query_bits);
                let zi_root = omega.exp_u64(index as u64);
                let zi = zi_root.exp_power_of_2(k_whir);
                let yi = if r == 0 {
                    let mut cw_vals = vec![EF::ZERO; 1 << k_whir];
                    let mut mp_iter = mu_pows.iter();
                    for c_idx in 0..3 {
                        let op = &wp.initial_round_openings[c_idx][q_idx];
                        verify_salted_merkle(
                            &hasher,
                            commitments[c_idx],
                            index,
                            &op.rows,
                            if initial_salted[c_idx] { op.salt } else { None },
                            &op.merkle_proof,
                        )?;
                        for c in 0..widths[c_idx] {
                            let mp = *mp_iter.next().unwrap();
                            for j in 0..(1 << k_whir) {
                                cw_vals[j] += mp * op.rows[j][c];
                            }
                        }
                    }
                    binary_k_fold(cw_vals, &alphas_round, zi_root)
                } else {
                    let op = &wp.intermediate_round_openings[r - 1][q_idx];
                    verify_salted_merkle(
                        &hasher,
                        wp.codeword_commits[r - 1],
                        index,
                        &op.rows,
                        Some(op.salt),
                        &op.merkle_proof,
                    )?;
                    let vals: Vec<EF> = op.rows.iter().map(|row| row[0]).collect();
                    binary_k_fold(vals, &alphas_round, zi_root)
                };
                zs_round.push(zi);
                ys_round.push(yi);
            }

            let gamma = transcript.sample_ext();
            claim += gamma * y0;
            for (&yi, gp) in ys_round.iter().zip(gamma.powers().skip(2)) {
                claim += gp * yi;
            }
            let cs_cov = switch_mask_covector(msg_len_after, t_r, 1, z0, gamma, &zs_round);
            carried_whir_masks.push((cs_mask_id, cs_cov));
            gammas.push(gamma);
            zs_all.push(zs_round);
            log_rs_domain_size -= 1;
        } else {
            last_alphas_round = alphas_round;
        }
    }

    // 5. Construction 7.2 Masked Base Case
    let bc = &wp.base_case;
    let final_len = 1usize << p.log_final;
    let t_fin = p.round_queries[num_rounds - 1];
    let num_masks = mask_lens.len();

    let w_final = build_terminal_source_covector(p, &u, &all_alphas, &z0s, &zs_all, &gammas);
    let beta_base = transcript.sample_ext();
    let mut joint_mask_covs: Vec<Vec<EF>> = mask_lens.iter().map(|&l| vec![EF::ZERO; l]).collect();
    for (id, cov) in &carried_whir_masks {
        for (dst, &c) in joint_mask_covs[*id].iter_mut().zip(cov.iter()) {
            *dst += c;
        }
    }
    let mut joint_target = claim;
    for (eq, bp) in extra_mask_eqs.iter().zip(beta_base.powers().skip(1)) {
        joint_target += bp * eq.target;
        for (dst, &c) in joint_mask_covs[eq.mask_id]
            .iter_mut()
            .zip(eq.covector.iter())
        {
            *dst += bp * c;
        }
    }

    transcript.observe_commit(bc.fresh_main_commit);
    transcript.observe_commit(bc.fresh_masks_commit);
    transcript.observe_ext(bc.mu_g);
    let gamma_fin = transcript.sample_ext();
    for &v in &bc.blinded_message {
        transcript.observe_ext(v);
    }
    for &v in &bc.blinded_randomness {
        transcript.observe_ext(v);
    }
    for (xm, xr) in &bc.blinded_masks {
        for &v in xm.iter().chain(xr.iter()) {
            transcript.observe_ext(v);
        }
    }

    let mut combined = dot_ef(&bc.blinded_message, &w_final);
    for id in 0..num_masks {
        combined += dot_ef(&bc.blinded_masks[id].0, &joint_mask_covs[id]);
    }
    ensure!(
        combined == bc.mu_g + gamma_fin * joint_target,
        "BaseCaseZkProof joint target check failed"
    );

    ensure!(
        transcript.check_witness(p.base_pow_bits, bc.base_pow_witness),
        "invalid BaseCaseZkProof PoW witness"
    );

    let log_final_dom = log_rs_domain_size - k_whir;
    let omega_pre_fold = F::two_adic_generator(log_rs_domain_size);
    let last_cw_commit = *wp.codeword_commits.last().unwrap();
    let mut f_star_full = Vec::with_capacity(final_len + t_fin);
    f_star_full.extend_from_slice(&bc.blinded_message);
    f_star_full.extend_from_slice(&bc.blinded_randomness);

    for q_idx in 0..t_fin {
        let idx = transcript.sample_bits(log_final_dom);
        let zi_root = omega_pre_fold.exp_u64(idx as u64);
        let zi = zi_root.exp_power_of_2(k_whir);

        let src_op = &bc.source_openings[q_idx];
        verify_salted_merkle(
            &hasher,
            last_cw_commit,
            idx,
            &src_op.rows,
            Some(src_op.salt),
            &src_op.merkle_proof,
        )?;
        let src_vals: Vec<EF> = src_op.rows.iter().map(|row| row[0]).collect();
        let f_val = binary_k_fold(src_vals, &last_alphas_round, zi_root);

        let fresh_op = &bc.fresh_main_openings[q_idx];
        verify_salted_merkle(
            &hasher,
            bc.fresh_main_commit,
            idx,
            &fresh_op.rows,
            Some(fresh_op.salt),
            &fresh_op.merkle_proof,
        )?;
        let g_val = fresh_op.rows[0][0];

        let lhs = eval_poly_horner(&f_star_full, zi);
        ensure!(
            lhs == g_val + gamma_fin * f_val,
            "BaseCaseZkProof source spot check failed at q={q_idx}"
        );
    }

    let mut tree_commits = Vec::with_capacity(1 + wp.cs_mask_commits.len());
    tree_commits.push(proof.sumcheck_masks_commit);
    tree_commits.extend_from_slice(&wp.cs_mask_commits);
    let mut tree_widths = vec![sumcheck_mask_lens.len()];
    tree_widths.extend(std::iter::repeat_n(1usize, wp.cs_mask_commits.len()));

    let mask_full_polys: Vec<Vec<EF>> = bc
        .blinded_masks
        .iter()
        .map(|(xm, xr)| {
            let mut v = Vec::with_capacity(xm.len() + xr.len());
            v.extend_from_slice(xm);
            v.extend_from_slice(xr);
            v
        })
        .collect();

    let omega_mask = F::two_adic_generator(p.log_mask_domain);
    for q_idx in 0..p.mask_queries {
        let idx = transcript.sample_bits(p.log_mask_domain);
        let w_pt = omega_mask.exp_u64(idx as u64);

        let fresh_op = &bc.fresh_mask_openings[q_idx];
        verify_salted_merkle(
            &hasher,
            bc.fresh_masks_commit,
            idx,
            &fresh_op.rows,
            Some(fresh_op.salt),
            &fresh_op.merkle_proof,
        )?;

        let mut mask_id = 0usize;
        for (t_idx, (&t_commit, &t_width)) in
            tree_commits.iter().zip(tree_widths.iter()).enumerate()
        {
            let op = &bc.carried_mask_openings[t_idx][q_idx];
            verify_salted_merkle(
                &hasher,
                t_commit,
                idx,
                &op.rows,
                Some(op.salt),
                &op.merkle_proof,
            )?;
            for c in 0..t_width {
                let carried_val = op.rows[0][c];
                let fresh_val = fresh_op.rows[0][mask_id];
                let lhs = eval_poly_horner(&mask_full_polys[mask_id], w_pt);
                ensure!(
                    lhs == fresh_val + gamma_fin * carried_val,
                    "BaseCaseZkProof mask {mask_id} spot check failed at q={q_idx}"
                );
                mask_id += 1;
            }
        }
    }

    Ok(())
}
