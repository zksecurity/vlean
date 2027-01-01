//! HVZK-WHIR prover + Construction 7.2 Masked Base Case (`BaseCaseZkProof`).

use p3_field::{ExtensionField, Field, PrimeCharacteristicRing, TwoAdicField};
use p3_maybe_rayon::prelude::*;
use p3_util::log2_strict_usize;
use rand::rngs::StdRng;
use vlean_zk_verify::{
    codec::{BaseCaseZkProof, SaltedBaseOpening, SaltedEfOpening, ZkWhirProof},
    params::{
        additive_mask_eval_covector, additive_mask_sum_covector, binary_k_fold,
        build_terminal_source_covector, dot_ef, eval_poly_horner, interpolate_quadratic_at_012,
        switch_mask_covector, ZkSwirlParams,
    },
    transcript::{DuplexTranscript, Poseidon2MerkleHasher, EF, F},
};

use crate::{
    extract::ColMajorMatrix,
    prover::DegenerateChallenge,
    salted_merkle::{
        fold_coeffs_by_alphas, grind_pow, random_ef, zk_rs_encode_ef_matrix, CompactBaseMerkle,
        SaltedMerkleTree,
    },
};

/// Convert MLE monomial coefficients into hypercube evaluations in place (subset zeta transform).
pub fn mle_coeffs_to_evals_inplace<T: Field + Copy + Send + Sync>(a: &mut [T]) {
    let n = log2_strict_usize(a.len());
    for b in 0..n {
        let step = 1usize << b;
        let span = step << 1;
        if a.len() >= 4096 {
            a.par_chunks_exact_mut(span).for_each(|chunk| {
                let (lo, hi) = chunk.split_at_mut(step);
                for (u, v) in lo.iter().zip(hi.iter_mut()) {
                    *v += *u;
                }
            });
        } else {
            for i in (0..a.len()).step_by(span) {
                for j in 0..step {
                    let u = i + j;
                    let v = u + step;
                    a[v] += a[u];
                }
            }
        }
    }
}

/// Convert hypercube evaluations into MLE monomial coefficients in place (inverse zeta transform).
pub fn mle_evals_to_coeffs_inplace(a: &mut [EF]) {
    let n = log2_strict_usize(a.len());
    for b in 0..n {
        let step = 1usize << b;
        let span = step << 1;
        a.par_chunks_exact_mut(span).for_each(|chunk| {
            let (lo, hi) = chunk.split_at_mut(step);
            for (u, v) in lo.iter().zip(hi.iter_mut()) {
                *v -= *u;
            }
        });
    }
}

pub fn evals_mobius_eq_hypercube(u: &[EF]) -> Vec<EF> {
    let n = u.len();
    let mut out = vec![EF::ZERO; 1usize << n];
    out[0] = EF::ONE;
    for (i, &ui) in u.iter().enumerate() {
        let w0 = EF::ONE - ui.double();
        let w1 = ui;
        let (lo, hi) = out[..(2usize << i)].split_at_mut(1usize << i);
        lo.par_iter_mut().zip(hi.par_iter_mut()).for_each(|(l, h)| {
            let prev = *l;
            *h = prev * w1;
            *l = prev * w0;
        });
    }
    out
}

fn evals_eq_hypercube_par<Z: Field + Copy + Send + Sync>(x: &[Z]) -> Vec<Z> {
    let n = x.len();
    let mut out = vec![Z::ZERO; 1usize << n];
    out[0] = Z::ONE;
    for (i, &xi) in x.iter().enumerate() {
        let one_m = Z::ONE - xi;
        let (lo, hi) = out[..(2usize << i)].split_at_mut(1usize << i);
        lo.par_iter_mut().zip(hi.par_iter_mut()).for_each(|(l, h)| {
            let prev = *l;
            *h = prev * xi;
            *l = prev * one_m;
        });
    }
    out
}

fn w_evals_accumulate<Z: Field + Copy + Send + Sync>(w_evals: &mut [EF], z: Z, gamma: EF)
where
    EF: ExtensionField<Z>,
{
    let dim = log2_strict_usize(w_evals.len());
    let mut z_pows = Vec::with_capacity(dim);
    let mut cur = z;
    for _ in 0..dim {
        z_pows.push(cur);
        cur = cur.square();
    }
    let evals = evals_eq_hypercube_par(&z_pows);
    for (w, x) in w_evals.iter_mut().zip(evals) {
        *w += gamma * x;
    }
}

/// Evaluate round-`j` partial sum `M_j(x) = sum_{b in {0,1}^{n-1-j}} H(r_{<j}, x, b)`.
pub fn additive_mask_round_eval(
    coeffs: &[EF],
    n_vars: usize,
    deg: usize,
    round: usize,
    prefix_eval: EF,
    suffix_half_sum: EF,
    x: F,
) -> EF {
    let stride = deg + 1;
    let scale = F::TWO.exp_u64((n_vars - 1 - round) as u64);
    let base = round * stride;
    let mut hx = EF::ZERO;
    let mut xp = F::ONE;
    for d in 0..=deg {
        hx += coeffs[base + d] * xp;
        xp *= x;
    }
    (prefix_eval + hx + suffix_half_sum) * scale
}

pub struct MaskGroupOracle {
    pub msgs: Vec<Vec<EF>>,
    pub rands: Vec<Vec<EF>>,
    pub tree: SaltedMerkleTree<EF>,
}

#[derive(Clone)]
pub struct ExtraMaskEquation {
    pub mask_id: usize,
    pub covector: Vec<EF>,
    pub target: EF,
}

pub struct CommittedBaseOracle<'a> {
    pub matrix: &'a ColMajorMatrix<F>,
    pub tree: &'a CompactBaseMerkle,
    pub randomness: &'a [Vec<F>],
    pub salted: bool,
}

#[allow(clippy::too_many_arguments)]
pub fn prove_zk_whir(
    transcript: &mut DuplexTranscript,
    hasher: &Poseidon2MerkleHasher,
    params: &ZkSwirlParams,
    committed_oracles: &[CommittedBaseOracle<'_>],
    stacking_openings: &[Vec<EF>],
    u: &[EF],
    sumcheck_masks_oracle: &MaskGroupOracle,
    pre_whir_mask_eqs: Vec<ExtraMaskEquation>,
    rng: &mut StdRng,
) -> eyre::Result<ZkWhirProof> {
    let k_whir = params.k_whir;
    let num_rounds = params.num_whir_rounds();
    let mut m = params.m_stack;
    let mut log_rs_domain_size = m + params.log_blowup;
    let two_inv = F::TWO.inverse();

    let mu_pow_witness = grind_pow(transcript, params.mu_pow_bits)?;
    let mu = transcript.sample_ext();
    let total_width: usize = committed_oracles.iter().map(|o| o.matrix.width).sum();
    let mu_powers: Vec<EF> = mu.powers().take(total_width).collect();

    // Linear combination first (`EF * F`), then a single parallel zeta transform (`16 MB` vs `800 MB`).
    let mut f_evals: Vec<EF> = (0..(1usize << m))
        .into_par_iter()
        .map(|i| {
            let mut acc = EF::ZERO;
            let mut mp_idx = 0usize;
            for o in committed_oracles {
                let h = o.matrix.height;
                for c in 0..o.matrix.width {
                    acc += mu_powers[mp_idx] * o.matrix.values[c * h + i];
                    mp_idx += 1;
                }
            }
            acc
        })
        .collect();
    mle_coeffs_to_evals_inplace(&mut f_evals);

    let init_rlen = params.initial_rand_len();
    let mut prev_oracle_rand = vec![EF::ZERO; init_rlen];
    let mut col_off = 0usize;
    for o in committed_oracles {
        for c in 0..o.matrix.width {
            if !o.randomness.is_empty() && !o.randomness[c].is_empty() {
                let mu_c = mu_powers[col_off];
                for (dst, &rc) in prev_oracle_rand.iter_mut().zip(o.randomness[c].iter()) {
                    *dst += mu_c * rc;
                }
            }
            col_off += 1;
        }
    }

    let mut w_evals = evals_mobius_eq_hypercube(u);
    let mut claim: EF = stacking_openings
        .iter()
        .flatten()
        .zip(mu_powers.iter())
        .fold(EF::ZERO, |acc, (&op, &mp)| acc + mp * op);

    let mut all_mask_msgs: Vec<Vec<EF>> = sumcheck_masks_oracle.msgs.clone();
    let mut all_mask_rands: Vec<Vec<EF>> = sumcheck_masks_oracle.rands.clone();
    let mut carried_whir_masks: Vec<(usize, Vec<EF>)> = Vec::new();
    let mut extra_mask_eqs = pre_whir_mask_eqs;

    let mut whir_sumcheck_mu_tildes = Vec::with_capacity(num_rounds);
    let mut whir_sumcheck_polys = Vec::with_capacity(num_rounds * k_whir);
    let mut folding_pow_witnesses = Vec::with_capacity(num_rounds * k_whir);
    let mut codeword_commits = Vec::with_capacity(num_rounds - 1);
    let mut cs_mask_commits = Vec::with_capacity(num_rounds - 1);
    let mut cs_mask_trees: Vec<SaltedMerkleTree<EF>> = Vec::with_capacity(num_rounds - 1);
    let mut ood_values = Vec::with_capacity(num_rounds - 1);
    let mut query_phase_pow_witnesses = Vec::with_capacity(num_rounds - 1);
    let mut initial_round_openings: Vec<Vec<SaltedBaseOpening>> =
        vec![Vec::new(); committed_oracles.len()];
    let mut intermediate_round_openings: Vec<Vec<SaltedEfOpening>> =
        Vec::with_capacity(num_rounds.saturating_sub(2));

    let mut all_alphas = Vec::with_capacity(num_rounds * k_whir);
    let mut z0s = Vec::with_capacity(num_rounds - 1);
    let mut zs_all = Vec::with_capacity(num_rounds - 1);
    let mut gammas = Vec::with_capacity(num_rounds - 1);
    let mut prev_ef_tree: Option<SaltedMerkleTree<EF>> = None;

    for r in 0..num_rounds {
        let is_last = r == num_rounds - 1;
        let sc_mask_id = 2 + r;
        let h_coeffs = &all_mask_msgs[sc_mask_id];
        let u_sum_r = additive_mask_sum_covector(k_whir, 2);
        let mu_tilde_r = dot_ef(h_coeffs, &u_sum_r);
        transcript.observe_ext(mu_tilde_r);
        whir_sumcheck_mu_tildes.push(mu_tilde_r);
        extra_mask_eqs.push(ExtraMaskEquation {
            mask_id: sc_mask_id,
            covector: u_sum_r,
            target: mu_tilde_r,
        });

        let eps_r = transcript.sample_ext();
        if eps_r == EF::ZERO {
            return Err(eyre::Report::new(DegenerateChallenge(
                "degenerate WHIR challenge eps_r == 0".into(),
            )));
        }
        let aux_r: EF = carried_whir_masks
            .iter()
            .map(|(id, cov)| dot_ef(&all_mask_msgs[*id], cov))
            .sum();

        let mut sc_claim = eps_r * claim + mu_tilde_r;
        let mut alphas_round = Vec::with_capacity(k_whir);
        let mut prefix_h = EF::ZERO;
        let half_sums: Vec<EF> = (0..k_whir)
            .map(|j| {
                let b = j * 3;
                (h_coeffs[b].double() + h_coeffs[b + 1] + h_coeffs[b + 2]) * two_inv
            })
            .collect();

        for j in 0..k_whir {
            let suffix_h: EF = half_sums[(j + 1)..].iter().copied().sum();
            let aux_term = eps_r * aux_r * two_inv.exp_u64((j + 1) as u64);
            let half = 1usize << (m - j - 1);

            let p_evals: [EF; 2] = if half >= 4096 {
                (0..half)
                    .into_par_iter()
                    .fold(
                        || [EF::ZERO; 2],
                        |mut acc, y| {
                            let f0 = f_evals[y << 1];
                            let f1 = f_evals[(y << 1) + 1];
                            let w0 = w_evals[y << 1];
                            let w1 = w_evals[(y << 1) + 1];
                            acc[0] += f1 * w1;
                            let f2 = f1.double() - f0;
                            let w2 = w1.double() - w0;
                            acc[1] += f2 * w2;
                            acc
                        },
                    )
                    .reduce(|| [EF::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
            } else {
                let mut acc = [EF::ZERO; 2];
                for y in 0..half {
                    let f0 = f_evals[y << 1];
                    let f1 = f_evals[(y << 1) + 1];
                    let w0 = w_evals[y << 1];
                    let w1 = w_evals[(y << 1) + 1];
                    acc[0] += f1 * w1;
                    let f2 = f1.double() - f0;
                    let w2 = w1.double() - w0;
                    acc[1] += f2 * w2;
                }
                acc
            };

            let m1 = additive_mask_round_eval(h_coeffs, k_whir, 2, j, prefix_h, suffix_h, F::ONE);
            let m2 = additive_mask_round_eval(h_coeffs, k_whir, 2, j, prefix_h, suffix_h, F::TWO);
            let s1 = eps_r * p_evals[0] + aux_term + m1;
            let s2 = eps_r * p_evals[1] + aux_term + m2;

            transcript.observe_ext(s1);
            transcript.observe_ext(s2);
            whir_sumcheck_polys.push([s1, s2]);

            folding_pow_witnesses.push(grind_pow(transcript, params.folding_pow_bits)?);
            let alpha = transcript.sample_ext();
            alphas_round.push(alpha);

            let s0 = sc_claim - s1;
            sc_claim = interpolate_quadratic_at_012(&[s0, s1, s2], alpha);

            let b = j * 3;
            prefix_h += h_coeffs[b] + alpha * (h_coeffs[b + 1] + alpha * h_coeffs[b + 2]);

            for y in 0..half {
                let f0 = f_evals[y << 1];
                let f1 = f_evals[(y << 1) + 1];
                f_evals[y] = f0 + alpha * (f1 - f0);
                let w0 = w_evals[y << 1];
                let w1 = w_evals[(y << 1) + 1];
                w_evals[y] = w0 + alpha * (w1 - w0);
            }
            f_evals.truncate(half);
            w_evals.truncate(half);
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

        let r_folded = fold_coeffs_by_alphas(&prev_oracle_rand, &alphas_round);
        let t_r = params.round_queries[r];
        let mut f_next_coeffs = f_evals.clone();
        mle_evals_to_coeffs_inplace(&mut f_next_coeffs);

        if !is_last {
            let next_rlen = (1usize << k_whir) * params.round_queries[r + 1];
            let r_next_fresh: Vec<EF> = (0..next_rlen).map(|_| random_ef(rng)).collect();
            let g_cw = zk_rs_encode_ef_matrix(
                log_rs_domain_size - 1,
                &[f_next_coeffs.clone()],
                std::slice::from_ref(&r_next_fresh),
            );
            let g_tree = SaltedMerkleTree::new(hasher, g_cw, 1 << k_whir, rng, true);
            let g_commit = g_tree.root();
            transcript.observe_commit(g_commit);
            codeword_commits.push(g_commit);

            let s_pad = random_ef(rng);
            let mut cs_msg = Vec::with_capacity(t_r + 1);
            cs_msg.extend_from_slice(&r_folded);
            cs_msg.push(s_pad);
            let cs_rand: Vec<EF> = (0..params.mask_queries).map(|_| random_ef(rng)).collect();
            let cs_cw = zk_rs_encode_ef_matrix(
                params.log_mask_domain,
                &[cs_msg.clone()],
                std::slice::from_ref(&cs_rand),
            );
            let cs_tree = SaltedMerkleTree::new(hasher, cs_cw, 1, rng, true);
            let cs_commit = cs_tree.root();
            transcript.observe_commit(cs_commit);
            cs_mask_commits.push(cs_commit);
            cs_mask_trees.push(cs_tree);

            let cs_mask_id = all_mask_msgs.len();
            all_mask_msgs.push(cs_msg.clone());
            all_mask_rands.push(cs_rand);

            let z0 = transcript.sample_ext();
            if z0 == EF::ZERO {
                return Err(eyre::Report::new(DegenerateChallenge(
                    "degenerate WHIR OOD point z0 == 0".into(),
                )));
            }
            let y0 = eval_poly_horner(&f_next_coeffs, z0)
                + eval_poly_horner(&cs_msg, z0) * z0.exp_u64(f_next_coeffs.len() as u64);
            transcript.observe_ext(y0);
            ood_values.push(y0);
            z0s.push(z0);

            query_phase_pow_witnesses.push(grind_pow(transcript, params.query_pow_bits)?);
            let query_bits = log_rs_domain_size - k_whir;
            let omega = F::two_adic_generator(log_rs_domain_size);
            let mut zs_round = Vec::with_capacity(t_r);
            let mut ys_round = Vec::with_capacity(t_r);
            if r > 0 {
                intermediate_round_openings.push(Vec::with_capacity(t_r));
            }

            let indices: Vec<usize> = (0..t_r)
                .map(|_| transcript.sample_bits(query_bits))
                .collect();
            if r == 0 {
                // Batch-open all `t_r` coset queries per oracle via streaming chunked RS re-encoding.
                let mut batch_openings: Vec<_> = committed_oracles
                    .iter()
                    .map(|o| {
                        o.tree
                            .open_batch(o.matrix, o.randomness, params.log_blowup, &indices)
                    })
                    .collect();
                for (q_i, &index) in indices.iter().enumerate() {
                    let zi_root = omega.exp_u64(index as u64);
                    let zi = zi_root.exp_power_of_2(k_whir);
                    let mut cw_vals = vec![EF::ZERO; 1 << k_whir];
                    let mut mp_iter = mu_powers.iter();
                    for (com_idx, o) in committed_oracles.iter().enumerate() {
                        let (rows, salt, proof) =
                            core::mem::take(&mut batch_openings[com_idx][q_i]);
                        for c in 0..o.matrix.width {
                            let mp = *mp_iter.next().unwrap();
                            for j in 0..(1 << k_whir) {
                                cw_vals[j] += mp * rows[j][c];
                            }
                        }
                        initial_round_openings[com_idx].push(SaltedBaseOpening {
                            rows,
                            salt: if o.salted { Some(salt) } else { None },
                            merkle_proof: proof,
                        });
                    }
                    let yi = binary_k_fold(cw_vals, &alphas_round, zi_root);
                    zs_round.push(zi);
                    ys_round.push(yi);
                }
            } else {
                let tree = prev_ef_tree.as_ref().unwrap();
                for index in indices {
                    let zi_root = omega.exp_u64(index as u64);
                    let zi = zi_root.exp_power_of_2(k_whir);
                    let (rows, salt, proof) = tree.open(index);
                    let vals: Vec<EF> = rows.iter().map(|row| row[0]).collect();
                    intermediate_round_openings[r - 1].push(SaltedEfOpening {
                        rows,
                        salt,
                        merkle_proof: proof,
                    });
                    let yi = binary_k_fold(vals, &alphas_round, zi_root);
                    zs_round.push(zi);
                    ys_round.push(yi);
                }
            }

            let gamma = transcript.sample_ext();
            claim += gamma * y0;
            for (&yi, gp) in ys_round.iter().zip(gamma.powers().skip(2)) {
                claim += gp * yi;
            }
            w_evals_accumulate(&mut w_evals, z0, gamma);
            for (&zi, gp) in zs_round.iter().zip(gamma.powers().skip(2)) {
                w_evals_accumulate(&mut w_evals, zi, gp);
            }
            let cs_cov = switch_mask_covector(f_next_coeffs.len(), t_r, 1, z0, gamma, &zs_round);
            carried_whir_masks.push((cs_mask_id, cs_cov));

            gammas.push(gamma);
            zs_all.push(zs_round);
            prev_ef_tree = Some(g_tree);
            prev_oracle_rand = r_next_fresh;
            m -= k_whir;
            log_rs_domain_size -= 1;
        } else {
            let f_final = f_next_coeffs;
            let r_final = r_folded;
            let w_final =
                build_terminal_source_covector(params, u, &all_alphas, &z0s, &zs_all, &gammas);

            let beta_base = transcript.sample_ext();
            let num_masks = all_mask_msgs.len();
            let mut joint_mask_covs: Vec<Vec<EF>> = all_mask_msgs
                .iter()
                .map(|msg| vec![EF::ZERO; msg.len()])
                .collect();
            for (id, cov) in &carried_whir_masks {
                for (dst, &c) in joint_mask_covs[*id].iter_mut().zip(cov.iter()) {
                    *dst += c;
                }
            }
            for (eq, bp) in extra_mask_eqs.iter().zip(beta_base.powers().skip(1)) {
                for (dst, &c) in joint_mask_covs[eq.mask_id]
                    .iter_mut()
                    .zip(eq.covector.iter())
                {
                    *dst += bp * c;
                }
            }

            let log_final_dom = log_rs_domain_size - k_whir;
            let g_msg: Vec<EF> = (0..f_final.len()).map(|_| random_ef(rng)).collect();
            let g_rand: Vec<EF> = (0..r_final.len()).map(|_| random_ef(rng)).collect();
            let g_cw = zk_rs_encode_ef_matrix(
                log_final_dom,
                std::slice::from_ref(&g_msg),
                std::slice::from_ref(&g_rand),
            );
            let fresh_main_tree = SaltedMerkleTree::new(hasher, g_cw, 1, rng, true);
            let fresh_main_commit = fresh_main_tree.root();
            transcript.observe_commit(fresh_main_commit);

            let mut s_prime_msgs = Vec::with_capacity(num_masks);
            let mut s_prime_rands = Vec::with_capacity(num_masks);
            for id in 0..num_masks {
                s_prime_msgs.push(
                    (0..all_mask_msgs[id].len())
                        .map(|_| random_ef(rng))
                        .collect(),
                );
                s_prime_rands.push((0..params.mask_queries).map(|_| random_ef(rng)).collect());
            }
            let fresh_masks_cw =
                zk_rs_encode_ef_matrix(params.log_mask_domain, &s_prime_msgs, &s_prime_rands);
            let fresh_masks_tree = SaltedMerkleTree::new(hasher, fresh_masks_cw, 1, rng, true);
            let fresh_masks_commit = fresh_masks_tree.root();
            transcript.observe_commit(fresh_masks_commit);

            let mut mu_g = dot_ef(&g_msg, &w_final);
            for id in 0..num_masks {
                mu_g += dot_ef(&s_prime_msgs[id], &joint_mask_covs[id]);
            }
            transcript.observe_ext(mu_g);

            let gamma_fin = transcript.sample_ext();
            let blinded_message: Vec<EF> = g_msg
                .iter()
                .zip(f_final.iter())
                .map(|(&g, &f)| g + gamma_fin * f)
                .collect();
            let blinded_randomness: Vec<EF> = g_rand
                .iter()
                .zip(r_final.iter())
                .map(|(&rg, &rf)| rg + gamma_fin * rf)
                .collect();
            for &v in &blinded_message {
                transcript.observe_ext(v);
            }
            for &v in &blinded_randomness {
                transcript.observe_ext(v);
            }

            let mut blinded_masks = Vec::with_capacity(num_masks);
            for id in 0..num_masks {
                let xm: Vec<EF> = s_prime_msgs[id]
                    .iter()
                    .zip(all_mask_msgs[id].iter())
                    .map(|(&sp, &xi)| sp + gamma_fin * xi)
                    .collect();
                let xr: Vec<EF> = s_prime_rands[id]
                    .iter()
                    .zip(all_mask_rands[id].iter())
                    .map(|(&rp, &ri)| rp + gamma_fin * ri)
                    .collect();
                for &v in xm.iter().chain(xr.iter()) {
                    transcript.observe_ext(v);
                }
                blinded_masks.push((xm, xr));
            }

            let base_pow_witness = grind_pow(transcript, params.base_pow_bits)?;

            let src_tree = prev_ef_tree.as_ref().unwrap();
            let src_positions: Vec<usize> = (0..t_r)
                .map(|_| transcript.sample_bits(log_final_dom))
                .collect();
            let mut source_openings = Vec::with_capacity(t_r);
            let mut fresh_main_openings = Vec::with_capacity(t_r);
            for idx in src_positions {
                let (rows, salt, proof) = src_tree.open(idx);
                source_openings.push(SaltedEfOpening {
                    rows,
                    salt,
                    merkle_proof: proof,
                });
                let (frows, fsalt, fproof) = fresh_main_tree.open(idx);
                fresh_main_openings.push(SaltedEfOpening {
                    rows: frows,
                    salt: fsalt,
                    merkle_proof: fproof,
                });
            }

            let mask_positions: Vec<usize> = (0..params.mask_queries)
                .map(|_| transcript.sample_bits(params.log_mask_domain))
                .collect();
            let mut carried_mask_openings = Vec::with_capacity(1 + cs_mask_trees.len());
            let mut sc_ops = Vec::with_capacity(params.mask_queries);
            for &idx in &mask_positions {
                let (rows, salt, proof) = sumcheck_masks_oracle.tree.open(idx);
                sc_ops.push(SaltedEfOpening {
                    rows,
                    salt,
                    merkle_proof: proof,
                });
            }
            carried_mask_openings.push(sc_ops);
            for ctree in &cs_mask_trees {
                let mut ops = Vec::with_capacity(params.mask_queries);
                for &idx in &mask_positions {
                    let (rows, salt, proof) = ctree.open(idx);
                    ops.push(SaltedEfOpening {
                        rows,
                        salt,
                        merkle_proof: proof,
                    });
                }
                carried_mask_openings.push(ops);
            }
            let mut fresh_mask_openings = Vec::with_capacity(params.mask_queries);
            for &idx in &mask_positions {
                let (rows, salt, proof) = fresh_masks_tree.open(idx);
                fresh_mask_openings.push(SaltedEfOpening {
                    rows,
                    salt,
                    merkle_proof: proof,
                });
            }

            return Ok(ZkWhirProof {
                mu_pow_witness,
                whir_sumcheck_mu_tildes,
                whir_sumcheck_polys,
                folding_pow_witnesses,
                codeword_commits,
                cs_mask_commits,
                ood_values,
                query_phase_pow_witnesses,
                initial_round_openings,
                intermediate_round_openings,
                base_case: BaseCaseZkProof {
                    fresh_main_commit,
                    fresh_masks_commit,
                    mu_g,
                    blinded_message,
                    blinded_randomness,
                    blinded_masks,
                    base_pow_witness,
                    source_openings,
                    fresh_main_openings,
                    carried_mask_openings,
                    fresh_mask_openings,
                },
            });
        }
    }
    unreachable!("num_rounds >= 2")
}
