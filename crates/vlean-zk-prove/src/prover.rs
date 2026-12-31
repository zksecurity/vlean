//! ZK-SWIRL keygen and prover (Committed LogUp + Libra ZeroCheck + Masked Stacking with W_wrap + HVZK-WHIR).

use eyre::{ensure, Result};
use openvm_cpu_backend::CpuBackend;
use openvm_stark_backend::prover::ProvingContext;
use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
use p3_field::{
    batch_multiplicative_inverse, BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32,
};
use p3_maybe_rayon::prelude::*;
use rand::{rngs::StdRng, Rng, SeedableRng};
use vlean_zk_verify::{
    air::{eval_dag_ef, eval_group_rg, AirVk, DagNode, StackedLayoutDesc},
    codec::{encode_proof, ZkProof},
    params::{
        additive_mask_eval_covector, additive_mask_sum_covector, dot_ef, evals_eq_hypercube_serial,
        ZkSwirlParams,
    },
    transcript::{DuplexTranscript, Poseidon2MerkleHasher, EF, F},
    vk::{ZkVerifyingKey, CODEC_VERSION},
};

use crate::{
    extract::{check_trailing_dummy_rows, extract_air_vk, stack_matrices, ColMajorMatrix},
    salted_merkle::{
        grind_pow, os_rng, random_ef, random_f, zk_rs_encode_base_matrix, zk_rs_encode_ef_matrix,
        SaltedMerkleTree,
    },
    whir_prover::{
        additive_mask_round_eval, prove_zk_whir, CommittedBaseOracle, ExtraMaskEquation,
        MaskGroupOracle,
    },
    Circuit,
};

pub type PB = CpuBackend<SC>;

/// Proving key holding the verifying key plus precomputed public preprocessed trace data.
#[derive(Clone)]
pub struct ZkProvingKey {
    pub vk: ZkVerifyingKey,
    pub pre_col_majors: Vec<ColMajorMatrix<F>>,
    /// Raw cached row-major values per AIR (empty when AIR has no cached columns), for trailing checks.
    pub raw_cached_vals: Vec<Vec<F>>,
    pub pre_stacked_matrix: ColMajorMatrix<F>,
    pub pre_tree: SaltedMerkleTree<F>,
}

/// The heights of an AIR: live, effective live and padded, and whether its trailing rows are reused.
type PlannedHeights = (usize, usize, usize, bool);

/// Precompute and validate per-AIR heights, rounded `m_stack`, and `ZkSwirlParams` BEFORE
/// allocating any trace matrices or commitments.
#[cfg(test)]
pub(crate) fn plan_keygen_geometry(
    log_heights: &[usize],
    log_blowup: usize,
    reuse_trailing: Option<&[bool]>,
) -> Result<(Vec<PlannedHeights>, usize, ZkSwirlParams)> {
    plan_keygen_geometry_with_log_final(log_heights, log_blowup, 7, reuse_trailing)
}

pub(crate) fn plan_keygen_geometry_with_log_final(
    log_heights: &[usize],
    log_blowup: usize,
    log_final: usize,
    reuse_trailing: Option<&[bool]>,
) -> Result<(Vec<PlannedHeights>, usize, ZkSwirlParams)> {
    const MIN_LOG_HEIGHT: usize = 7; // 128
    ensure!(!log_heights.is_empty(), "circuit has no AIRs");
    ensure!(
        (1..=8).contains(&log_blowup),
        "invalid log_blowup {log_blowup}"
    );
    ensure!(
        (1..=16).contains(&log_final),
        "invalid log_final {log_final}"
    );
    if let Some(flags) = reuse_trailing {
        ensure!(
            flags.len() == log_heights.len(),
            "reuse_trailing len {} != log_heights len {}",
            flags.len(),
            log_heights.len()
        );
    }

    let mut per_air = Vec::with_capacity(log_heights.len());
    let mut n_max = 0usize;
    for (i, &lh) in log_heights.iter().enumerate() {
        ensure!(lh <= 26, "AIR {i}: log_height {lh} exceeds BabyBear domain");
        let reuse = reuse_trailing.map(|f| f[i]).unwrap_or(false) && lh >= MIN_LOG_HEIGHT;
        let padded_log = if reuse {
            lh
        } else {
            (lh + 1).max(MIN_LOG_HEIGHT)
        };
        ensure!(
            padded_log + log_blowup < 27,
            "AIR {i}: padded log_height {padded_log} + log_blowup {log_blowup} >= 27"
        );
        let live_h = 1usize << lh;
        let padded_h = 1usize << padded_log;
        let h_eff = if reuse { live_h - 64 } else { live_h };
        n_max = n_max.max(padded_log);
        per_air.push((live_h, h_eff, padded_h, reuse));
    }

    // Choose m_stack >= max(log_final + 12, n_max) such that (m_stack - log_final) % 4 == 0 (k_whir = 4).
    let mut m_stack = (log_final + 12).max(n_max);
    while !(m_stack - log_final).is_multiple_of(4) {
        m_stack += 1;
    }
    ensure!(
        m_stack + log_blowup < 27,
        "rounded m_stack {m_stack} + log_blowup {log_blowup} >= 27 (BabyBear two-adicity)"
    );
    let params =
        ZkSwirlParams::default_100_bit_with_log_final(m_stack, n_max, log_blowup, log_final)?;
    params.validate_geometry()?;
    Ok((per_air, m_stack, params))
}

/// Generate a proving/verifying key pair for `circuit`.
///
/// `reuse_trailing`: if `Some(flags)` (len == `airs.len()`), AIR `i` with `flags[i] == true`
/// and `live_height >= 128` pins `padded_height = live_height`, `effective_live_height = live_height - 64`
/// (saving 2x height on large tables guaranteed to leave `>= 66` trailing zero-count dummy rows);
/// all other AIRs use universal doubling `padded_height = max(2 * live_height, 128)`,
/// `effective_live_height = live_height`.
pub fn keygen_impl(
    circuit: &Circuit,
    log_blowup: usize,
    reuse_trailing: Option<&[bool]>,
) -> Result<(ZkProvingKey, ZkVerifyingKey)> {
    keygen_impl_with_log_final(circuit, log_blowup, 7, reuse_trailing)
}

pub fn keygen_impl_with_log_final(
    circuit: &Circuit,
    log_blowup: usize,
    log_final: usize,
    reuse_trailing: Option<&[bool]>,
) -> Result<(ZkProvingKey, ZkVerifyingKey)> {
    let num_airs = circuit.airs.len();
    ensure!(num_airs > 0, "circuit has no AIRs");
    ensure!(
        circuit.log_heights.len() == num_airs,
        "circuit log_heights len {} != airs len {num_airs}",
        circuit.log_heights.len()
    );
    let (planned, m_stack, params) = plan_keygen_geometry_with_log_final(
        &circuit.log_heights,
        log_blowup,
        log_final,
        reuse_trailing,
    )?;

    // Index cached matrices by air_id (at most one per AIR).
    let mut cached_by_air: Vec<Option<&p3_matrix::dense::RowMajorMatrix<F>>> = vec![None; num_airs];
    for (aid, mat) in &circuit.cached {
        ensure!(*aid < num_airs, "cached air_id {aid} out of bounds");
        ensure!(
            cached_by_air[*aid].is_none(),
            "duplicate cached matrix for AIR {aid}"
        );
        cached_by_air[*aid] = Some(mat);
    }

    let mut airs = Vec::with_capacity(num_airs);
    let mut pre_col_majors = Vec::with_capacity(num_airs);
    let mut raw_cached_vals = Vec::with_capacity(num_airs);

    for i in 0..num_airs {
        let (live_h, h_eff, padded_h, reuse) = planned[i];
        let air_vk = extract_air_vk(
            i,
            &circuit.airs[i],
            live_h,
            h_eff,
            padded_h,
            cached_by_air[i],
        )?;

        // If `reuse_trailing` is enabled on a cached AIR, enforce identical cached tail at keygen.
        if reuse {
            if let Some(cm) = cached_by_air[i] {
                let wc = air_vk.total_cached_width();
                let last_c = &cm.values[(live_h - 1) * wc..live_h * wc];
                for r in (h_eff - 1)..(live_h - 1) {
                    ensure!(
                        &cm.values[r * wc..(r + 1) * wc] == last_c,
                        "AIR {i}: cached table differs in trailing window at row {r}"
                    );
                }
            }
        }

        // Build deterministic public preprocessed matrix: `[cached_cols..., sel, first, last]`.
        let total_cached = air_vk.total_cached_width();
        let pre_w = air_vk.pre_width();
        let mut pre_cm = vec![F::ZERO; padded_h * pre_w];
        if let Some(cm) = cached_by_air[i] {
            for c in 0..total_cached {
                let col_off = c * padded_h;
                for r in 0..h_eff {
                    pre_cm[col_off + r] = cm.values[r * total_cached + c];
                }
                // Public wrap-around copy: row[h_eff] = row[0]
                pre_cm[col_off + h_eff] = cm.values[c];
            }
            raw_cached_vals.push(cm.values.clone());
        } else {
            raw_cached_vals.push(Vec::new());
        }
        let sel_col = total_cached * padded_h;
        let first_col = (total_cached + 1) * padded_h;
        let last_col = (total_cached + 2) * padded_h;
        for r in 0..h_eff {
            pre_cm[sel_col + r] = F::ONE;
        }
        pre_cm[first_col] = F::ONE;
        pre_cm[last_col + (h_eff - 1)] = F::ONE;

        pre_col_majors.push(ColMajorMatrix::new(pre_cm, pre_w, padded_h));
        airs.push(air_vk);
    }

    let mut sorted_order: Vec<usize> = (0..num_airs).collect();
    sorted_order.sort_by_key(|&i| (core::cmp::Reverse(airs[i].padded_height), airs[i].air_id));

    let main_meta: Vec<(usize, usize)> = sorted_order
        .iter()
        .map(|&i| (airs[i].common_width, airs[i].log_height))
        .collect();
    let pre_meta: Vec<(usize, usize)> = sorted_order
        .iter()
        .map(|&i| (airs[i].pre_width(), airs[i].log_height))
        .collect();
    let fr_meta: Vec<(usize, usize)> = sorted_order
        .iter()
        .map(|&i| (airs[i].fr_base_width(), airs[i].log_height))
        .collect();

    let main_layout = StackedLayoutDesc::build(m_stack, &main_meta)?;
    let pre_layout = StackedLayoutDesc::build(m_stack, &pre_meta)?;
    let fr_layout = StackedLayoutDesc::build(m_stack, &fr_meta)?;

    let pre_sorted_refs: Vec<&ColMajorMatrix<F>> =
        sorted_order.iter().map(|&i| &pre_col_majors[i]).collect();
    let pre_stacked_matrix = stack_matrices(&pre_layout, &pre_sorted_refs)?;
    let hasher = Poseidon2MerkleHasher::new();
    let mut dummy_rng = StdRng::seed_from_u64(0);
    let (pre_cw, _) =
        zk_rs_encode_base_matrix(log_blowup, 0, &pre_stacked_matrix, &mut dummy_rng, false);
    let pre_tree =
        SaltedMerkleTree::new(&hasher, pre_cw, 1 << params.k_whir, &mut dummy_rng, false);
    let pre_commit = pre_tree.root().map(|x| x.as_canonical_u32());

    let vk = ZkVerifyingKey {
        codec_version: CODEC_VERSION,
        params,
        sorted_order,
        pre_commit,
        airs,
        main_layout,
        pre_layout,
        fr_layout,
    };
    vk.validate()?;

    let pk = ZkProvingKey {
        vk: vk.clone(),
        pre_col_majors,
        raw_cached_vals,
        pre_stacked_matrix,
        pre_tree,
    };
    Ok((pk, vk))
}

fn eval_dag_base(
    a: &AirVk,
    pre: &ColMajorMatrix<F>,
    main: &ColMajorMatrix<F>,
    publics: &[F],
    r: usize,
    out: &mut Vec<F>,
) {
    out.clear();
    let h = a.padded_height;
    let r_next = (r + 1) % h;
    let total_cached = a.total_cached_width();
    let num_cached_parts = a.cached_widths.len();
    let sel = pre.values[total_cached * h + r];
    let first = pre.values[(total_cached + 1) * h + r];
    let last = pre.values[(total_cached + 2) * h + r];
    let trans = sel - last;
    for node in &a.nodes {
        let v = match *node {
            DagNode::Main { part, is_next, col } => {
                let row = if is_next { r_next } else { r };
                if part < num_cached_parts {
                    pre.values[col * h + row]
                } else {
                    main.values[col * h + row]
                }
            }
            DagNode::Public(i) => publics[i],
            DagNode::First => first,
            DagNode::Last => last,
            DagNode::Trans => trans,
            DagNode::Const(c) => F::from_u32(c),
            DagNode::Add(x, y) => out[x] + out[y],
            DagNode::Sub(x, y) => out[x] - out[y],
            DagNode::Neg(x) => -out[x],
            DagNode::Mul(x, y) => out[x] * out[y],
        };
        out.push(v);
    }
}

fn col_major_to_ef_rows(mat: &ColMajorMatrix<F>, rot: bool) -> Vec<Vec<EF>> {
    let h = mat.height;
    let w = mat.width;
    (0..h)
        .into_par_iter()
        .map(|i| {
            let src = if rot { (i + 1) % h } else { i };
            (0..w).map(|c| EF::from(mat.values[c * h + src])).collect()
        })
        .collect()
}

fn col_major_fr_to_ef_rows(mat: &ColMajorMatrix<F>) -> Vec<Vec<EF>> {
    let h = mat.height;
    let n_groups = mat.width / 4;
    (0..h)
        .into_par_iter()
        .map(|r| {
            (0..n_groups)
                .map(|g| EF::from_basis_coefficients_fn(|b| mat.values[(4 * g + b) * h + r]))
                .collect()
        })
        .collect()
}

fn fold_rows_inplace(rows: &mut Vec<Vec<EF>>, r: EF) {
    let half = rows.len() / 2;
    let next: Vec<Vec<EF>> = (0..half)
        .into_par_iter()
        .map(|y| {
            let a = &rows[2 * y];
            let b = &rows[2 * y + 1];
            a.iter()
                .zip(b.iter())
                .map(|(&x0, &x1)| x0 + r * (x1 - x0))
                .collect()
        })
        .collect();
    *rows = next;
}

fn fold_vec_inplace(v: &mut Vec<EF>, r: EF) {
    let half = v.len() / 2;
    let next: Vec<EF> = (0..half)
        .into_par_iter()
        .map(|y| v[2 * y] + r * (v[2 * y + 1] - v[2 * y]))
        .collect();
    *v = next;
}

fn compute_fraction_traces(
    pk: &ZkProvingKey,
    main_col_majors: &[ColMajorMatrix<F>],
    public_values: &[Vec<F>],
    alpha: EF,
    beta_pows: &[EF],
    rng: &mut StdRng,
) -> Result<(Vec<ColMajorMatrix<F>>, EF)> {
    let vk = &pk.vk;
    let seeds: Vec<[u8; 32]> = (0..vk.sorted_order.len()).map(|_| rng.random()).collect();
    let results: Result<Vec<(ColMajorMatrix<F>, EF)>> = vk
        .sorted_order
        .par_iter()
        .zip(seeds.par_iter())
        .map(|(&air_idx, &seed)| {
            let a = &vk.airs[air_idx];
            let h = a.padded_height;
            let live_h = a.effective_live_height;
            let n_groups = a.logup_groups.len();
            let mut fr_cm = vec![F::ZERO; h * 4 * n_groups];
            if n_groups == 0 {
                return Ok((ColMajorMatrix::new(fr_cm, 0, h), EF::ZERO));
            }

            let n_ints = a.interactions.len();
            let live_frs: Result<Vec<(Vec<EF>, EF)>> = (0..live_h)
                .into_par_iter()
                .map(|r| {
                    let mut bvals = Vec::with_capacity(a.nodes.len());
                    eval_dag_base(
                        a,
                        &pk.pre_col_majors[air_idx],
                        &main_col_majors[air_idx],
                        &public_values[air_idx],
                        r,
                        &mut bvals,
                    );
                    let mut denoms = Vec::with_capacity(n_ints);
                    let mut nums = Vec::with_capacity(n_ints);
                    for (ii, it) in a.interactions.iter().enumerate() {
                        let mut acc = EF::ZERO;
                        for (k, &m) in it.message.iter().enumerate() {
                            acc += beta_pows[k] * bvals[m];
                        }
                        acc += beta_pows[it.message.len()] * (F::from_u16(it.bus) + F::ONE);
                        let denom = alpha - acc;
                        ensure!(
                            denom != EF::ZERO,
                            "degenerate Committed LogUp denominator == 0 on AIR {air_idx} row {r} interaction {ii}"
                        );
                        denoms.push(denom);
                        nums.push(bvals[it.count]);
                    }
                    let invs = batch_multiplicative_inverse(&denoms);
                    let mut row_frs = Vec::with_capacity(n_groups);
                    let mut row_sum = EF::ZERO;
                    for g in &a.logup_groups {
                        let mut s = EF::ZERO;
                        for &ii in &g.interaction_indices {
                            s += invs[ii] * nums[ii];
                        }
                        row_frs.push(s);
                        row_sum += s;
                    }
                    Ok((row_frs, row_sum))
                })
                .collect();
            let live_frs = live_frs?;

            let mut air_sum = EF::ZERO;
            for (r, (row_frs, rsum)) in live_frs.into_iter().enumerate() {
                air_sum += rsum;
                for (g_idx, fr) in row_frs.into_iter().enumerate() {
                    let coeffs = <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&fr);
                    for b in 0..4 {
                        fr_cm[(4 * g_idx + b) * h + r] = coeffs[b];
                    }
                }
            }

            let mut local_rng = StdRng::from_seed(seed);
            for g_idx in 0..n_groups {
                for b in 0..4 {
                    let col_off = (4 * g_idx + b) * h;
                    for r in live_h..h {
                        fr_cm[col_off + r] = random_f(&mut local_rng);
                    }
                }
            }

            Ok((ColMajorMatrix::new(fr_cm, 4 * n_groups, h), air_sum))
        })
        .collect();

    let results = results?;
    let total_sum = results.iter().map(|(_, s)| *s).sum();
    let mats = results.into_iter().map(|(m, _)| m).collect();
    Ok((mats, total_sum))
}

/// Prove a fixed-shape witness in `tables` using OS randomness, returning canonical `vlean-z0-1` bytes.
pub fn prove_impl(pk: &ZkProvingKey, tables: ProvingContext<PB>) -> Result<Vec<u8>> {
    let vk = &pk.vk;
    let num_airs = vk.airs.len();
    ensure!(
        tables.per_trace.len() == num_airs,
        "witness AIR count {} != expected {num_airs}",
        tables.per_trace.len()
    );

    // Order traces by air_id and validate exact heights, widths, and public value lengths.
    let mut by_air: Vec<Option<&openvm_stark_backend::prover::AirProvingContext<PB>>> =
        vec![None; num_airs];
    for (aid, ctx) in &tables.per_trace {
        ensure!(*aid < num_airs, "witness air_id {aid} out of bounds");
        ensure!(by_air[*aid].is_none(), "duplicate witness for AIR {aid}");
        by_air[*aid] = Some(ctx);
    }

    let mut rng = os_rng()?;
    let mut main_col_majors = Vec::with_capacity(num_airs);
    let mut public_values = Vec::with_capacity(num_airs);

    for i in 0..num_airs {
        let a = &vk.airs[i];
        let ctx = by_air[i].ok_or_else(|| eyre::eyre!("missing witness for AIR {i}"))?;
        let common = &ctx.common_main;
        ensure!(
            common.width == a.common_width,
            "AIR {i}: common width {} != expected {}",
            common.width,
            a.common_width
        );
        ensure!(
            common.values.len() == a.live_height * a.common_width,
            "AIR {i}: witness height {} != pinned live_height {}",
            common.values.len() / a.common_width.max(1),
            a.live_height
        );
        ensure!(
            ctx.public_values.len() == a.num_public_values,
            "AIR {i}: public_values len {} != expected {}",
            ctx.public_values.len(),
            a.num_public_values
        );

        // Enforce trailing-dummy precondition when `effective_live_height < live_height` (`ReuseTrailing`).
        check_trailing_dummy_rows(
            a,
            &pk.raw_cached_vals[i],
            &common.values,
            &ctx.public_values,
        )?;

        // Pad witness column-major matrix:
        //   rows 0..h_eff: live witness rows
        //   row h_eff:     exact copy of row 0 (cryptographically enforced by W_wrap!)
        //   rows h_eff+1..padded_height: >= 63 independent rejection-sampled OS-random F elements
        let h_eff = a.effective_live_height;
        let pad_h = a.padded_height;
        let cw = a.common_width;
        let mut main_cm = vec![F::ZERO; pad_h * cw];
        for c in 0..cw {
            let col_off = c * pad_h;
            for r in 0..h_eff {
                main_cm[col_off + r] = common.values[r * cw + c];
            }
            main_cm[col_off + h_eff] = common.values[c];
            for r in (h_eff + 1)..pad_h {
                main_cm[col_off + r] = random_f(&mut rng);
            }
        }
        main_col_majors.push(ColMajorMatrix::new(main_cm, cw, pad_h));
        public_values.push(ctx.public_values.clone());
    }

    let proof = prove_prepared(pk, &main_col_majors, &public_values, &mut rng)?;
    encode_proof(vk, &proof)
}

/// Core prover operating on padded column-major traces (internal / negative-test harnesses).
pub(crate) fn prove_prepared(
    pk: &ZkProvingKey,
    main_col_majors: &[ColMajorMatrix<F>],
    public_values: &[Vec<F>],
    rng: &mut StdRng,
) -> Result<ZkProof> {
    let vk = &pk.vk;
    let p = &vk.params;
    let hasher = Poseidon2MerkleHasher::new();
    let mut transcript = DuplexTranscript::new();

    // 1. Stack & ZK-commit `common_main`
    let main_sorted_refs: Vec<&ColMajorMatrix<F>> = vk
        .sorted_order
        .iter()
        .map(|&i| &main_col_majors[i])
        .collect();
    let main_mat = stack_matrices(&vk.main_layout, &main_sorted_refs)?;
    let (main_cw, main_rands) =
        zk_rs_encode_base_matrix(p.log_blowup, p.initial_rand_len(), &main_mat, rng, true);
    let main_tree = SaltedMerkleTree::new(&hasher, main_cw, 1 << p.k_whir, rng, true);
    let common_main_commit = main_tree.root();

    // 0. Bind full VK digest FIRST in transcript!
    let vk_digest = vk.compute_digest();
    let pre_commit = vk.pre_commit_digest()?;
    transcript.observe_commit(vk_digest);
    transcript.observe_commit(pre_commit);
    transcript.observe_commit(common_main_commit);

    for &i in &vk.sorted_order {
        transcript.observe(F::from_usize(vk.airs[i].log_height));
        for &pv in &public_values[i] {
            transcript.observe(pv);
        }
    }

    // 2. Committed LogUp
    let logup_pow_witness = grind_pow(&mut transcript, p.logup_pow_bits)?;
    let alpha = transcript.sample_ext();
    let beta = transcript.sample_ext();
    let max_msg_len = vk
        .airs
        .iter()
        .flat_map(|a| a.interactions.iter().map(|it| it.message.len()))
        .max()
        .unwrap_or(0);
    let beta_pows: Vec<EF> = beta.powers().take(max_msg_len + 2).collect();

    let (fr_mats, total_logup_sum) =
        compute_fraction_traces(pk, main_col_majors, public_values, alpha, &beta_pows, rng)?;
    ensure!(
        total_logup_sum == EF::ZERO,
        "Committed LogUp global bus sum is non-zero (unsatisfied bus balance)"
    );
    let fr_refs: Vec<&ColMajorMatrix<F>> = fr_mats.iter().collect();
    let fr_mat = stack_matrices(&vk.fr_layout, &fr_refs)?;
    let (fr_cw, fr_rands) =
        zk_rs_encode_base_matrix(p.log_blowup, p.initial_rand_len(), &fr_mat, rng, true);
    let fr_tree = SaltedMerkleTree::new(&hasher, fr_cw, 1 << p.k_whir, rng, true);
    let fraction_commit = fr_tree.root();
    transcript.observe_commit(fraction_commit);

    // Commit all 5 independent uniform sumcheck masks in one salted tree.
    let sc_lens = p.sumcheck_mask_lens();
    let sc_msgs: Vec<Vec<EF>> = sc_lens
        .iter()
        .map(|&l| (0..l).map(|_| random_ef(rng)).collect())
        .collect();
    let sc_rands: Vec<Vec<EF>> = sc_lens
        .iter()
        .map(|_| (0..p.mask_queries).map(|_| random_ef(rng)).collect())
        .collect();
    let sc_cw = zk_rs_encode_ef_matrix(p.log_mask_domain, &sc_msgs, &sc_rands);
    let sc_tree = SaltedMerkleTree::new(&hasher, sc_cw, 1, rng, true);
    let sumcheck_masks_commit = sc_tree.root();
    transcript.observe_commit(sumcheck_masks_commit);
    let sumcheck_masks_oracle = MaskGroupOracle {
        msgs: sc_msgs,
        rands: sc_rands,
        tree: sc_tree,
    };

    // 3. Libra-masked ZeroCheck (`l_skip = 0`)
    let n_max = p.n_max;
    let s_deg = p.s_deg();
    let xi: Vec<EF> = (0..n_max).map(|_| transcript.sample_ext()).collect();
    let gamma_cstr = transcript.sample_ext();
    let gamma_rg = transcript.sample_ext();
    let lambda_logup = transcript.sample_ext();
    let mu_air = transcript.sample_ext();

    let u_libra_sum = additive_mask_sum_covector(n_max, s_deg);
    let zerocheck_libra_g = dot_ef(&sumcheck_masks_oracle.msgs[0], &u_libra_sum);
    transcript.observe_ext(zerocheck_libra_g);
    let lambda_g = transcript.sample_ext();
    ensure!(
        lambda_g != EF::ZERO,
        "degenerate Libra challenge lambda_g == 0"
    );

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

    struct AirState {
        air_idx: usize,
        sorted_idx: usize,
        n_a: usize,
        need_rot: bool,
        cached_len: usize,
        num_cached_parts: usize,
        main: Vec<Vec<EF>>,
        main_rot: Vec<Vec<EF>>,
        pre: Vec<Vec<EF>>,
        pre_rot: Vec<Vec<EF>>,
        fr: Vec<Vec<EF>>,
        eq_xi: Vec<EF>,
        final_val: Option<EF>,
    }

    let mut states: Vec<AirState> = vk
        .sorted_order
        .iter()
        .enumerate()
        .map(|(sidx, &air_idx)| {
            let a = &vk.airs[air_idx];
            let n_a = a.log_height;
            AirState {
                air_idx,
                sorted_idx: sidx,
                n_a,
                need_rot: a.need_rot,
                cached_len: a.total_cached_width(),
                num_cached_parts: a.cached_widths.len(),
                main: col_major_to_ef_rows(&main_col_majors[air_idx], false),
                main_rot: if a.need_rot {
                    col_major_to_ef_rows(&main_col_majors[air_idx], true)
                } else {
                    Vec::new()
                },
                pre: col_major_to_ef_rows(&pk.pre_col_majors[air_idx], false),
                pre_rot: if a.need_rot {
                    col_major_to_ef_rows(&pk.pre_col_majors[air_idx], true)
                } else {
                    Vec::new()
                },
                fr: col_major_fr_to_ef_rows(&fr_mats[sidx]),
                eq_xi: evals_eq_hypercube_serial(&xi[..n_a]),
                final_val: None,
            }
        })
        .collect();

    let xs: Vec<F> = (1..=s_deg).map(F::from_usize).collect();
    let two_inv = F::TWO.inverse();
    let g_coeffs = &sumcheck_masks_oracle.msgs[0];
    let g_half_sums: Vec<EF> = (0..n_max)
        .map(|j| {
            let b = j * (s_deg + 1);
            let mut s = g_coeffs[b].double();
            for d in 1..=s_deg {
                s += g_coeffs[b + d];
            }
            s * two_inv
        })
        .collect();

    let mut prefix_g = EF::ZERO;
    let mut zerocheck_polys = Vec::with_capacity(n_max);
    let mut rs = Vec::with_capacity(n_max);

    for round in 0..n_max {
        let mut round_evals = vec![EF::ZERO; s_deg];
        for st in &states {
            let a = &vk.airs[st.air_idx];
            if round >= st.n_a {
                let shift = (round + 1) - st.n_a;
                let factor = two_inv.exp_u64(shift as u64);
                let contrib = st.final_val.unwrap() * factor;
                for e in &mut round_evals {
                    *e += contrib;
                }
                continue;
            }
            let half = st.eq_xi.len() / 2;
            let mu_a = mu_air_pows[st.sorted_idx];
            let cstr_shift = gamma_cstr_pows[a.constraints.len()];
            let air_evals: Vec<EF> = (0..half)
                .into_par_iter()
                .fold(
                    || {
                        (
                            vec![EF::ZERO; s_deg],
                            Vec::with_capacity(a.nodes.len()),
                            vec![EF::ZERO; a.common_width],
                            vec![EF::ZERO; if st.need_rot { a.common_width } else { 0 }],
                            vec![EF::ZERO; a.pre_width()],
                            vec![EF::ZERO; if st.need_rot { a.pre_width() } else { 0 }],
                        )
                    },
                    |(mut acc, mut nvals, mut mc, mut mn, mut pc, mut pn), y| {
                        let i0 = 2 * y;
                        let i1 = 2 * y + 1;
                        let eq0 = st.eq_xi[i0];
                        let eq_d = st.eq_xi[i1] - eq0;
                        let m0 = &st.main[i0];
                        let m1 = &st.main[i1];
                        let p0 = &st.pre[i0];
                        let p1 = &st.pre[i1];
                        let fr0 = &st.fr[i0];
                        let fr1 = &st.fr[i1];

                        for (xi_idx, &x) in xs.iter().enumerate() {
                            let eq_x = eq0 + eq_d * x;
                            for c in 0..mc.len() {
                                mc[c] = m0[c] + (m1[c] - m0[c]) * x;
                            }
                            for c in 0..pc.len() {
                                pc[c] = p0[c] + (p1[c] - p0[c]) * x;
                            }
                            if st.need_rot {
                                let mr0 = &st.main_rot[i0];
                                let mr1 = &st.main_rot[i1];
                                for c in 0..mn.len() {
                                    mn[c] = mr0[c] + (mr1[c] - mr0[c]) * x;
                                }
                                let pr0 = &st.pre_rot[i0];
                                let pr1 = &st.pre_rot[i1];
                                for c in 0..pn.len() {
                                    pn[c] = pr0[c] + (pr1[c] - pr0[c]) * x;
                                }
                            }
                            eval_dag_ef(
                                &a.nodes,
                                &public_values[st.air_idx],
                                st.cached_len,
                                st.num_cached_parts,
                                &pc,
                                &pn,
                                &mc,
                                &mn,
                                &mut nvals,
                            );
                            let sel_x = pc[st.cached_len];
                            let mut c_sum = EF::ZERO;
                            for (ci, &cid) in a.constraints.iter().enumerate() {
                                c_sum += gamma_cstr_pows[ci] * nvals[cid];
                            }
                            let mut rg_sum = EF::ZERO;
                            let mut fr_sum = EF::ZERO;
                            for (gi, grp) in a.logup_groups.iter().enumerate() {
                                let fr_x = fr0[gi] + (fr1[gi] - fr0[gi]) * x;
                                fr_sum += fr_x;
                                let rg = eval_group_rg(
                                    grp,
                                    &a.interactions,
                                    &nvals,
                                    fr_x,
                                    alpha,
                                    &beta_pows,
                                );
                                rg_sum += gamma_rg_pows[gi] * rg;
                            }
                            let val = mu_a * eq_x * sel_x * (c_sum + cstr_shift * rg_sum)
                                + lambda_logup * sel_x * fr_sum;
                            acc[xi_idx] += val;
                        }
                        (acc, nvals, mc, mn, pc, pn)
                    },
                )
                .map(|x| x.0)
                .reduce(
                    || vec![EF::ZERO; s_deg],
                    |mut a, b| {
                        for i in 0..s_deg {
                            a[i] += b[i];
                        }
                        a
                    },
                );
            for i in 0..s_deg {
                round_evals[i] += air_evals[i];
            }
        }

        let suffix_g: EF = g_half_sums[(round + 1)..].iter().copied().sum();
        for (xi_idx, &x) in xs.iter().enumerate() {
            let gx = additive_mask_round_eval(g_coeffs, n_max, s_deg, round, prefix_g, suffix_g, x);
            round_evals[xi_idx] += lambda_g * gx;
        }

        for &e in &round_evals {
            transcript.observe_ext(e);
        }
        zerocheck_polys.push(round_evals);
        let r_j = transcript.sample_ext();
        rs.push(r_j);

        let b = round * (s_deg + 1);
        let mut gp = EF::ONE;
        for d in 0..=s_deg {
            prefix_g += g_coeffs[b + d] * gp;
            gp *= r_j;
        }

        for st in &mut states {
            if round < st.n_a {
                fold_rows_inplace(&mut st.main, r_j);
                if st.need_rot {
                    fold_rows_inplace(&mut st.main_rot, r_j);
                }
                fold_rows_inplace(&mut st.pre, r_j);
                if st.need_rot {
                    fold_rows_inplace(&mut st.pre_rot, r_j);
                }
                fold_rows_inplace(&mut st.fr, r_j);
                fold_vec_inplace(&mut st.eq_xi, r_j);
                if round + 1 == st.n_a {
                    let a = &vk.airs[st.air_idx];
                    let mut nvals = Vec::with_capacity(a.nodes.len());
                    let empty: &[EF] = &[];
                    eval_dag_ef(
                        &a.nodes,
                        &public_values[st.air_idx],
                        st.cached_len,
                        st.num_cached_parts,
                        &st.pre[0],
                        if st.need_rot { &st.pre_rot[0] } else { empty },
                        &st.main[0],
                        if st.need_rot { &st.main_rot[0] } else { empty },
                        &mut nvals,
                    );
                    let sel_r = st.pre[0][st.cached_len];
                    let mut c_sum = EF::ZERO;
                    for (ci, &cid) in a.constraints.iter().enumerate() {
                        c_sum += gamma_cstr_pows[ci] * nvals[cid];
                    }
                    let mut rg_sum = EF::ZERO;
                    let mut fr_sum = EF::ZERO;
                    for (gi, grp) in a.logup_groups.iter().enumerate() {
                        let fr_r = st.fr[0][gi];
                        fr_sum += fr_r;
                        let rg =
                            eval_group_rg(grp, &a.interactions, &nvals, fr_r, alpha, &beta_pows);
                        rg_sum += gamma_rg_pows[gi] * rg;
                    }
                    let cstr_shift = gamma_cstr_pows[a.constraints.len()];
                    let val = mu_air_pows[st.sorted_idx]
                        * st.eq_xi[0]
                        * sel_r
                        * (c_sum + cstr_shift * rg_sum)
                        + lambda_logup * sel_r * fr_sum;
                    st.final_val = Some(val);
                }
            }
        }
    }

    let column_openings: Vec<(Vec<EF>, Vec<EF>, Vec<EF>)> = states
        .iter()
        .map(|st| {
            let main_o = if st.need_rot {
                st.main[0]
                    .iter()
                    .zip(st.main_rot[0].iter())
                    .flat_map(|(&p, &r)| [p, r])
                    .collect()
            } else {
                st.main[0].clone()
            };
            let pre_o = if st.need_rot {
                st.pre[0]
                    .iter()
                    .zip(st.pre_rot[0].iter())
                    .flat_map(|(&p, &r)| [p, r])
                    .collect()
            } else {
                st.pre[0].clone()
            };
            let eq_r = evals_eq_hypercube_serial(&rs[..st.n_a]);
            let fr_mat_a = &fr_mats[st.sorted_idx];
            let h = fr_mat_a.height;
            let fr_o: Vec<EF> = (0..fr_mat_a.width)
                .into_par_iter()
                .map(|c| {
                    let col = &fr_mat_a.values[c * h..(c + 1) * h];
                    col.iter()
                        .zip(eq_r.iter())
                        .fold(EF::ZERO, |acc, (&v, &e)| acc + e * v)
                })
                .collect();
            (main_o, pre_o, fr_o)
        })
        .collect();

    for (m, pr, fr) in &column_openings {
        for &v in m.iter().chain(pr.iter()).chain(fr.iter()) {
            transcript.observe_ext(v);
        }
    }

    let mut pre_whir_mask_eqs = vec![
        ExtraMaskEquation {
            mask_id: 0,
            covector: u_libra_sum,
            target: zerocheck_libra_g,
        },
        ExtraMaskEquation {
            mask_id: 0,
            covector: additive_mask_eval_covector(&rs, s_deg),
            target: prefix_g,
        },
    ];

    // 4. Masked Stacking Reduction + sound `W_wrap`
    let m_stack = p.m_stack;
    let lambda_stack = transcript.sample_ext();
    let gamma_wrap = transcript.sample_ext();
    let lambda_wrap = transcript.sample_ext();
    let h_stack_coeffs = &sumcheck_masks_oracle.msgs[1];
    let u_stack_sum = additive_mask_sum_covector(m_stack, 2);
    let stacking_mu_tilde = dot_ef(h_stack_coeffs, &u_stack_sum);
    transcript.observe_ext(stacking_mu_tilde);
    let eps_stack = transcript.sample_ext();
    ensure!(
        eps_stack != EF::ZERO,
        "degenerate stacking challenge eps_stack == 0"
    );

    let layouts = [&vk.main_layout, &vk.pre_layout, &vk.fr_layout];
    let pcs_mats = [&main_mat, &pk.pre_stacked_matrix, &fr_mat];
    let need_rot_sorted: Vec<bool> = vk
        .sorted_order
        .iter()
        .map(|&i| vk.airs[i].need_rot)
        .collect();
    let commit_has_rot = [true, true, false];

    let eq_r_by_n: Vec<Vec<EF>> = (0..=n_max)
        .map(|n| evals_eq_hypercube_serial(&rs[..n]))
        .collect();
    let rot_r_by_n: Vec<Vec<EF>> = (0..=n_max)
        .map(|n| {
            let eq = &eq_r_by_n[n];
            let h = 1usize << n;
            (0..h).map(|x| eq[(x + h - 1) % h]).collect()
        })
        .collect();

    let total_t_claims: usize = layouts.iter().map(|l| l.sorted_cols.len()).sum();
    let lam_sq_pows: Vec<EF> = (lambda_stack * lambda_stack)
        .powers()
        .take(total_t_claims)
        .collect();

    let stack_h = 1usize << m_stack;
    let mut weight_tables: Vec<Vec<Vec<EF>>> = layouts
        .iter()
        .map(|l| vec![vec![EF::ZERO; stack_h]; l.width])
        .collect();
    let mut global_t_idx = 0usize;
    for (c_idx, layout) in layouts.iter().enumerate() {
        for &(mat_idx, _col_idx, slice) in &layout.sorted_cols {
            let lam_i = lam_sq_pows[global_t_idx];
            global_t_idx += 1;
            let n = slice.log_height;
            let len = 1usize << n;
            let use_rot = commit_has_rot[c_idx] && need_rot_sorted[mat_idx];
            let dst = &mut weight_tables[c_idx][slice.col_idx][slice.row_idx..slice.row_idx + len];
            let eq = &eq_r_by_n[n];
            if use_rot {
                let rot = &rot_r_by_n[n];
                let lam_rot = lam_i * lambda_stack;
                for i in 0..len {
                    dst[i] += lam_i * eq[i] + lam_rot * rot[i];
                }
            } else {
                for i in 0..len {
                    dst[i] += lam_i * eq[i];
                }
            }
        }
    }

    // Wrap-around boundary check `W_wrap`
    let mut wrap_pow = gamma_wrap;
    for &(mat_idx, _col_idx, slice) in &vk.main_layout.sorted_cols {
        if need_rot_sorted[mat_idx] {
            let h_eff = vk.airs[vk.sorted_order[mat_idx]].effective_live_height;
            weight_tables[0][slice.col_idx][slice.row_idx + h_eff] += wrap_pow;
            weight_tables[0][slice.col_idx][slice.row_idx] -= wrap_pow;
            wrap_pow *= lambda_wrap;
        }
    }

    let mut q_cols: Vec<Vec<EF>> = Vec::new();
    let mut w_cols: Vec<Vec<EF>> = Vec::new();
    let mut commit_widths = [0usize; 3];
    for c_idx in 0..3 {
        let mat = pcs_mats[c_idx];
        commit_widths[c_idx] = mat.width;
        for col in 0..mat.width {
            let slice = &mat.values[col * stack_h..(col + 1) * stack_h];
            q_cols.push(slice.par_iter().map(|&v| EF::from(v)).collect());
        }
        w_cols.append(&mut weight_tables[c_idx]);
    }

    let h_half_sums: Vec<EF> = (0..m_stack)
        .map(|j| {
            let b = j * 3;
            (h_stack_coeffs[b].double() + h_stack_coeffs[b + 1] + h_stack_coeffs[b + 2]) * two_inv
        })
        .collect();
    let mut prefix_h = EF::ZERO;
    let mut stacking_polys = Vec::with_capacity(m_stack);
    let mut u = Vec::with_capacity(m_stack);

    for round in 0..m_stack {
        let half = q_cols[0].len() / 2;
        let (p1, p2): (EF, EF) = (0..half)
            .into_par_iter()
            .map(|y| {
                let i0 = 2 * y;
                let i1 = 2 * y + 1;
                let mut e1 = EF::ZERO;
                let mut e2 = EF::ZERO;
                for (q, w) in q_cols.iter().zip(w_cols.iter()) {
                    let q0 = q[i0];
                    let q1 = q[i1];
                    let w0 = w[i0];
                    let w1 = w[i1];
                    e1 += q1 * w1;
                    let q2 = q1.double() - q0;
                    let w2 = w1.double() - w0;
                    e2 += q2 * w2;
                }
                (e1, e2)
            })
            .reduce(
                || (EF::ZERO, EF::ZERO),
                |(a1, a2), (b1, b2)| (a1 + b1, a2 + b2),
            );
        let suffix_h: EF = h_half_sums[(round + 1)..].iter().copied().sum();
        let m1 = additive_mask_round_eval(
            h_stack_coeffs,
            m_stack,
            2,
            round,
            prefix_h,
            suffix_h,
            F::ONE,
        );
        let m2 = additive_mask_round_eval(
            h_stack_coeffs,
            m_stack,
            2,
            round,
            prefix_h,
            suffix_h,
            F::TWO,
        );
        let s1 = eps_stack * p1 + m1;
        let s2 = eps_stack * p2 + m2;

        transcript.observe_ext(s1);
        transcript.observe_ext(s2);
        stacking_polys.push([s1, s2]);
        let u_j = transcript.sample_ext();
        u.push(u_j);

        let b = round * 3;
        prefix_h += h_stack_coeffs[b] + u_j * (h_stack_coeffs[b + 1] + u_j * h_stack_coeffs[b + 2]);

        q_cols.par_iter_mut().for_each(|col| {
            let next: Vec<EF> = (0..half)
                .map(|y| col[2 * y] + u_j * (col[2 * y + 1] - col[2 * y]))
                .collect();
            *col = next;
        });
        w_cols.par_iter_mut().for_each(|col| {
            let next: Vec<EF> = (0..half)
                .map(|y| col[2 * y] + u_j * (col[2 * y + 1] - col[2 * y]))
                .collect();
            *col = next;
        });
    }

    let mut stacking_openings = Vec::with_capacity(3);
    let mut off = 0;
    for &w in &commit_widths {
        let vals: Vec<EF> = (0..w).map(|j| q_cols[off + j][0]).collect();
        for &v in &vals {
            transcript.observe_ext(v);
        }
        stacking_openings.push(vals);
        off += w;
    }

    pre_whir_mask_eqs.push(ExtraMaskEquation {
        mask_id: 1,
        covector: u_stack_sum,
        target: stacking_mu_tilde,
    });
    pre_whir_mask_eqs.push(ExtraMaskEquation {
        mask_id: 1,
        covector: additive_mask_eval_covector(&u, 2),
        target: prefix_h,
    });

    // 5. HVZK-WHIR + Construction 7.2 Masked Base Case
    let empty_rands: Vec<Vec<F>> = Vec::new();
    let committed_oracles = [
        CommittedBaseOracle {
            matrix: &main_mat,
            tree: &main_tree,
            randomness: &main_rands,
            salted: true,
        },
        CommittedBaseOracle {
            matrix: &pk.pre_stacked_matrix,
            tree: &pk.pre_tree,
            randomness: &empty_rands,
            salted: false,
        },
        CommittedBaseOracle {
            matrix: &fr_mat,
            tree: &fr_tree,
            randomness: &fr_rands,
            salted: true,
        },
    ];
    let whir_proof = prove_zk_whir(
        &mut transcript,
        &hasher,
        p,
        &committed_oracles,
        &stacking_openings,
        &u,
        &sumcheck_masks_oracle,
        pre_whir_mask_eqs,
        rng,
    )?;

    Ok(ZkProof {
        common_main_commit,
        fraction_commit,
        sumcheck_masks_commit,
        logup_pow_witness,
        zerocheck_libra_g,
        zerocheck_polys,
        column_openings,
        stacking_mu_tilde,
        stacking_polys,
        stacking_openings,
        whir_proof,
    })
}
