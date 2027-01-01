//! Strict, fixed-length, non-panicking binary codec for `vlean-z0-2`.
//!
//! Every vector length is derived strictly from `ZkVerifyingKey` (never from untrusted length
//! prefixes in the proof), every BabyBear limb is checked `< 0x7800_0001`, and both truncated
//! proofs and trailing bytes are rejected.

use eyre::{bail, ensure, Result};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32};

use crate::{
    transcript::{Digest, BABYBEAR_MODULUS, DIGEST_SIZE, D_EF, EF, F},
    vk::{ZkVerifyingKey, CODEC_ID, CODEC_VERSION},
};

pub const HEADER_MAGIC: &[u8; 10] = b"vlean-z0-2";

#[derive(Clone, Debug)]
pub struct SaltedBaseOpening {
    pub rows: Vec<Vec<F>>,
    pub salt: Option<Digest>,
    pub merkle_proof: Vec<Digest>,
}

#[derive(Clone, Debug)]
pub struct SaltedEfOpening {
    pub rows: Vec<Vec<EF>>,
    pub salt: Digest,
    pub merkle_proof: Vec<Digest>,
}

#[derive(Clone, Debug)]
pub struct BaseCaseZkProof {
    pub fresh_main_commit: Digest,
    pub fresh_masks_commit: Digest,
    pub mu_g: EF,
    pub blinded_message: Vec<EF>,
    pub blinded_randomness: Vec<EF>,
    pub blinded_masks: Vec<(Vec<EF>, Vec<EF>)>,
    pub base_pow_witness: F,
    pub source_openings: Vec<SaltedEfOpening>,
    pub fresh_main_openings: Vec<SaltedEfOpening>,
    pub carried_mask_openings: Vec<Vec<SaltedEfOpening>>,
    pub fresh_mask_openings: Vec<SaltedEfOpening>,
}

#[derive(Clone, Debug)]
pub struct ZkWhirProof {
    pub mu_pow_witness: F,
    pub whir_sumcheck_mu_tildes: Vec<EF>,
    pub whir_sumcheck_polys: Vec<[EF; 2]>,
    pub folding_pow_witnesses: Vec<F>,
    pub codeword_commits: Vec<Digest>,
    pub cs_mask_commits: Vec<Digest>,
    pub ood_values: Vec<EF>,
    pub query_phase_pow_witnesses: Vec<F>,
    pub initial_round_openings: Vec<Vec<SaltedBaseOpening>>,
    pub intermediate_round_openings: Vec<Vec<SaltedEfOpening>>,
    pub base_case: BaseCaseZkProof,
}

#[derive(Clone, Debug)]
pub struct ZkProof {
    pub transcript_salt: Digest,
    pub common_main_commit: Digest,
    pub fraction_commit: Digest,
    pub sumcheck_masks_commit: Digest,
    pub logup_pow_witness: F,
    pub zerocheck_libra_g: EF,
    pub zerocheck_polys: Vec<Vec<EF>>,
    pub column_openings: Vec<(Vec<EF>, Vec<EF>, Vec<EF>)>,
    pub stacking_mu_tilde: EF,
    pub stacking_polys: Vec<[EF; 2]>,
    pub stacking_openings: Vec<Vec<EF>>,
    pub whir_proof: ZkWhirProof,
}

struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn new(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    #[inline]
    fn write_f(&mut self, v: F) {
        self.buf
            .extend_from_slice(&v.as_canonical_u32().to_le_bytes());
    }

    #[inline]
    fn write_ef(&mut self, v: EF) {
        for &c in <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&v) {
            self.write_f(c);
        }
    }

    #[inline]
    fn write_digest(&mut self, d: &Digest) {
        for &v in d {
            self.write_f(v);
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    #[inline]
    fn read_exact<const N: usize>(&mut self) -> Result<[u8; N]> {
        let end = self
            .pos
            .checked_add(N)
            .ok_or_else(|| eyre::eyre!("proof cursor overflow"))?;
        if end > self.bytes.len() {
            bail!("unexpected EOF in proof at byte {}", self.pos);
        }
        let mut out = [0u8; N];
        out.copy_from_slice(&self.bytes[self.pos..end]);
        self.pos = end;
        Ok(out)
    }

    #[inline]
    fn read_f(&mut self) -> Result<F> {
        let raw = u32::from_le_bytes(self.read_exact::<4>()?);
        ensure!(
            raw < BABYBEAR_MODULUS,
            "non-canonical BabyBear element {raw} at byte {}",
            self.pos - 4
        );
        Ok(F::from_u32(raw))
    }

    #[inline]
    fn read_ef(&mut self) -> Result<EF> {
        let mut coeffs = [F::ZERO; D_EF];
        for c in &mut coeffs {
            *c = self.read_f()?;
        }
        Ok(EF::from_basis_coefficients_slice(&coeffs).unwrap())
    }

    #[inline]
    fn read_digest(&mut self) -> Result<Digest> {
        let mut out = [F::ZERO; DIGEST_SIZE];
        for v in &mut out {
            *v = self.read_f()?;
        }
        Ok(out)
    }

    fn finish(&self) -> Result<()> {
        ensure!(
            self.pos == self.bytes.len(),
            "trailing bytes in proof: expected {} bytes, got {}",
            self.pos,
            self.bytes.len()
        );
        Ok(())
    }
}

/// Exact fixed byte length of every valid `vlean-z0-2` proof for `vk` (validates `vk` and uses
/// checked arithmetic to prevent overflow).
pub fn expected_proof_bytes(vk: &ZkVerifyingKey) -> Result<usize> {
    vk.validate()?;
    checked_expected_proof_bytes_unchecked(vk)
}

pub(crate) fn checked_expected_proof_bytes_unchecked(vk: &ZkVerifyingKey) -> Result<usize> {
    let add = |a: usize, b: usize| -> Result<usize> {
        a.checked_add(b)
            .ok_or_else(|| eyre::eyre!("proof size arithmetic overflow"))
    };
    let mul = |a: usize, b: usize| -> Result<usize> {
        a.checked_mul(b)
            .ok_or_else(|| eyre::eyre!("proof size arithmetic overflow"))
    };

    let p = &vk.params;
    let f_b = 4usize;
    let ef_b = D_EF * f_b;
    let d_b = DIGEST_SIZE * f_b;
    let num_rounds = p.num_whir_rounds();
    let rows_per_q = 1usize << p.k_whir;

    let mut total = HEADER_MAGIC.len() + 2; // magic + u16 version
    total = add(total, 4 * d_b + f_b + ef_b)?; // transcript_salt + 3 commits + logup_pow + libra_g
    total = add(total, mul(mul(p.n_max, p.s_deg())?, ef_b)?)?; // zerocheck_polys

    for &air_idx in &vk.sorted_order {
        let a = &vk.airs[air_idx];
        let mult = if a.need_rot { 2 } else { 1 };
        let air_cols = add(
            add(mul(a.common_width, mult)?, mul(a.pre_width(), mult)?)?,
            a.fr_base_width(),
        )?;
        total = add(total, mul(air_cols, ef_b)?)?;
    }

    total = add(total, add(ef_b, mul(mul(p.m_stack, 2)?, ef_b)?)?)?; // stacking_mu_tilde + stacking_polys
    let widths = [
        vk.main_layout.width,
        vk.pre_layout.width,
        vk.fr_layout.width,
    ];
    let width_sum = add(add(widths[0], widths[1])?, widths[2])?;
    total = add(total, mul(width_sum, ef_b)?)?; // stacking_openings

    // WHIR header + sumchecks + commits
    total = add(total, f_b)?; // mu_pow
    total = add(total, mul(num_rounds, ef_b)?)?; // whir_sumcheck_mu_tildes
    total = add(total, mul(mul(mul(num_rounds, p.k_whir)?, 2)?, ef_b)?)?; // whir_sumcheck_polys
    total = add(total, mul(mul(num_rounds, p.k_whir)?, f_b)?)?; // folding_pow_witnesses
    total = add(total, mul(num_rounds - 1, 2 * d_b + ef_b + f_b)?)?; // codeword_commits, cs_mask_commits, ood, query_pow

    // Round 0 initial openings (`main` salted, `pre` unsalted, `fr` salted)
    let r0_depth = p.m_stack + p.log_blowup - p.k_whir;
    let r0_q = p.round_queries[0];
    let salted_flags = [true, false, true];
    for (&w, &salted) in widths.iter().zip(salted_flags.iter()) {
        let per_q = add(
            add(mul(mul(rows_per_q, w)?, f_b)?, usize::from(salted) * d_b)?,
            mul(r0_depth, d_b)?,
        )?;
        total = add(total, mul(r0_q, per_q)?)?;
    }

    // Intermediate rounds `1 .. num_rounds - 1`
    for r in 1..(num_rounds - 1) {
        let depth = p.m_stack + p.log_blowup - r - p.k_whir;
        let per_q = add(add(mul(rows_per_q, ef_b)?, d_b)?, mul(depth, d_b)?)?;
        total = add(total, mul(p.round_queries[r], per_q)?)?;
    }

    // BaseCaseZkProof
    total = add(total, 2 * d_b + ef_b)?; // fresh_main_commit, fresh_masks_commit, mu_g
    let final_len = 1usize << p.log_final;
    let t_fin = p.round_queries[num_rounds - 1];
    total = add(total, mul(add(final_len, t_fin)?, ef_b)?)?; // blinded_message + blinded_randomness
    let all_mask_lens = p.all_mask_lens();
    for &ml in &all_mask_lens {
        total = add(total, mul(add(ml, p.mask_queries)?, ef_b)?)?;
    }
    total = add(total, f_b)?; // base_pow_witness

    // BaseCase source + fresh_main spot checks
    let log_final_dom = p.m_stack + p.log_blowup - (num_rounds - 1) - p.k_whir;
    let src_per_q = add(add(mul(rows_per_q, ef_b)?, d_b)?, mul(log_final_dom, d_b)?)?;
    let fm_per_q = add(add(ef_b, d_b)?, mul(log_final_dom, d_b)?)?;
    total = add(total, mul(t_fin, src_per_q)?)?;
    total = add(total, mul(t_fin, fm_per_q)?)?;

    // BaseCase mask spot checks
    let sc_cols = p.sumcheck_mask_lens().len();
    let num_cs = num_rounds - 1;
    let total_masks = all_mask_lens.len();
    let mask_path_b = add(d_b, mul(p.log_mask_domain, d_b)?)?;
    total = add(
        total,
        mul(p.mask_queries, add(mul(sc_cols, ef_b)?, mask_path_b)?)?,
    )?;
    total = add(
        total,
        mul(mul(num_cs, p.mask_queries)?, add(ef_b, mask_path_b)?)?,
    )?;
    total = add(
        total,
        mul(p.mask_queries, add(mul(total_masks, ef_b)?, mask_path_b)?)?,
    )?;

    Ok(total)
}

pub fn encode_proof(vk: &ZkVerifyingKey, proof: &ZkProof) -> Result<Vec<u8>> {
    debug_assert_eq!(CODEC_ID.as_bytes(), HEADER_MAGIC);
    let expected = expected_proof_bytes(vk)?;
    let mut w = Writer::new(expected);

    w.buf.extend_from_slice(HEADER_MAGIC);
    w.buf.extend_from_slice(&CODEC_VERSION.to_le_bytes());

    w.write_digest(&proof.transcript_salt);
    w.write_digest(&proof.common_main_commit);
    w.write_digest(&proof.fraction_commit);
    w.write_digest(&proof.sumcheck_masks_commit);
    w.write_f(proof.logup_pow_witness);
    w.write_ef(proof.zerocheck_libra_g);

    for round in &proof.zerocheck_polys {
        for &v in round {
            w.write_ef(v);
        }
    }
    for (m, p, fr) in &proof.column_openings {
        for &v in m.iter().chain(p.iter()).chain(fr.iter()) {
            w.write_ef(v);
        }
    }
    w.write_ef(proof.stacking_mu_tilde);
    for &[s1, s2] in &proof.stacking_polys {
        w.write_ef(s1);
        w.write_ef(s2);
    }
    for com_openings in &proof.stacking_openings {
        for &v in com_openings {
            w.write_ef(v);
        }
    }

    let wp = &proof.whir_proof;
    w.write_f(wp.mu_pow_witness);
    for &v in &wp.whir_sumcheck_mu_tildes {
        w.write_ef(v);
    }
    for &[s1, s2] in &wp.whir_sumcheck_polys {
        w.write_ef(s1);
        w.write_ef(s2);
    }
    for &v in &wp.folding_pow_witnesses {
        w.write_f(v);
    }
    for d in &wp.codeword_commits {
        w.write_digest(d);
    }
    for d in &wp.cs_mask_commits {
        w.write_digest(d);
    }
    for &v in &wp.ood_values {
        w.write_ef(v);
    }
    for &v in &wp.query_phase_pow_witnesses {
        w.write_f(v);
    }

    for com_ops in &wp.initial_round_openings {
        for op in com_ops {
            for row in &op.rows {
                for &v in row {
                    w.write_f(v);
                }
            }
            if let Some(s) = &op.salt {
                w.write_digest(s);
            }
            for d in &op.merkle_proof {
                w.write_digest(d);
            }
        }
    }

    let write_ef_op = |w: &mut Writer, op: &SaltedEfOpening| {
        for row in &op.rows {
            for &v in row {
                w.write_ef(v);
            }
        }
        w.write_digest(&op.salt);
        for d in &op.merkle_proof {
            w.write_digest(d);
        }
    };

    for round_ops in &wp.intermediate_round_openings {
        for op in round_ops {
            write_ef_op(&mut w, op);
        }
    }

    let bc = &wp.base_case;
    w.write_digest(&bc.fresh_main_commit);
    w.write_digest(&bc.fresh_masks_commit);
    w.write_ef(bc.mu_g);
    for &v in &bc.blinded_message {
        w.write_ef(v);
    }
    for &v in &bc.blinded_randomness {
        w.write_ef(v);
    }
    for (xm, xr) in &bc.blinded_masks {
        for &v in xm.iter().chain(xr.iter()) {
            w.write_ef(v);
        }
    }
    w.write_f(bc.base_pow_witness);
    for op in &bc.source_openings {
        write_ef_op(&mut w, op);
    }
    for op in &bc.fresh_main_openings {
        write_ef_op(&mut w, op);
    }
    for tree_ops in &bc.carried_mask_openings {
        for op in tree_ops {
            write_ef_op(&mut w, op);
        }
    }
    for op in &bc.fresh_mask_openings {
        write_ef_op(&mut w, op);
    }

    ensure!(
        w.buf.len() == expected,
        "encoded proof length {} != expected {}",
        w.buf.len(),
        expected
    );
    Ok(w.buf)
}

pub(crate) fn decode_proof(vk: &ZkVerifyingKey, bytes: &[u8]) -> Result<ZkProof> {
    let expected = checked_expected_proof_bytes_unchecked(vk)?;
    ensure!(
        bytes.len() == expected,
        "proof byte length mismatch: expected {expected}, got {}",
        bytes.len()
    );
    let mut r = Reader::new(bytes);
    let magic = r.read_exact::<10>()?;
    ensure!(&magic == HEADER_MAGIC, "bad proof codec magic");
    let ver = u16::from_le_bytes(r.read_exact::<2>()?);
    ensure!(
        ver == CODEC_VERSION,
        "unsupported proof codec version {ver}"
    );

    let p = &vk.params;
    let num_rounds = p.num_whir_rounds();
    let rows_per_q = 1usize << p.k_whir;

    let transcript_salt = r.read_digest()?;
    let common_main_commit = r.read_digest()?;
    let fraction_commit = r.read_digest()?;
    let sumcheck_masks_commit = r.read_digest()?;
    let logup_pow_witness = r.read_f()?;
    let zerocheck_libra_g = r.read_ef()?;

    let mut zerocheck_polys = Vec::with_capacity(p.n_max);
    for _ in 0..p.n_max {
        let mut round = Vec::with_capacity(p.s_deg());
        for _ in 0..p.s_deg() {
            round.push(r.read_ef()?);
        }
        zerocheck_polys.push(round);
    }

    let mut column_openings = Vec::with_capacity(vk.sorted_order.len());
    for &air_idx in &vk.sorted_order {
        let a = &vk.airs[air_idx];
        let mult = if a.need_rot { 2 } else { 1 };
        let mut mo = Vec::with_capacity(a.common_width * mult);
        for _ in 0..(a.common_width * mult) {
            mo.push(r.read_ef()?);
        }
        let mut po = Vec::with_capacity(a.pre_width() * mult);
        for _ in 0..(a.pre_width() * mult) {
            po.push(r.read_ef()?);
        }
        let mut fro = Vec::with_capacity(a.fr_base_width());
        for _ in 0..a.fr_base_width() {
            fro.push(r.read_ef()?);
        }
        column_openings.push((mo, po, fro));
    }

    let stacking_mu_tilde = r.read_ef()?;
    let mut stacking_polys = Vec::with_capacity(p.m_stack);
    for _ in 0..p.m_stack {
        stacking_polys.push([r.read_ef()?, r.read_ef()?]);
    }
    let widths = [
        vk.main_layout.width,
        vk.pre_layout.width,
        vk.fr_layout.width,
    ];
    let mut stacking_openings = Vec::with_capacity(3);
    for &w in &widths {
        let mut v = Vec::with_capacity(w);
        for _ in 0..w {
            v.push(r.read_ef()?);
        }
        stacking_openings.push(v);
    }

    let mu_pow_witness = r.read_f()?;
    let mut whir_sumcheck_mu_tildes = Vec::with_capacity(num_rounds);
    for _ in 0..num_rounds {
        whir_sumcheck_mu_tildes.push(r.read_ef()?);
    }
    let mut whir_sumcheck_polys = Vec::with_capacity(num_rounds * p.k_whir);
    for _ in 0..(num_rounds * p.k_whir) {
        whir_sumcheck_polys.push([r.read_ef()?, r.read_ef()?]);
    }
    let mut folding_pow_witnesses = Vec::with_capacity(num_rounds * p.k_whir);
    for _ in 0..(num_rounds * p.k_whir) {
        folding_pow_witnesses.push(r.read_f()?);
    }
    let mut codeword_commits = Vec::with_capacity(num_rounds - 1);
    for _ in 0..(num_rounds - 1) {
        codeword_commits.push(r.read_digest()?);
    }
    let mut cs_mask_commits = Vec::with_capacity(num_rounds - 1);
    for _ in 0..(num_rounds - 1) {
        cs_mask_commits.push(r.read_digest()?);
    }
    let mut ood_values = Vec::with_capacity(num_rounds - 1);
    for _ in 0..(num_rounds - 1) {
        ood_values.push(r.read_ef()?);
    }
    let mut query_phase_pow_witnesses = Vec::with_capacity(num_rounds - 1);
    for _ in 0..(num_rounds - 1) {
        query_phase_pow_witnesses.push(r.read_f()?);
    }

    let r0_depth = p.m_stack + p.log_blowup - p.k_whir;
    let r0_q = p.round_queries[0];
    let salted_flags = [true, false, true];
    let mut initial_round_openings = Vec::with_capacity(3);
    for (&w, &salted) in widths.iter().zip(salted_flags.iter()) {
        let mut com_ops = Vec::with_capacity(r0_q);
        for _ in 0..r0_q {
            let mut rows = Vec::with_capacity(rows_per_q);
            for _ in 0..rows_per_q {
                let mut row = Vec::with_capacity(w);
                for _ in 0..w {
                    row.push(r.read_f()?);
                }
                rows.push(row);
            }
            let salt = if salted { Some(r.read_digest()?) } else { None };
            let mut merkle_proof = Vec::with_capacity(r0_depth);
            for _ in 0..r0_depth {
                merkle_proof.push(r.read_digest()?);
            }
            com_ops.push(SaltedBaseOpening {
                rows,
                salt,
                merkle_proof,
            });
        }
        initial_round_openings.push(com_ops);
    }

    let read_ef_op =
        |r: &mut Reader<'_>, n_rows: usize, w: usize, depth: usize| -> Result<SaltedEfOpening> {
            let mut rows = Vec::with_capacity(n_rows);
            for _ in 0..n_rows {
                let mut row = Vec::with_capacity(w);
                for _ in 0..w {
                    row.push(r.read_ef()?);
                }
                rows.push(row);
            }
            let salt = r.read_digest()?;
            let mut merkle_proof = Vec::with_capacity(depth);
            for _ in 0..depth {
                merkle_proof.push(r.read_digest()?);
            }
            Ok(SaltedEfOpening {
                rows,
                salt,
                merkle_proof,
            })
        };

    let mut intermediate_round_openings = Vec::with_capacity(num_rounds.saturating_sub(2));
    for round in 1..(num_rounds - 1) {
        let depth = p.m_stack + p.log_blowup - round - p.k_whir;
        let q = p.round_queries[round];
        let mut ops = Vec::with_capacity(q);
        for _ in 0..q {
            ops.push(read_ef_op(&mut r, rows_per_q, 1, depth)?);
        }
        intermediate_round_openings.push(ops);
    }

    let fresh_main_commit = r.read_digest()?;
    let fresh_masks_commit = r.read_digest()?;
    let mu_g = r.read_ef()?;
    let final_len = 1usize << p.log_final;
    let t_fin = p.round_queries[num_rounds - 1];
    let mut blinded_message = Vec::with_capacity(final_len);
    for _ in 0..final_len {
        blinded_message.push(r.read_ef()?);
    }
    let mut blinded_randomness = Vec::with_capacity(t_fin);
    for _ in 0..t_fin {
        blinded_randomness.push(r.read_ef()?);
    }
    let all_mask_lens = p.all_mask_lens();
    let mut blinded_masks = Vec::with_capacity(all_mask_lens.len());
    for &ml in &all_mask_lens {
        let mut xm = Vec::with_capacity(ml);
        for _ in 0..ml {
            xm.push(r.read_ef()?);
        }
        let mut xr = Vec::with_capacity(p.mask_queries);
        for _ in 0..p.mask_queries {
            xr.push(r.read_ef()?);
        }
        blinded_masks.push((xm, xr));
    }
    let base_pow_witness = r.read_f()?;

    let log_final_dom = p.m_stack + p.log_blowup - (num_rounds - 1) - p.k_whir;
    let mut source_openings = Vec::with_capacity(t_fin);
    for _ in 0..t_fin {
        source_openings.push(read_ef_op(&mut r, rows_per_q, 1, log_final_dom)?);
    }
    let mut fresh_main_openings = Vec::with_capacity(t_fin);
    for _ in 0..t_fin {
        fresh_main_openings.push(read_ef_op(&mut r, 1, 1, log_final_dom)?);
    }

    let sc_cols = p.sumcheck_mask_lens().len();
    let num_cs = num_rounds - 1;
    let mut carried_mask_openings = Vec::with_capacity(1 + num_cs);
    let mut sc_ops = Vec::with_capacity(p.mask_queries);
    for _ in 0..p.mask_queries {
        sc_ops.push(read_ef_op(&mut r, 1, sc_cols, p.log_mask_domain)?);
    }
    carried_mask_openings.push(sc_ops);
    for _ in 0..num_cs {
        let mut cs_ops = Vec::with_capacity(p.mask_queries);
        for _ in 0..p.mask_queries {
            cs_ops.push(read_ef_op(&mut r, 1, 1, p.log_mask_domain)?);
        }
        carried_mask_openings.push(cs_ops);
    }
    let mut fresh_mask_openings = Vec::with_capacity(p.mask_queries);
    for _ in 0..p.mask_queries {
        fresh_mask_openings.push(read_ef_op(
            &mut r,
            1,
            all_mask_lens.len(),
            p.log_mask_domain,
        )?);
    }

    r.finish()?;

    Ok(ZkProof {
        transcript_salt,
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
        whir_proof: ZkWhirProof {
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
        },
    })
}
