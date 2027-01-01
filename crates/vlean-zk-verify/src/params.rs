//! ZK-SWIRL parameters, 100-bit Unique Decoding query sizing, and pure algebraic verifier helpers.

use eyre::{ensure, Result};
use p3_field::{batch_multiplicative_inverse, Field, PrimeCharacteristicRing, TwoAdicField};
use serde::{Deserialize, Serialize};

use crate::transcript::{EF, F};

pub const MAX_RG_DEG: usize = 5;
pub const ZEROCHECK_S_DEG: usize = MAX_RG_DEG + 2; // 7

/// Complete protocol parameters for ZK-SWIRL (100-bit Unique Decoding on randomized RS rates).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkSwirlParams {
    pub log_blowup: usize,
    pub k_whir: usize,
    pub log_final: usize,
    pub m_stack: usize,
    pub n_max: usize,
    pub max_rg_deg: usize,
    pub security_bits: usize,
    pub logup_pow_bits: usize,
    pub mu_pow_bits: usize,
    pub folding_pow_bits: usize,
    pub query_pow_bits: usize,
    pub base_pow_bits: usize,
    /// Per WHIR round `0..num_rounds`: UDR query count `t_r` on the folded oracle.
    pub round_queries: Vec<usize>,
    /// Common log2 evaluation domain size for all mask oracles.
    pub log_mask_domain: usize,
    /// UDR spot-check query count `t_zk` for mask oracles in `BaseCaseZkProof`.
    pub mask_queries: usize,
}

impl ZkSwirlParams {
    pub fn default_100_bit(m_stack: usize, n_max: usize, log_blowup: usize) -> Result<Self> {
        Self::default_100_bit_with_log_final(m_stack, n_max, log_blowup, 7)
    }

    pub fn default_100_bit_with_log_final(
        m_stack: usize,
        n_max: usize,
        log_blowup: usize,
        log_final: usize,
    ) -> Result<Self> {
        let k_whir = 4usize;
        ensure!(
            (1..=8).contains(&log_blowup),
            "invalid log_blowup {log_blowup}"
        );
        ensure!(
            (1..=16).contains(&log_final),
            "invalid log_final {log_final}"
        );
        ensure!((1..=26).contains(&m_stack), "invalid m_stack {m_stack}");
        ensure!(
            n_max >= 1 && n_max <= m_stack,
            "invalid n_max {n_max} for m_stack {m_stack}"
        );
        ensure!(
            m_stack.checked_add(log_blowup).is_some_and(|v| v < 27),
            "m_stack ({m_stack}) + log_blowup ({log_blowup}) exceeds BabyBear two-adicity (< 27)"
        );
        ensure!(
            m_stack > log_final && (m_stack - log_final).is_multiple_of(k_whir),
            "m_stack ({m_stack}) - log_final ({log_final}) must be a positive multiple of k_whir ({k_whir})"
        );
        let num_rounds = (m_stack - log_final) / k_whir;
        let security_bits = 100usize;
        let logup_pow_bits = 16usize;
        let mu_pow_bits = 20usize;
        let folding_pow_bits = 18usize;
        let query_pow_bits = 20usize;
        let base_pow_bits = 20usize;

        let mut round_queries = Vec::with_capacity(num_rounds);
        for r in 0..num_rounds {
            let m_r = m_stack - r * k_whir;
            let log_dom_r = m_stack + log_blowup - r;
            let folded_msg_len = 1usize << (m_r - k_whir);
            let folded_dom_size = 1usize << (log_dom_r - k_whir);
            let pow = if r == num_rounds - 1 {
                base_pow_bits
            } else {
                query_pow_bits
            };
            round_queries.push(udr_queries_fixed_point(
                folded_msg_len,
                folded_dom_size,
                pow,
                security_bits,
            )?);
        }

        let libra_len = n_max
            .checked_mul(ZEROCHECK_S_DEG + 1)
            .ok_or_else(|| eyre::eyre!("libra_len overflow"))?;
        let max_cs_len = round_queries[..num_rounds - 1]
            .iter()
            .map(|&t| t + 1)
            .max()
            .unwrap_or(0);
        let max_mask_msg = libra_len.max(max_cs_len).max(64);
        let mask_dom = max_mask_msg
            .checked_mul(32)
            .and_then(|v| v.checked_next_power_of_two())
            .ok_or_else(|| eyre::eyre!("mask domain overflow"))?;
        let log_mask_domain = mask_dom.trailing_zeros() as usize;
        ensure!(
            log_mask_domain < 27,
            "log_mask_domain {log_mask_domain} exceeds BabyBear two-adicity"
        );
        let mask_queries =
            udr_queries_fixed_point(max_mask_msg, mask_dom, base_pow_bits, security_bits)?;

        let params = Self {
            log_blowup,
            k_whir,
            log_final,
            m_stack,
            n_max,
            max_rg_deg: MAX_RG_DEG,
            security_bits,
            logup_pow_bits,
            mu_pow_bits,
            folding_pow_bits,
            query_pow_bits,
            base_pow_bits,
            round_queries,
            log_mask_domain,
            mask_queries,
        };
        params.validate_geometry()?;
        Ok(params)
    }

    /// Validate protocol geometry, shift bounds, PoW bit counts, and RS randomness headroom.
    /// Shared by `ZkVerifyingKey::validate` and prover keygen before any matrix allocation.
    pub fn validate_geometry(&self) -> Result<()> {
        const MAX_QUERIES: usize = 1 << 16;
        const MAX_ROUNDS: usize = 16;

        ensure!(
            self.log_blowup >= 1 && self.log_blowup <= 8,
            "invalid log_blowup"
        );
        ensure!(self.k_whir >= 1 && self.k_whir <= 8, "invalid k_whir");
        ensure!(self.m_stack >= 1 && self.m_stack <= 26, "invalid m_stack");
        ensure!(
            self.log_final >= 1 && self.log_final <= self.m_stack,
            "invalid log_final"
        );
        ensure!(
            self.n_max >= 1 && self.n_max <= self.m_stack,
            "invalid n_max"
        );
        ensure!(
            self.max_rg_deg >= 1 && self.max_rg_deg <= 16,
            "invalid max_rg_deg"
        );
        ensure!(
            self.logup_pow_bits < 27
                && self.mu_pow_bits < 27
                && self.folding_pow_bits < 27
                && self.query_pow_bits < 27
                && self.base_pow_bits < 27,
            "PoW bit count exceeds BabyBear two-adicity"
        );
        let num_rounds = self.num_whir_rounds();
        ensure!(
            (2..=MAX_ROUNDS).contains(&num_rounds),
            "invalid WHIR round count {num_rounds}"
        );
        ensure!(
            self.log_final + self.k_whir * num_rounds == self.m_stack,
            "WHIR round geometry mismatch"
        );
        ensure!(
            self.m_stack + self.log_blowup < 27
                && self.m_stack + self.log_blowup >= num_rounds + self.k_whir,
            "RS domain bounds invalid (m_stack={} + log_blowup={} >= 27)",
            self.m_stack,
            self.log_blowup
        );
        ensure!(
            self.log_mask_domain >= 1 && self.log_mask_domain < 27,
            "invalid log_mask_domain"
        );
        ensure!(
            self.mask_queries >= 1 && self.mask_queries <= MAX_QUERIES,
            "invalid mask_queries"
        );
        for &q in &self.round_queries {
            ensure!((1..=MAX_QUERIES).contains(&q), "invalid round query count");
        }
        ensure!(
            (1usize << self.m_stack) + self.initial_rand_len()
                <= (1usize << (self.m_stack + self.log_blowup)),
            "round 0 ZK RS randomness exceeds domain"
        );
        let log_final_dom = self.m_stack + self.log_blowup - (num_rounds - 1) - self.k_whir;
        ensure!(
            (1usize << self.log_final) + self.round_queries[num_rounds - 1]
                <= (1usize << log_final_dom),
            "final round ZK RS randomness exceeds domain"
        );
        let mask_dom = 1usize << self.log_mask_domain;
        for ml in self.all_mask_lens() {
            ensure!(
                ml + self.mask_queries <= mask_dom,
                "mask length + mask_queries exceeds mask domain"
            );
        }
        Ok(())
    }

    #[inline]
    pub fn num_whir_rounds(&self) -> usize {
        self.round_queries.len()
    }

    #[inline]
    pub fn s_deg(&self) -> usize {
        self.max_rg_deg + 2
    }

    #[inline]
    pub fn initial_rand_len(&self) -> usize {
        (1usize << self.k_whir) * self.round_queries[0]
    }

    /// Fixed lengths of the 5 committed sumcheck masks in `sumcheck_masks_commit`:
    /// `[Libra, Stacking, WHIR_r0, ..., WHIR_r{num_rounds-1}]`.
    pub fn sumcheck_mask_lens(&self) -> Vec<usize> {
        let mut lens = Vec::with_capacity(2 + self.num_whir_rounds());
        lens.push(self.n_max * (self.s_deg() + 1));
        lens.push(self.m_stack * 3);
        for _ in 0..self.num_whir_rounds() {
            lens.push(self.k_whir * 3);
        }
        lens
    }

    /// All logical mask lengths in chronological order: sumcheck masks + code-switch masks.
    pub fn all_mask_lens(&self) -> Vec<usize> {
        let mut lens = self.sumcheck_mask_lens();
        for r in 0..(self.num_whir_rounds() - 1) {
            lens.push(self.round_queries[r] + 1);
        }
        lens
    }
}

/// Fixed-point 100-bit Unique Decoding query count on randomized rate `(msg_len + t) / domain_size`.
pub fn udr_queries_fixed_point(
    msg_len: usize,
    domain_size: usize,
    pow_bits: usize,
    target_bits: usize,
) -> Result<usize> {
    let need = target_bits.saturating_sub(pow_bits) as f64;
    if need <= 0.0 {
        return Ok(1);
    }
    let mut t = 1usize;
    for _ in 0..32 {
        ensure!(
            msg_len + t < domain_size,
            "randomized dimension {} >= domain {}",
            msg_len + t,
            domain_size
        );
        let rho_rand = (msg_len + t) as f64 / domain_size as f64;
        let bits_per_q = -((1.0 + rho_rand) * 0.5).log2();
        let next_t = (need / bits_per_q).ceil() as usize;
        if next_t == t {
            return Ok(t);
        }
        t = next_t;
    }
    Ok(t)
}

#[inline]
pub fn dot_ef(a: &[EF], b: &[EF]) -> EF {
    debug_assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b.iter())
        .fold(EF::ZERO, |acc, (&x, &y)| acc + x * y)
}

/// Evaluate `P(z) = sum_i coeffs[i] * z^i` by Horner's method.
#[inline]
pub fn eval_poly_horner<Z: Copy>(coeffs: &[EF], z: Z) -> EF
where
    EF: core::ops::Mul<Z, Output = EF>,
{
    let mut acc = EF::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc * z + c;
    }
    acc
}

/// `eq(x, y) = prod_i (x_i y_i + (1 - x_i)(1 - y_i))`.
#[inline]
pub fn eval_eq_mle<A, B>(x: &[A], y: &[B]) -> EF
where
    A: Copy + Into<EF>,
    B: Copy + Into<EF>,
{
    debug_assert_eq!(x.len(), y.len());
    let mut acc = EF::ONE;
    for (&xi, &yi) in x.iter().zip(y.iter()) {
        let a: EF = xi.into();
        let b: EF = yi.into();
        acc *= a * b + (EF::ONE - a) * (EF::ONE - b);
    }
    acc
}

/// `eq(u, bits(idx))` for an integer index `idx < 2^{u.len()}`.
#[inline]
pub fn eval_eq_index(u: &[EF], idx: usize) -> EF {
    let mut acc = EF::ONE;
    for (bit, &uj) in u.iter().enumerate() {
        acc *= if (idx >> bit) & 1 == 1 {
            uj
        } else {
            EF::ONE - uj
        };
    }
    acc
}

/// Evaluate `eq(u, x)` for all `x in {0,1}^n`.
pub fn evals_eq_hypercube_serial(u: &[EF]) -> Vec<EF> {
    let mut out = vec![EF::ZERO; 1usize << u.len()];
    out[0] = EF::ONE;
    for (i, &ui) in u.iter().enumerate() {
        let half = 1usize << i;
        let one_m = EF::ONE - ui;
        for j in (0..half).rev() {
            let v = out[j];
            out[j + half] = v * ui;
            out[j] = v * one_m;
        }
    }
    out
}

/// Evaluate `(eq(u, r), rot(u, r))` on `{0,1}^n` where `rot(x, y) = 1 iff x = (y - 1) mod 2^n`
/// (matching `openvm_stark_backend::poly_common::eval_eq_rot_cube`:
/// `sum_x f(x) * rot(x, r) = sum_x f((x + 1) mod 2^n) * eq(x, r)`).
pub fn eval_eq_rot_cube(u: &[EF], r: &[EF]) -> (EF, EF) {
    debug_assert_eq!(u.len(), r.len());
    let n = u.len();
    if n == 0 {
        return (EF::ONE, EF::ONE);
    }
    let eq_val = eval_eq_mle(u, r);
    // Compute sum_{y in {0,1}^n} eq(u, (y + 1) mod 2^n) * eq(r, y).
    // Carry stops at bit k (0 <= k < n): bits 0..k have r_j = 1, u_j = 0; bit k has r_k = 0, u_k = 1;
    // bits k+1..n match via eq(u_j, r_j). Wrap-around case: all bits have r_j = 1, u_j = 0.
    let mut suffix_eq = vec![EF::ONE; n + 1];
    for j in (0..n).rev() {
        let eq_j = u[j] * r[j] + (EF::ONE - u[j]) * (EF::ONE - r[j]);
        suffix_eq[j] = suffix_eq[j + 1] * eq_j;
    }
    let mut rot_val = EF::ZERO;
    let mut prefix_carry = EF::ONE; // prod_{j < k} r_j * (1 - u_j)
    for k in 0..n {
        rot_val += prefix_carry * (EF::ONE - r[k]) * u[k] * suffix_eq[k + 1];
        prefix_carry *= r[k] * (EF::ONE - u[k]);
    }
    rot_val += prefix_carry; // wrap-around: r = 1..1, u = 0..0
    (eq_val, rot_val)
}

/// `mobius_eq(u, alpha) = prod_i ((1 - 2*u_i)*(1 - alpha_i) + u_i*alpha_i)`.
#[inline]
pub fn eval_mobius_eq_mle(u: &[EF], alpha: &[EF]) -> EF {
    debug_assert_eq!(u.len(), alpha.len());
    let mut acc = EF::ONE;
    for (&ui, &ai) in u.iter().zip(alpha.iter()) {
        let w0 = EF::ONE - ui.double();
        acc *= w0 * (EF::ONE - ai) + ui * ai;
    }
    acc
}

/// Interpolate a quadratic polynomial from `[p(0), p(1), p(2)]` at `x`.
#[inline]
pub fn interpolate_quadratic_at_012(evals: &[EF; 3], x: EF) -> EF {
    let [y0, y1, y2] = *evals;
    let two_inv = F::TWO.inverse();
    // c0 = y0
    // c2 = (y2 - 2*y1 + y0) / 2
    // c1 = y1 - y0 - c2
    let c2 = (y2 - y1.double() + y0) * two_inv;
    let c1 = y1 - y0 - c2;
    y0 + x * (c1 + x * c2)
}

pub fn precompute_inv_fact(d: usize) -> Vec<F> {
    let mut fact = vec![F::ONE; d + 1];
    for i in 1..=d {
        fact[i] = fact[i - 1] * F::from_usize(i);
    }
    batch_multiplicative_inverse(&fact)
}

/// Interpolate degree-`d` polynomial from evaluations on `{0, 1, ..., d}` at `x`.
pub fn interpolate_at_0_to_d(evals: &[EF], x: EF, inv_fact: &[F]) -> EF {
    let d = evals.len() - 1;
    let mut pref = vec![EF::ONE; d + 1];
    let mut suf = vec![EF::ONE; d + 1];
    for i in 0..d {
        pref[i + 1] = pref[i] * (x - EF::from_usize(i));
        suf[i + 1] = suf[i] * (EF::from_usize(d - i) - x);
    }
    let mut acc = EF::ZERO;
    for i in 0..=d {
        acc += evals[i] * pref[i] * suf[d - i] * inv_fact[i] * inv_fact[d - i];
    }
    acc
}

/// Evaluate the k-fold binary fold of `f` at `x^{2^k}` given coset evaluations `[f(x), ..., f(omega_k^{2^k-1} x)]`.
pub fn binary_k_fold(mut values: Vec<EF>, alphas: &[EF], x: F) -> EF {
    let n = values.len();
    let k = alphas.len();
    debug_assert_eq!(n, 1usize << k);

    let omega_k = F::two_adic_generator(k);
    let omega_k_inv = omega_k.inverse();
    let tw: Vec<F> = omega_k.powers().take(1 << (k - 1)).collect();
    let inv_tw: Vec<F> = omega_k_inv.powers().take(1 << (k - 1)).collect();

    let mut x_pow = x;
    let mut x_inv_pow = x.inverse();
    for (j, &alpha) in alphas.iter().enumerate() {
        let m = n >> (j + 1);
        let (lo, hi) = values.split_at_mut(m);
        for i in 0..m {
            let t = tw[i << j] * x_pow;
            let t_inv = inv_tw[i << j] * x_inv_pow;
            lo[i] += (alpha - t) * (lo[i] - hi[i]) * t_inv.halve();
        }
        x_pow = x_pow.square();
        x_inv_pow = x_inv_pow.square();
    }
    values[0]
}

/// Covector `u_sum` for `sum_{x in {0,1}^n} sum_{j=0}^{n-1} h_j(x_j)` where each `h_j` has degree `deg`.
pub fn additive_mask_sum_covector(n_vars: usize, deg: usize) -> Vec<EF> {
    let stride = deg + 1;
    let scale = F::TWO.exp_u64((n_vars - 1) as u64);
    let mut u = vec![EF::ZERO; n_vars * stride];
    for j in 0..n_vars {
        let base = j * stride;
        u[base] = EF::from(scale.double());
        for d in 1..=deg {
            u[base + d] = EF::from(scale);
        }
    }
    u
}

/// Covector `u_eval(r)` such that `<coeffs, u_eval(r)> = sum_{j=0}^{n-1} h_j(r_j)`.
pub fn additive_mask_eval_covector(r: &[EF], deg: usize) -> Vec<EF> {
    let stride = deg + 1;
    let mut u = Vec::with_capacity(r.len() * stride);
    for &rj in r {
        let mut p = EF::ONE;
        for _ in 0..=deg {
            u.push(p);
            p *= rj;
        }
    }
    u
}

/// Construction 9.7 / 9.9 code-switch mask covector for `(r_folded || s_pad)`.
pub fn switch_mask_covector(
    message_len: usize,
    r_len: usize,
    pad_len: usize,
    z0: EF,
    gamma: EF,
    zs: &[F],
) -> Vec<EF> {
    let mut cov = vec![EF::ZERO; r_len + pad_len];
    let mut term = gamma * z0.exp_u64(message_len as u64);
    for dst in &mut cov {
        *dst += term;
        term *= z0;
    }
    for (&zi, gp) in zs.iter().zip(gamma.powers().skip(2)) {
        let mut term = gp * zi.exp_u64(message_len as u64);
        for dst in cov.iter_mut().take(r_len) {
            *dst += term;
            term *= zi;
        }
    }
    cov
}

/// Terminal source covector `W_final` (length `1 << log_final`) in coefficient basis.
pub fn build_terminal_source_covector(
    params: &ZkSwirlParams,
    u: &[EF],
    alphas: &[EF],
    z0s: &[EF],
    zs: &[Vec<F>],
    gammas: &[EF],
) -> Vec<EF> {
    let k = params.k_whir;
    let num_rounds = params.num_whir_rounds();
    let t = k * num_rounds;
    let prefix = eval_mobius_eq_mle(&u[..t], &alphas[..t]);
    let eq_suffix = evals_eq_hypercube_serial(&u[t..]);
    let mut w_cov: Vec<EF> = eq_suffix.into_iter().map(|e| prefix * e).collect();

    let mut j = k;
    for i in 0..(num_rounds - 1) {
        let gamma = gammas[i];
        let alpha_slc = &alphas[j..t];
        let slc_len = (t - j) + 1;

        let mut z0_pow = Vec::with_capacity(slc_len);
        let mut cur = z0s[i];
        for _ in 0..slc_len {
            z0_pow.push(cur);
            cur = cur.square();
        }
        let (&z0_pow_max, z0_pow_left) = z0_pow.split_last().unwrap();
        let mut p = gamma * eval_eq_mle(alpha_slc, z0_pow_left);
        for dst in &mut w_cov {
            *dst += p;
            p *= z0_pow_max;
        }

        for (&zi, gp) in zs[i].iter().zip(gamma.powers().skip(2)) {
            let mut zi_pow = Vec::with_capacity(slc_len);
            let mut cur = zi;
            for _ in 0..slc_len {
                zi_pow.push(cur);
                cur = cur.square();
            }
            let (&zi_pow_max, zi_pow_left) = zi_pow.split_last().unwrap();
            let mut p = gp * eval_eq_mle(alpha_slc, zi_pow_left);
            for dst in &mut w_cov {
                *dst += p;
                p *= zi_pow_max;
            }
        }
        j += k;
    }
    w_cov
}
