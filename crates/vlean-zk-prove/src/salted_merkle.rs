//! Salted Poseidon2 Merkle trees, interleaved ZK RS encoding, and CSPRNG field sampling.

use std::sync::OnceLock;

use openvm_stark_backend::p3_symmetric::Permutation;
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::{BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing};
use p3_matrix::dense::RowMajorMatrix;
use p3_maybe_rayon::prelude::*;
use p3_util::{log2_strict_usize, reverse_bits_len};
use rand::{rngs::StdRng, Rng, SeedableRng};
use vlean_zk_verify::transcript::{
    poseidon2_std, Digest, Poseidon2MerkleHasher, BABYBEAR_MODULUS, DIGEST_SIZE, DOM_LEAF, EF, F,
    RATE, WIDTH,
};

use crate::extract::ColMajorMatrix;

fn shared_dft_f() -> &'static Radix2DitParallel<F> {
    static DFT: OnceLock<Radix2DitParallel<F>> = OnceLock::new();
    DFT.get_or_init(Radix2DitParallel::default)
}

fn shared_dft_ef() -> &'static Radix2DitParallel<EF> {
    static DFT: OnceLock<Radix2DitParallel<EF>> = OnceLock::new();
    DFT.get_or_init(Radix2DitParallel::default)
}

/// Seed a CSPRNG directly from the operating system (`getrandom`). Never deterministic.
pub fn os_rng() -> eyre::Result<StdRng> {
    let mut seed = [0u8; 32];
    rand::TryRngCore::try_fill_bytes(&mut rand::rngs::OsRng, &mut seed)
        .map_err(|e| eyre::eyre!("OS CSPRNG failure: {e}"))?;
    Ok(StdRng::from_seed(seed))
}

/// Exact uniform BabyBear element via rejection sampling.
#[inline]
pub fn random_f(rng: &mut StdRng) -> F {
    const P: u32 = BABYBEAR_MODULUS;
    const LIMIT: u32 = (u32::MAX / P) * P;
    loop {
        let x: u32 = rng.random();
        if x < LIMIT {
            return F::from_u32(x % P);
        }
    }
}

#[inline]
pub fn random_ef(rng: &mut StdRng) -> EF {
    EF::from_basis_coefficients_fn(|_| random_f(rng))
}

#[inline]
pub fn random_salt(rng: &mut StdRng) -> Digest {
    core::array::from_fn(|_| random_f(rng))
}

/// Salted Poseidon2 Merkle tree over a column-major codeword matrix (`T = F` or `T = EF`).
#[derive(Clone)]
pub struct SaltedMerkleTree<T> {
    pub backing_matrix: ColMajorMatrix<T>,
    pub salts: Vec<Digest>,
    pub digest_layers: Vec<Vec<Digest>>,
    pub rows_per_query: usize,
}

impl<T: Field + ExtensionField<F> + Copy + Send + Sync> SaltedMerkleTree<T> {
    pub fn new(
        hasher: &Poseidon2MerkleHasher,
        matrix: ColMajorMatrix<T>,
        rows_per_query: usize,
        rng: &mut StdRng,
        salted: bool,
    ) -> Self {
        let height = matrix.height;
        assert!(height > 0 && height.is_power_of_two());
        assert!(rows_per_query.is_power_of_two() && rows_per_query <= height);
        let query_stride = height / rows_per_query;

        let salts: Vec<Digest> = if salted {
            let seeds: Vec<[u8; 32]> = (0..64).map(|_| rng.random()).collect();
            let chunk = query_stride.div_ceil(seeds.len()).max(1);
            (0..query_stride)
                .into_par_iter()
                .chunks(chunk)
                .enumerate()
                .flat_map(|(ci, idxs)| {
                    let mut lrng = StdRng::from_seed(seeds[ci % seeds.len()]);
                    idxs.into_iter()
                        .map(|_| random_salt(&mut lrng))
                        .collect::<Vec<_>>()
                })
                .collect()
        } else {
            vec![[F::ZERO; DIGEST_SIZE]; query_stride]
        };

        let width = matrix.width;
        let row_hashes: Vec<Digest> = (0..height)
            .into_par_iter()
            .map(|r| {
                let mut input = Vec::with_capacity(width * T::DIMENSION);
                for c in 0..width {
                    let val = matrix.values[c * height + r];
                    input.extend_from_slice(val.as_basis_coefficients_slice());
                }
                hasher.hash_leaf(&input)
            })
            .collect();

        let mut coset_layer = row_hashes;
        for _ in 0..log2_strict_usize(rows_per_query) {
            let prev = coset_layer;
            coset_layer = (0..prev.len() / 2)
                .into_par_iter()
                .map(|i| {
                    let x = i / query_stride;
                    let y = i % query_stride;
                    hasher.compress(
                        prev[2 * x * query_stride + y],
                        prev[(2 * x + 1) * query_stride + y],
                    )
                })
                .collect();
        }
        debug_assert_eq!(coset_layer.len(), query_stride);

        let leaf_layer: Vec<Digest> = if salted {
            coset_layer
                .into_par_iter()
                .zip(salts.par_iter())
                .map(|(d, &s)| hasher.salt_compress(d, s))
                .collect()
        } else {
            coset_layer
        };

        let mut digest_layers = vec![leaf_layer];
        while digest_layers.last().unwrap().len() > 1 {
            let prev = digest_layers.last().unwrap();
            let next: Vec<Digest> = prev
                .par_chunks_exact(2)
                .map(|pair| hasher.compress(pair[0], pair[1]))
                .collect();
            digest_layers.push(next);
        }

        Self {
            backing_matrix: matrix,
            salts,
            digest_layers,
            rows_per_query,
        }
    }

    pub fn root(&self) -> Digest {
        self.digest_layers.last().unwrap()[0]
    }

    pub fn query_stride(&self) -> usize {
        self.digest_layers[0].len()
    }

    pub fn proof_depth(&self) -> usize {
        self.digest_layers.len() - 1
    }

    pub fn open(&self, index: usize) -> (Vec<Vec<T>>, Digest, Vec<Digest>) {
        let stride = self.query_stride();
        assert!(index < stride);
        let h = self.backing_matrix.height;
        let w = self.backing_matrix.width;
        let mut rows = Vec::with_capacity(self.rows_per_query);
        for t in 0..self.rows_per_query {
            let r = t * stride + index;
            let mut row = Vec::with_capacity(w);
            for c in 0..w {
                row.push(self.backing_matrix.values[c * h + r]);
            }
            rows.push(row);
        }
        let salt = self.salts[index];
        let mut idx = index;
        let mut proof = Vec::with_capacity(self.proof_depth());
        for layer in self.digest_layers.iter().take(self.proof_depth()) {
            proof.push(layer[idx ^ 1]);
            idx >>= 1;
        }
        (rows, salt, proof)
    }
}

/// Memory-compact salted Poseidon2 Merkle tree over a base-field stacked matrix.
///
/// Streams RS encoding and row hashing in `RATE = 8`-column chunks so the full `width * rs_height`
/// codeword matrix is never resident in RAM. Produces roots, salts, openings, and Merkle paths
/// bit-for-bit identical to `zk_rs_encode_base_matrix` + `SaltedMerkleTree::new`.
#[derive(Clone)]
pub struct CompactBaseMerkle {
    pub salts: Vec<Digest>,
    pub digest_layers: Vec<Vec<Digest>>,
    pub rows_per_query: usize,
    pub rs_height: usize,
    pub width: usize,
}

impl CompactBaseMerkle {
    /// Stream-encode `eval_matrix` (with optional `rand_len_per_col` hiding randomness per column)
    /// and build its salted Poseidon2 Merkle tree in `RATE = 8`-column chunks.
    pub fn commit_base_matrix(
        hasher: &Poseidon2MerkleHasher,
        log_blowup: usize,
        rand_len_per_col: usize,
        eval_matrix: &ColMajorMatrix<F>,
        rows_per_query: usize,
        rng: &mut StdRng,
        with_rand: bool,
        salted: bool,
    ) -> (Self, Vec<Vec<F>>) {
        let height = eval_matrix.height;
        let width = eval_matrix.width;
        let rs_height = height << log_blowup;
        assert!(height > 0 && height.is_power_of_two());
        assert!(height + rand_len_per_col <= rs_height);
        assert!(rows_per_query.is_power_of_two() && rows_per_query <= rs_height);
        let query_stride = rs_height / rows_per_query;

        // Generate per-column hiding randomness up front (`width * rand_len * 4 B`, tiny).
        let seeds: Vec<[u8; 32]> = (0..width).map(|_| rng.random()).collect();
        let all_rands: Vec<Vec<F>> = seeds
            .par_iter()
            .map(|&seed| {
                if with_rand && rand_len_per_col > 0 {
                    let mut lrng = StdRng::from_seed(seed);
                    (0..rand_len_per_col).map(|_| random_f(&mut lrng)).collect()
                } else {
                    vec![F::ZERO; rand_len_per_col]
                }
            })
            .collect();

        // Stream 8-column chunks through AVX2-packed `dft_batch` (width = RATE = 8) and a
        // bit-reversed-order domain-/length-tagged `P_std` sponge state array (100% sequential!).
        let perm = poseidon2_std();
        let log_rs = log2_strict_usize(rs_height);
        let row_hashes: Vec<Digest> = if width == 0 {
            vec![[F::ZERO; DIGEST_SIZE]; rs_height]
        } else {
            let mut init_state = [F::ZERO; WIDTH];
            init_state[RATE] = F::from_u32(DOM_LEAF);
            init_state[RATE + 1] = F::from_usize(width);
            let mut states: Vec<[F; WIDTH]> = vec![init_state; rs_height];
            let dft = shared_dft_f();
            for c_start in (0..width).step_by(RATE) {
                let c_end = (c_start + RATE).min(width);
                let chunk_w = c_end - c_start;
                let mut mat_vals = vec![F::ZERO; rs_height * RATE];
                mat_vals
                    .par_chunks_exact_mut(RATE)
                    .enumerate()
                    .take(height + rand_len_per_col)
                    .for_each(|(r, dst)| {
                        if r < height {
                            for j in 0..chunk_w {
                                dst[j] = eval_matrix.values[(c_start + j) * height + r];
                            }
                        } else {
                            let ri = r - height;
                            for j in 0..chunk_w {
                                dst[j] = all_rands[c_start + j][ri];
                            }
                        }
                    });
                let cw_br = dft.dft_batch(RowMajorMatrix::new(mat_vals, RATE)).inner;
                states
                    .par_iter_mut()
                    .zip(cw_br.values.par_chunks_exact(RATE))
                    .for_each(|(st, row)| {
                        st[..chunk_w].copy_from_slice(&row[..chunk_w]);
                        perm.permute_mut(st);
                    });
            }
            (0..rs_height)
                .into_par_iter()
                .map(|r| {
                    let br = reverse_bits_len(r, log_rs);
                    core::array::from_fn(|i| states[br][i])
                })
                .collect()
        };

        let salts: Vec<Digest> = if salted {
            let salt_seeds: Vec<[u8; 32]> = (0..64).map(|_| rng.random()).collect();
            let chunk = query_stride.div_ceil(salt_seeds.len()).max(1);
            (0..query_stride)
                .into_par_iter()
                .chunks(chunk)
                .enumerate()
                .flat_map(|(ci, idxs)| {
                    let mut lrng = StdRng::from_seed(salt_seeds[ci % salt_seeds.len()]);
                    idxs.into_iter()
                        .map(|_| random_salt(&mut lrng))
                        .collect::<Vec<_>>()
                })
                .collect()
        } else {
            vec![[F::ZERO; DIGEST_SIZE]; query_stride]
        };

        let mut coset_layer = row_hashes;
        for _ in 0..log2_strict_usize(rows_per_query) {
            let prev = coset_layer;
            coset_layer = (0..prev.len() / 2)
                .into_par_iter()
                .map(|i| {
                    let x = i / query_stride;
                    let y = i % query_stride;
                    hasher.compress(
                        prev[2 * x * query_stride + y],
                        prev[(2 * x + 1) * query_stride + y],
                    )
                })
                .collect();
        }
        debug_assert_eq!(coset_layer.len(), query_stride);

        let leaf_layer: Vec<Digest> = if salted {
            coset_layer
                .into_par_iter()
                .zip(salts.par_iter())
                .map(|(d, &s)| hasher.salt_compress(d, s))
                .collect()
        } else {
            coset_layer
        };

        let mut digest_layers = vec![leaf_layer];
        while digest_layers.last().unwrap().len() > 1 {
            let prev = digest_layers.last().unwrap();
            let next: Vec<Digest> = prev
                .par_chunks_exact(2)
                .map(|pair| hasher.compress(pair[0], pair[1]))
                .collect();
            digest_layers.push(next);
        }

        (
            Self {
                salts,
                digest_layers,
                rows_per_query,
                rs_height,
                width,
            },
            all_rands,
        )
    }

    pub fn root(&self) -> Digest {
        self.digest_layers.last().unwrap()[0]
    }

    pub fn query_stride(&self) -> usize {
        self.digest_layers[0].len()
    }

    pub fn proof_depth(&self) -> usize {
        self.digest_layers.len() - 1
    }

    /// Open a batch of coset indices by streaming RS re-encoding in `RATE = 8`-column chunks and
    /// extracting only the `indices.len() * rows_per_query` queried rows.
    pub fn open_batch(
        &self,
        eval_matrix: &ColMajorMatrix<F>,
        rands: &[Vec<F>],
        log_blowup: usize,
        indices: &[usize],
    ) -> Vec<(Vec<Vec<F>>, Digest, Vec<Digest>)> {
        let height = eval_matrix.height;
        let width = eval_matrix.width;
        let rs_height = height << log_blowup;
        assert_eq!(width, self.width);
        assert_eq!(rs_height, self.rs_height);
        let stride = self.query_stride();
        let n_q = indices.len();
        let rpq = self.rows_per_query;

        // Precompute the flat list of requested bit-reversed RS row indices.
        let log_rs = log2_strict_usize(rs_height);
        let mut req_br_rows = Vec::with_capacity(n_q * rpq);
        for &idx in indices {
            assert!(idx < stride);
            for t in 0..rpq {
                req_br_rows.push(reverse_bits_len(t * stride + idx, log_rs));
            }
        }

        let mut all_rows: Vec<Vec<Vec<F>>> =
            (0..n_q).map(|_| vec![vec![F::ZERO; width]; rpq]).collect();

        let dft = shared_dft_f();
        let rand_len = rands.first().map_or(0, Vec::len);
        for c_start in (0..width).step_by(RATE) {
            let c_end = (c_start + RATE).min(width);
            let chunk_w = c_end - c_start;
            let mut mat_vals = vec![F::ZERO; rs_height * RATE];
            mat_vals
                .par_chunks_exact_mut(RATE)
                .enumerate()
                .take(height + rand_len)
                .for_each(|(r, dst)| {
                    if r < height {
                        for j in 0..chunk_w {
                            dst[j] = eval_matrix.values[(c_start + j) * height + r];
                        }
                    } else {
                        let ri = r - height;
                        for j in 0..chunk_w {
                            if !rands[c_start + j].is_empty() {
                                dst[j] = rands[c_start + j][ri];
                            }
                        }
                    }
                });
            let cw_br = dft.dft_batch(RowMajorMatrix::new(mat_vals, RATE)).inner;
            for q in 0..n_q {
                for t in 0..rpq {
                    let br = req_br_rows[q * rpq + t];
                    let src = &cw_br.values[br * RATE..br * RATE + chunk_w];
                    all_rows[q][t][c_start..c_end].copy_from_slice(src);
                }
            }
        }

        indices
            .iter()
            .zip(all_rows)
            .map(|(&index, rows)| {
                let salt = self.salts[index];
                let mut idx = index;
                let mut proof = Vec::with_capacity(self.proof_depth());
                for layer in self.digest_layers.iter().take(self.proof_depth()) {
                    proof.push(layer[idx ^ 1]);
                    idx >>= 1;
                }
                (rows, salt, proof)
            })
            .collect()
    }
}

/// Encode a base-field stacked matrix (`l_skip = 0`, height `2^m`) into an interleaved ZK RS
/// codeword matrix on domain `2^{m + log_blowup}`.
pub fn zk_rs_encode_base_matrix(
    log_blowup: usize,
    rand_len_per_col: usize,
    eval_matrix: &ColMajorMatrix<F>,
    rng: &mut StdRng,
    with_rand: bool,
) -> (ColMajorMatrix<F>, Vec<Vec<F>>) {
    let height = eval_matrix.height;
    let width = eval_matrix.width;
    let rs_height = height << log_blowup;
    assert!(height + rand_len_per_col <= rs_height);

    let seeds: Vec<[u8; 32]> = (0..width).map(|_| rng.random()).collect();
    let pairs: Vec<(Vec<F>, Vec<F>)> = eval_matrix
        .values
        .par_chunks_exact(height)
        .zip(seeds.par_iter())
        .map(|(col_evals, &seed)| {
            let mut lrng = StdRng::from_seed(seed);
            let rand_coeffs: Vec<F> = if with_rand {
                (0..rand_len_per_col).map(|_| random_f(&mut lrng)).collect()
            } else {
                vec![F::ZERO; rand_len_per_col]
            };
            let mut coeffs = vec![F::ZERO; rs_height];
            coeffs[..height].copy_from_slice(col_evals);
            coeffs[height..height + rand_len_per_col].copy_from_slice(&rand_coeffs);
            let dft = Radix2DitParallel::default();
            let cw = dft.dft(coeffs);
            (cw, rand_coeffs)
        })
        .collect();

    let mut all_cw = Vec::with_capacity(rs_height * width);
    let mut all_rands = Vec::with_capacity(width);
    for (cw, r) in pairs {
        all_cw.extend_from_slice(&cw);
        all_rands.push(r);
    }
    (ColMajorMatrix::new(all_cw, width, rs_height), all_rands)
}

/// Encode a batch of `EF` polynomials `(msg_c || rand_c)` on domain `2^{log_domain}`.
pub fn zk_rs_encode_ef_matrix(
    log_domain: usize,
    msgs: &[Vec<EF>],
    rands: &[Vec<EF>],
) -> ColMajorMatrix<EF> {
    assert_eq!(msgs.len(), rands.len());
    let domain_size = 1usize << log_domain;
    let width = msgs.len();
    let cols: Vec<Vec<EF>> = msgs
        .par_iter()
        .zip(rands.par_iter())
        .map(|(m, r)| {
            assert!(m.len() + r.len() <= domain_size);
            let mut coeffs = vec![EF::ZERO; domain_size];
            coeffs[..m.len()].copy_from_slice(m);
            coeffs[m.len()..m.len() + r.len()].copy_from_slice(r);
            let dft = shared_dft_ef();
            dft.dft(coeffs)
        })
        .collect();
    let mut values = Vec::with_capacity(domain_size * width);
    for c in cols {
        values.extend_from_slice(&c);
    }
    ColMajorMatrix::new(values, width, domain_size)
}

/// Fold polynomial coefficients (length `2^k * num_out`) by `k` WHIR challenges.
pub fn fold_coeffs_by_alphas(coeffs: &[EF], alphas: &[EF]) -> Vec<EF> {
    let k = alphas.len();
    let stride = 1usize << k;
    assert_eq!(coeffs.len() % stride, 0);
    let mut w = vec![EF::ONE; stride];
    for (b, &a) in alphas.iter().enumerate() {
        let half = 1usize << b;
        for r in 0..half {
            w[r + half] = w[r] * a;
        }
    }
    let num_out = coeffs.len() / stride;
    (0..num_out)
        .map(|q| {
            let base = q * stride;
            let mut acc = EF::ZERO;
            for r in 0..stride {
                acc += coeffs[base + r] * w[r];
            }
            acc
        })
        .collect()
}

/// Parallel PoW grinding helper on `DuplexTranscript`.
pub fn grind_pow(
    transcript: &mut vlean_zk_verify::transcript::DuplexTranscript,
    bits: usize,
) -> eyre::Result<F> {
    if bits == 0 {
        return Ok(F::ZERO);
    }
    let witness = (0u64..(BABYBEAR_MODULUS as u64))
        .into_par_iter()
        .map(F::from_u64)
        .find_any(|&w| transcript.clone().check_witness(bits, w))
        .ok_or_else(|| eyre::eyre!("failed to find {bits}-bit PoW witness"))?;
    eyre::ensure!(
        transcript.check_witness(bits, witness),
        "PoW witness verification failed"
    );
    Ok(witness)
}
