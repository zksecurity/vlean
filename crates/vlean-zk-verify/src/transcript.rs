//! Slim BabyBear Poseidon2 duplex transcript and salted Merkle hasher.
//!
//! Matches `openvm-stark-backend`'s `DuplexSponge<F, Poseidon2BabyBear<16>, 16, 8>` and
//! `PaddingFreeSponge` + `TruncatedPermutation` bit-for-bit, with zero prover/rayon/GPU deps.

use eyre::{ensure, Result};
use p3_baby_bear::{default_babybear_poseidon2_16, BabyBear, Poseidon2BabyBear};
use p3_field::{
    extension::BinomialExtensionField, BasedVectorSpace, ExtensionField, Field,
    PrimeCharacteristicRing, PrimeField64,
};
use p3_symmetric::{
    CryptographicHasher, PaddingFreeSponge, Permutation, PseudoCompressionFunction,
    TruncatedPermutation,
};

pub type F = BabyBear;
pub type EF = BinomialExtensionField<BabyBear, 4>;
pub type Digest = [F; DIGEST_SIZE];

pub const WIDTH: usize = 16;
pub const RATE: usize = 8;
pub const DIGEST_SIZE: usize = 8;
pub const D_EF: usize = 4;
pub const BABYBEAR_MODULUS: u32 = 0x7800_0001;

type Perm = Poseidon2BabyBear<WIDTH>;
type SpongeHash = PaddingFreeSponge<Perm, WIDTH, RATE, DIGEST_SIZE>;
type Compress = TruncatedPermutation<Perm, 2, DIGEST_SIZE, WIDTH>;

#[derive(Clone)]
pub struct Poseidon2MerkleHasher {
    hash: SpongeHash,
    compress: Compress,
}

impl Default for Poseidon2MerkleHasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Poseidon2MerkleHasher {
    pub fn new() -> Self {
        let perm = default_babybear_poseidon2_16();
        Self {
            hash: PaddingFreeSponge::new(perm.clone()),
            compress: TruncatedPermutation::new(perm),
        }
    }

    #[inline]
    pub fn hash_slice(&self, vals: &[F]) -> Digest {
        self.hash.hash_slice(vals)
    }

    #[inline]
    pub fn compress(&self, left: Digest, right: Digest) -> Digest {
        self.compress.compress([left, right])
    }

    pub fn tree_compress(&self, mut hashes: Vec<Digest>) -> Result<Digest> {
        ensure!(
            !hashes.is_empty() && hashes.len().is_power_of_two(),
            "tree_compress requires non-empty power-of-two leaf count"
        );
        while hashes.len() > 1 {
            let mut next = Vec::with_capacity(hashes.len() / 2);
            for pair in hashes.as_chunks::<2>().0 {
                next.push(self.compress(pair[0], pair[1]));
            }
            hashes = next;
        }
        Ok(hashes.pop().unwrap())
    }
}

/// Verify a standard binary Merkle path from `leaf_hash` at `index` up to `root`.
pub fn merkle_verify(
    hasher: &Poseidon2MerkleHasher,
    root: Digest,
    mut idx: usize,
    leaf_hash: Digest,
    merkle_proof: &[Digest],
) -> Result<()> {
    let mut cur = leaf_hash;
    for &sibling in merkle_proof {
        cur = if idx & 1 == 0 {
            hasher.compress(cur, sibling)
        } else {
            hasher.compress(sibling, cur)
        };
        idx >>= 1;
    }
    ensure!(cur == root, "merkle verification failed");
    Ok(())
}

/// Verify a coset opening (`rows_per_query` rows) with optional 8-limb leaf salt compressed onto
/// the coset digest before entering the Merkle tree.
pub fn verify_salted_merkle<T>(
    hasher: &Poseidon2MerkleHasher,
    root: Digest,
    index: usize,
    opened_rows: &[Vec<T>],
    salt: Option<Digest>,
    merkle_proof: &[Digest],
) -> Result<()>
where
    T: Field + ExtensionField<F> + Copy,
{
    let mut leaf_hashes = Vec::with_capacity(opened_rows.len());
    for row in opened_rows {
        let mut input = Vec::with_capacity(row.len() * T::DIMENSION);
        for val in row {
            input.extend_from_slice(val.as_basis_coefficients_slice());
        }
        leaf_hashes.push(hasher.hash_slice(&input));
    }
    let coset_digest = hasher.tree_compress(leaf_hashes)?;
    let leaf_digest = match salt {
        Some(s) => hasher.compress(coset_digest, s),
        None => coset_digest,
    };
    merkle_verify(hasher, root, index, leaf_digest, merkle_proof)
}

/// Overwrite-mode duplex sponge over BabyBear Poseidon2 (width 16, rate 8), matching
/// `openvm_stark_backend::transcript::duplex_sponge::DuplexSponge` and `TranscriptAir`.
#[derive(Clone)]
pub struct DuplexTranscript {
    perm: Perm,
    state: [F; WIDTH],
    absorb_idx: usize,
    sample_idx: usize,
}

impl Default for DuplexTranscript {
    fn default() -> Self {
        Self::new()
    }
}

impl DuplexTranscript {
    pub fn new() -> Self {
        Self {
            perm: default_babybear_poseidon2_16(),
            state: [F::ZERO; WIDTH],
            absorb_idx: 0,
            sample_idx: 0,
        }
    }

    #[inline]
    pub fn observe(&mut self, value: F) {
        self.state[self.absorb_idx] = value;
        self.absorb_idx += 1;
        if self.absorb_idx == RATE {
            self.perm.permute_mut(&mut self.state);
            self.absorb_idx = 0;
            self.sample_idx = RATE;
        }
    }

    #[inline]
    pub fn observe_slice(&mut self, values: &[F]) {
        for &v in values {
            self.observe(v);
        }
    }

    #[inline]
    pub fn observe_commit(&mut self, digest: Digest) {
        self.observe_slice(&digest);
    }

    #[inline]
    pub fn observe_ext(&mut self, value: EF) {
        for &c in <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&value) {
            self.observe(c);
        }
    }

    #[inline]
    pub fn sample(&mut self) -> F {
        if self.absorb_idx != 0 || self.sample_idx == 0 {
            self.perm.permute_mut(&mut self.state);
            self.absorb_idx = 0;
            self.sample_idx = RATE;
        }
        self.sample_idx -= 1;
        self.state[self.sample_idx]
    }

    #[inline]
    pub fn sample_ext(&mut self) -> EF {
        EF::from_basis_coefficients_fn(|_| self.sample())
    }

    /// Sample `bits` bits by masking the low bits of a canonical BabyBear field element, matching
    /// `openvm_stark_backend::FiatShamirTranscript::sample_bits` bit-for-bit.
    ///
    /// Note: because `BABYBEAR_MODULUS = 15 * 2^27 + 1 ≡ 1 (mod 2^bits)` for `bits <= 27`, residue
    /// `0` has probability `(c + 1) / p` while residues `1..2^bits` have `c / p` (`c = (p-1)/2^bits`).
    /// This public Fiat-Shamir rule is intentionally distinct from rejection-sampled private randomness.
    #[inline]
    pub fn sample_bits(&mut self, bits: usize) -> usize {
        debug_assert!(bits < 27);
        let rand_u64 = self.sample().as_canonical_u64();
        (rand_u64 & ((1u64 << bits) - 1)) as usize
    }

    /// Check a proof-of-work witness. At `bits == 0`, requires canonical `witness == 0`.
    #[must_use]
    pub fn check_witness(&mut self, bits: usize, witness: F) -> bool {
        if bits == 0 {
            return witness == F::ZERO;
        }
        self.observe(witness);
        self.sample_bits(bits) == 0
    }
}
