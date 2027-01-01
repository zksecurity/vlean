//! Slim BabyBear Poseidon2 duplex transcript and domain-separated salted Merkle hasher (`vlean-z0-2`).
//!
//! Uses three independent width-16 BabyBear Poseidon2 round-constant schedules:
//! - `P_std` (Horizen `RC16`): unsalted Merkle internal/coset 2-to-1 compression, length-/domain-tagged
//!   `LeafSponge` (`cap = [DOM_LEAF, leaf_width, 0^6]`), and VK digest (`cap = [DOM_VK, 0^7]`).
//! - `P_tx` (`RC16_TRANSCRIPT`): exclusively `DuplexTranscript` and PoW grinding.
//! - `P_salt` (`RC16_SALT`): exclusively salted leaf compression `salt_compress(coset_digest, salt)`.

use eyre::{ensure, Result};
use p3_baby_bear::{default_babybear_poseidon2_16, BabyBear, Poseidon2BabyBear};
use p3_field::{
    extension::BinomialExtensionField, BasedVectorSpace, ExtensionField, Field,
    PrimeCharacteristicRing, PrimeField64,
};
use p3_poseidon2::ExternalLayerConstants;
use p3_symmetric::{Permutation, PseudoCompressionFunction, TruncatedPermutation};

pub type F = BabyBear;
pub type EF = BinomialExtensionField<BabyBear, 4>;
pub type Digest = [F; DIGEST_SIZE];

pub const WIDTH: usize = 16;
pub const RATE: usize = 8;
pub const DIGEST_SIZE: usize = 8;
pub const D_EF: usize = 4;
pub const BABYBEAR_MODULUS: u32 = 0x7800_0001;

/// Initial capacity tag for `ZkVerifyingKey::compute_digest` on `P_std`.
pub const DOM_VK: u32 = 1;
/// Initial capacity tag for `Poseidon2MerkleHasher::hash_leaf` on `P_std`.
pub const DOM_LEAF: u32 = 2;
/// Trailer domain tag for aligned `PublicStmt` prefix on `P_tx`.
pub const DOM_STMT: u32 = 3;

/// Beginning full-round constants for `P_tx` (`"vlean-z0-2:poseidon2-bb16:transcript:v1"`).
pub const RC16_TRANSCRIPT_BEGIN: [[u32; WIDTH]; 4] = [
    [
        651_138_873,
        673_891_836,
        1_542_790_852,
        1_312_876_548,
        835_926_320,
        150_073_781,
        1_577_165_660,
        292_331_430,
        344_736_503,
        456_012_494,
        203_583_334,
        529_360_868,
        1_926_470_064,
        80_205_303,
        748_547_836,
        940_229_288,
    ],
    [
        686_673_906,
        1_529_882_383,
        1_067_342_011,
        794_606_977,
        587_505_623,
        1_832_606_843,
        143_529_800,
        966_439_716,
        1_279_882_802,
        1_657_944_413,
        1_233_688_519,
        1_880_402_921,
        1_565_904_127,
        839_891_834,
        190_449_326,
        638_223_513,
    ],
    [
        950_053_852,
        1_317_436_284,
        833_795_623,
        1_530_422_705,
        1_865_192_882,
        1_426_902_709,
        996_617_998,
        272_987_713,
        1_800_542_324,
        539_056_959,
        1_532_226_735,
        1_830_548_640,
        566_156_913,
        262_088_331,
        1_300_516_878,
        1_913_089_786,
    ],
    [
        1_143_954_755,
        764_274_866,
        1_951_631_077,
        256_843_024,
        215_914_141,
        1_596_151_507,
        1_756_940_599,
        633_571_125,
        267_744_347,
        1_631_886_228,
        464_523_178,
        786_930_339,
        1_853_584_768,
        1_003_771_894,
        993_470_165,
        700_653_768,
    ],
];

/// Partial-round constants for `P_tx` (`"vlean-z0-2:poseidon2-bb16:transcript:v1"`).
pub const RC16_TRANSCRIPT_PARTIAL: [u32; 13] = [
    45_945_233,
    1_665_838_372,
    397_680_615,
    150_957_111,
    547_900_074,
    1_993_761_806,
    1_255_895_349,
    966_561_863,
    1_179_303_500,
    885_392_653,
    1_890_298_109,
    239_632_342,
    773_954_697,
];

/// Ending full-round constants for `P_tx` (`"vlean-z0-2:poseidon2-bb16:transcript:v1"`).
pub const RC16_TRANSCRIPT_END: [[u32; WIDTH]; 4] = [
    [
        107_969_866,
        1_622_461_851,
        2_005_338_573,
        1_294_837_463,
        946_378_542,
        1_092_148_190,
        366_930_463,
        52_772_260,
        933_918_603,
        1_690_439_798,
        342_048_679,
        125_597_638,
        251_189_849,
        1_513_746_594,
        390_150_693,
        1_109_269_965,
    ],
    [
        1_019_500_068,
        53_316_124,
        1_750_974_307,
        295_513_974,
        1_225_019_648,
        1_876_508_495,
        1_963_553_710,
        398_255_143,
        696_391_366,
        206_255_788,
        35_596_216,
        1_089_751_034,
        46_682_076,
        1_910_567_258,
        1_637_752_317,
        1_092_727_195,
    ],
    [
        450_954_315,
        1_111_870_678,
        1_380_979_743,
        946_960_456,
        738_648_042,
        988_160_630,
        1_754_071_302,
        382_216_151,
        370_809_216,
        1_256_151_320,
        629_500_121,
        1_548_071_942,
        662_099_983,
        470_533_898,
        1_785_648_901,
        1_725_685_264,
    ],
    [
        1_270_106_786,
        1_904_988_199,
        1_551_399_482,
        1_380_284_995,
        1_856_242_793,
        1_083_706_413,
        1_278_387_252,
        483_608_123,
        1_586_817_546,
        221_038_442,
        289_322_416,
        686_611_512,
        108_881_102,
        1_397_813_443,
        468_617_033,
        1_375_181_050,
    ],
];

/// Beginning full-round constants for `P_salt` (`"vlean-z0-2:poseidon2-bb16:merkle-salt:v1"`).
pub const RC16_SALT_BEGIN: [[u32; WIDTH]; 4] = [
    [
        290_224_779,
        1_494_382_366,
        398_496_041,
        942_394_431,
        1_728_848_357,
        25_156_469,
        209_077_358,
        1_254_413_282,
        1_796_214_547,
        1_721_876_002,
        809_648_891,
        1_843_649_366,
        1_347_496_863,
        680_080_076,
        971_174_584,
        1_638_548_078,
    ],
    [
        1_551_628_330,
        1_048_453_731,
        1_461_944_085,
        606_538_118,
        793_616_727,
        722_973_366,
        841_179_262,
        1_886_265_891,
        1_891_232_436,
        753_027_735,
        911_996_501,
        466_984_458,
        1_486_596_315,
        1_163_870_268,
        1_620_545_823,
        1_133_536_068,
    ],
    [
        1_957_337_008,
        923_414_387,
        705_535_427,
        2_002_732_346,
        1_480_078_542,
        1_468_066_835,
        1_541_990_201,
        1_620_935_833,
        1_181_061_766,
        839_068_916,
        816_136_918,
        554_860_885,
        328_173_673,
        908_761_713,
        632_654_429,
        1_639_974_450,
    ],
    [
        1_272_508_789,
        28_094_659,
        662_101_594,
        1_302_810_626,
        1_912_893_531,
        1_951_920_474,
        1_169_284_943,
        239_636_109,
        438_373_277,
        476_507_688,
        84_023_379,
        1_277_514_854,
        747_924_715,
        1_162_835_666,
        371_634_075,
        1_642_974_930,
    ],
];

/// Partial-round constants for `P_salt` (`"vlean-z0-2:poseidon2-bb16:merkle-salt:v1"`).
pub const RC16_SALT_PARTIAL: [u32; 13] = [
    1_138_870_286,
    1_374_961_458,
    899_163_445,
    895_040_714,
    1_850_825_714,
    49_740_504,
    1_064_051_560,
    2_006_724_952,
    182_111_151,
    1_670_575_032,
    514_650_309,
    2_005_609_910,
    625_324_138,
];

/// Ending full-round constants for `P_salt` (`"vlean-z0-2:poseidon2-bb16:merkle-salt:v1"`).
pub const RC16_SALT_END: [[u32; WIDTH]; 4] = [
    [
        515_713_234,
        1_372_665_752,
        53_908_326,
        622_963_646,
        1_963_014_636,
        6_467_894,
        450_175_413,
        1_612_956_283,
        1_506_008_039,
        1_540_705_043,
        204_162_817,
        1_831_679_288,
        1_715_489_930,
        1_138_471_214,
        1_644_196_024,
        1_520_650_863,
    ],
    [
        742_402_821,
        1_389_565_957,
        68_273_682,
        558_512_297,
        1_920_061_859,
        194_687_975,
        1_981_961_194,
        595_458_693,
        252_674_951,
        1_691_072_666,
        170_928_120,
        231_329_731,
        879_978_452,
        1_815_857_557,
        1_225_220_445,
        59_527_043,
    ],
    [
        837_773_133,
        195_641_858,
        1_165_897_267,
        1_459_914_609,
        1_002_133_362,
        1_487_950_498,
        1_008_099_515,
        534_545_491,
        119_937_659,
        1_363_225_355,
        506_627_267,
        1_899_282_029,
        597_092_850,
        52_582_903,
        1_995_218_389,
        545_494_213,
    ],
    [
        65_140_439,
        796_801_414,
        1_193_289_264,
        1_943_579_597,
        1_930_084_365,
        306_155_568,
        1_477_468_775,
        1_297_865_975,
        1_001_034_839,
        406_504_623,
        1_905_521_111,
        571_341_324,
        771_627_557,
        637_076_681,
        1_541_225_234,
        1_441_354_556,
    ],
];

type Perm = Poseidon2BabyBear<WIDTH>;
type Compress = TruncatedPermutation<Perm, 2, DIGEST_SIZE, WIDTH>;

fn perm_from_rc(begin: &[[u32; WIDTH]; 4], partial: &[u32; 13], end: &[[u32; WIDTH]; 4]) -> Perm {
    let ext_init: Vec<[F; WIDTH]> = begin.iter().map(|r| r.map(F::from_u32)).collect();
    let ext_fin: Vec<[F; WIDTH]> = end.iter().map(|r| r.map(F::from_u32)).collect();
    let int_rc: Vec<F> = partial.iter().map(|&c| F::from_u32(c)).collect();
    Perm::new(ExternalLayerConstants::new(ext_init, ext_fin), int_rc)
}

/// Stock Horizen `RC16` width-16 BabyBear Poseidon2 permutation (`P_std`).
pub fn poseidon2_std() -> Perm {
    default_babybear_poseidon2_16()
}

/// Dedicated transcript/PoW width-16 BabyBear Poseidon2 permutation (`P_tx`).
pub fn poseidon2_tx() -> Perm {
    perm_from_rc(
        &RC16_TRANSCRIPT_BEGIN,
        &RC16_TRANSCRIPT_PARTIAL,
        &RC16_TRANSCRIPT_END,
    )
}

/// Dedicated Merkle leaf-salting width-16 BabyBear Poseidon2 permutation (`P_salt`).
pub fn poseidon2_salt() -> Perm {
    perm_from_rc(&RC16_SALT_BEGIN, &RC16_SALT_PARTIAL, &RC16_SALT_END)
}

/// Number of zero padding limbs appended after `[DOM_STMT, l_pv]` so the `PublicStmt` prefix
/// (`16 + l_pv + 2 + pad`) is an exact multiple of `RATE = 8`.
#[inline]
pub const fn public_stmt_trailer_pad(l_pv: usize) -> usize {
    (RATE - ((l_pv + 2) % RATE)) % RATE
}

#[derive(Clone)]
pub struct Poseidon2MerkleHasher {
    perm_std: Perm,
    compress_std: Compress,
    compress_salt: Compress,
}

impl Default for Poseidon2MerkleHasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Poseidon2MerkleHasher {
    pub fn new() -> Self {
        let perm_std = poseidon2_std();
        let perm_salt = poseidon2_salt();
        Self {
            compress_std: TruncatedPermutation::new(perm_std.clone()),
            perm_std,
            compress_salt: TruncatedPermutation::new(perm_salt),
        }
    }

    /// Overwrite-mode rate-8 sponge over `P_std` with explicit initial capacity `cap`.
    #[inline]
    pub fn hash_tagged(&self, cap: [F; DIGEST_SIZE], vals: &[F]) -> Digest {
        let mut state = [F::ZERO; WIDTH];
        state[RATE..WIDTH].copy_from_slice(&cap);
        for chunk in vals.chunks(RATE) {
            state[..chunk.len()].copy_from_slice(chunk);
            self.perm_std.permute_mut(&mut state);
        }
        core::array::from_fn(|i| state[i])
    }

    /// Domain- and length-tagged leaf sponge over `P_std`: `cap = [DOM_LEAF, vals.len(), 0^6]`.
    #[inline]
    pub fn hash_leaf(&self, vals: &[F]) -> Digest {
        let mut cap = [F::ZERO; DIGEST_SIZE];
        cap[0] = F::from_u32(DOM_LEAF);
        cap[1] = F::from_usize(vals.len());
        self.hash_tagged(cap, vals)
    }

    /// Domain-tagged verifying-key digest sponge over `P_std`: `cap = [DOM_VK, 0^7]`.
    #[inline]
    pub fn hash_vk_elems(&self, vals: &[F]) -> Digest {
        let mut cap = [F::ZERO; DIGEST_SIZE];
        cap[0] = F::from_u32(DOM_VK);
        self.hash_tagged(cap, vals)
    }

    /// Unsalted 2-to-1 Merkle internal/coset compression on `P_std`.
    #[inline]
    pub fn compress(&self, left: Digest, right: Digest) -> Digest {
        self.compress_std.compress([left, right])
    }

    /// Salted leaf compression `P_salt(coset_digest || salt)[0..8]` on dedicated `P_salt`.
    #[inline]
    pub fn salt_compress(&self, coset_digest: Digest, salt: Digest) -> Digest {
        self.compress_salt.compress([coset_digest, salt])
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

/// Verify a coset opening (`rows_per_query` rows) with optional 8-limb leaf salt compressed via
/// dedicated `P_salt` onto the coset digest before entering the `P_std` Merkle tree.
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
        leaf_hashes.push(hasher.hash_leaf(&input));
    }
    let coset_digest = hasher.tree_compress(leaf_hashes)?;
    let leaf_digest = match salt {
        Some(s) => hasher.salt_compress(coset_digest, s),
        None => coset_digest,
    };
    merkle_verify(hasher, root, index, leaf_digest, merkle_proof)
}

/// Overwrite-mode duplex sponge over dedicated `P_tx` (`RC16_TRANSCRIPT`, width 16, rate 8),
/// matching unmodified upstream OpenVM `TranscriptAir` wired to `P_tx`.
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
            perm: poseidon2_tx(),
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

    /// Absorb the 8-limb-aligned `PublicStmt` prefix (`vk_digest`, `pre_commit`, sorted per-AIR
    /// `(log_height, public_values)` limbs, `[DOM_STMT, l_pv, 0..0]`), followed immediately by
    /// the 8-limb wire `transcript_salt` overwriting the rate over `C_pub = state[8..16]`.
    pub fn observe_public_stmt_and_salt(
        &mut self,
        vk_digest: Digest,
        pre_commit: Digest,
        public_limbs: &[F],
        transcript_salt: Digest,
    ) {
        self.observe_commit(vk_digest);
        self.observe_commit(pre_commit);
        self.observe_slice(public_limbs);
        let l_pv = public_limbs.len();
        self.observe(F::from_u32(DOM_STMT));
        self.observe(F::from_usize(l_pv));
        let pad = public_stmt_trailer_pad(l_pv);
        for _ in 0..pad {
            self.observe(F::ZERO);
        }
        debug_assert_eq!(self.absorb_idx, 0);
        self.observe_commit(transcript_salt);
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

#[cfg(test)]
mod tests {
    use p3_field::PrimeField32;

    use super::*;

    /// Pure-Rust FIPS 180-4 SHA-256 (test-only, zero extra crate dependencies).
    fn sha256(msg: &[u8]) -> [u8; 32] {
        const K: [u32; 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
            0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
            0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
            0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
            0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
            0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
            0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
            0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
            0xc67178f2,
        ];
        let mut h: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        let bit_len = (msg.len() as u64) * 8;
        let mut padded = msg.to_vec();
        padded.push(0x80);
        while (padded.len() % 64) != 56 {
            padded.push(0);
        }
        padded.extend_from_slice(&bit_len.to_be_bytes());
        for block in padded.as_chunks::<64>().0 {
            let mut w = [0u32; 64];
            for i in 0..16 {
                w[i] = u32::from_be_bytes(block[4 * i..4 * i + 4].try_into().unwrap());
            }
            for i in 16..64 {
                let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                w[i] = w[i - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[i - 7])
                    .wrapping_add(s1);
            }
            let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
            for i in 0..64 {
                let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
                let ch = (e & f) ^ ((!e) & g);
                let t1 = hh
                    .wrapping_add(s1)
                    .wrapping_add(ch)
                    .wrapping_add(K[i])
                    .wrapping_add(w[i]);
                let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                let maj = (a & b) ^ (a & c) ^ (b & c);
                let t2 = s0.wrapping_add(maj);
                hh = g;
                g = f;
                f = e;
                e = d.wrapping_add(t1);
                d = c;
                c = b;
                b = a;
                a = t1.wrapping_add(t2);
            }
            h[0] = h[0].wrapping_add(a);
            h[1] = h[1].wrapping_add(b);
            h[2] = h[2].wrapping_add(c);
            h[3] = h[3].wrapping_add(d);
            h[4] = h[4].wrapping_add(e);
            h[5] = h[5].wrapping_add(f);
            h[6] = h[6].wrapping_add(g);
            h[7] = h[7].wrapping_add(hh);
        }
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
        }
        out
    }

    fn derive_141(label: &[u8]) -> Vec<u32> {
        const REJECT_BOUND: u32 = (u32::MAX / BABYBEAR_MODULUS) * BABYBEAR_MODULUS;
        let mut out = Vec::with_capacity(141);
        let mut ctr = 0u64;
        while out.len() < 141 {
            let mut input = Vec::with_capacity(label.len() + 8);
            input.extend_from_slice(label);
            input.extend_from_slice(&ctr.to_le_bytes());
            ctr += 1;
            let digest = sha256(&input);
            for &chunk in digest.as_chunks::<4>().0 {
                let w = u32::from_le_bytes(chunk);
                if w < REJECT_BOUND {
                    out.push(w % BABYBEAR_MODULUS);
                    if out.len() == 141 {
                        break;
                    }
                }
            }
        }
        out
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn test_rc16_derivation_and_domain_separation_kats() {
        let flatten = |b: &[[u32; WIDTH]; 4], p: &[u32; 13], e: &[[u32; WIDTH]; 4]| -> Vec<u32> {
            let mut v = Vec::with_capacity(141);
            for r in b {
                v.extend_from_slice(r);
            }
            v.extend_from_slice(p);
            for r in e {
                v.extend_from_slice(r);
            }
            v
        };

        let tx_baked = flatten(
            &RC16_TRANSCRIPT_BEGIN,
            &RC16_TRANSCRIPT_PARTIAL,
            &RC16_TRANSCRIPT_END,
        );
        let tx_derived = derive_141(b"vlean-z0-2:poseidon2-bb16:transcript:v1");
        assert_eq!(tx_baked, tx_derived);
        let tx_bytes: Vec<u8> = tx_baked.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(
            hex(&sha256(&tx_bytes)),
            "c4dd616a20c9db06f52f62d3ccdad87709d65478fa7bf2a1cdea61e2543a6b69"
        );

        let salt_baked = flatten(&RC16_SALT_BEGIN, &RC16_SALT_PARTIAL, &RC16_SALT_END);
        let salt_derived = derive_141(b"vlean-z0-2:poseidon2-bb16:merkle-salt:v1");
        assert_eq!(salt_baked, salt_derived);
        let salt_bytes: Vec<u8> = salt_baked.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(
            hex(&sha256(&salt_bytes)),
            "51169e24568eddb10ed4da0980e7758e5198e1df97a09cfbf1a239b016087b40"
        );

        // Verify all three permutations produce distinct outputs on [0..16].
        let inp: [F; WIDTH] = core::array::from_fn(F::from_usize);
        let mut out_std = inp;
        let mut out_tx = inp;
        let mut out_salt = inp;
        poseidon2_std().permute_mut(&mut out_std);
        poseidon2_tx().permute_mut(&mut out_tx);
        poseidon2_salt().permute_mut(&mut out_salt);
        assert_ne!(out_std, out_tx);
        assert_ne!(out_std, out_salt);
        assert_ne!(out_tx, out_salt);

        // Verify length-/domain-tagged leaf hashing and VK hashing separation.
        let h = Poseidon2MerkleHasher::new();
        assert_ne!(h.hash_leaf(&[F::ONE]), h.hash_leaf(&[F::ONE, F::ZERO]));
        assert_ne!(h.hash_leaf(&[F::ONE]), h.hash_vk_elems(&[F::ONE]));
        assert_ne!(
            h.compress([F::ONE; 8], [F::TWO; 8]),
            h.salt_compress([F::ONE; 8], [F::TWO; 8])
        );

        // Verify PublicStmt alignment for every residue L_pv % 8 (including L_pv = 7, 61, 98).
        for &l_pv in &[0usize, 1, 2, 3, 4, 5, 6, 7, 61, 98] {
            let pad = public_stmt_trailer_pad(l_pv);
            assert_eq!((16 + l_pv + 2 + pad) % RATE, 0);
            let mut tx = DuplexTranscript::new();
            let pvs = vec![F::from_u32(7); l_pv];
            tx.observe_public_stmt_and_salt([F::ONE; 8], [F::TWO; 8], &pvs, [F::from_u32(3); 8]);
            assert_eq!(tx.absorb_idx, 0);
        }
        const KAT_PTX_0_15: [u32; WIDTH] = [
            1_408_327_810,
            1_633_106_941,
            1_826_680_314,
            135_604_384,
            1_491_120_161,
            1_254_278_457,
            746_395_730,
            1_691_894_070,
            47_673_061,
            927_055_061,
            212_774_846,
            718_214_333,
            63_258_972,
            159_184_912,
            251_907_081,
            1_066_999_737,
        ];
        const KAT_PSALT_0_15: [u32; WIDTH] = [
            331_290_117,
            573_540_771,
            128_069_812,
            1_311_468_061,
            189_895_908,
            566_032_059,
            1_612_424_918,
            1_742_689_035,
            1_502_597_319,
            1_581_687_522,
            1_998_004_015,
            942_834_014,
            426_494_048,
            956_677_347,
            223_798_497,
            482_070_162,
        ];
        assert_eq!(out_tx.map(|x| x.as_canonical_u32()), KAT_PTX_0_15);
        assert_eq!(out_salt.map(|x| x.as_canonical_u32()), KAT_PSALT_0_15);
    }
}
