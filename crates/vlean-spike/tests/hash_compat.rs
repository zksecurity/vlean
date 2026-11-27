//! Compare application compression with the raw OpenVM primitive plus feed-forward.

use openvm_stark_sdk::config::baby_bear_poseidon2::poseidon2_compress_with_capacity;
use p3_field::PrimeCharacteristicRing;
use vlean_spike::F;

#[test]
fn feed_forward_compression_matches_stock_permutation() {
    for seed in 0..32u32 {
        let a: [F; 8] = std::array::from_fn(|i| F::from_u32(seed * 1_000_003 + i as u32 * 7919));
        let b: [F; 8] = std::array::from_fn(|i| F::from_u32(seed ^ (i as u32 * 104_729)));
        let raw = poseidon2_compress_with_capacity(a, b).0;
        let digest = vlean_hash::compress(&a, &b);
        assert_eq!(digest, std::array::from_fn(|i| raw[i] + a[i]));
        assert_ne!(digest, raw);
    }
}
