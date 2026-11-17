//! `vlean-hash` uses the same compression as the stack: `poseidon2_compress_with_capacity`, which
//! the recursion circuit's Poseidon2 AIR provides on `Poseidon2CompressBus`.

use openvm_stark_sdk::config::baby_bear_poseidon2::poseidon2_compress_with_capacity;
use p3_field::PrimeCharacteristicRing;
use vlean_spike::F;

#[test]
fn compress_matches_stack() {
    for seed in 0..32u32 {
        let a: [F; 8] = std::array::from_fn(|i| F::from_u32(seed * 1_000_003 + i as u32 * 7919));
        let b: [F; 8] = std::array::from_fn(|i| F::from_u32(seed ^ (i as u32 * 104_729)));
        assert_eq!(
            vlean_hash::compress(&a, &b),
            poseidon2_compress_with_capacity(a, b).0
        );
    }
}
