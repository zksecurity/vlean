//! Lookup index shared by all recording threads.
use super::scratch::{map_scratch, parse, unnamed_file, varint};

mod exact;
mod slots;
pub(super) use exact::{Exact, ExactWorker};

/// The SplitMix64 finalizer. It is a bijection, so distinct hashes keep
/// distinct keys, and its high bits depend on all bits of the hash.
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}
