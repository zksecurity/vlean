//! Slim, verifier-only crate for ZK-SWIRL (`vlean-z0-1`).
//!
//! Links no OpenVM prover, no Rayon, and no GPU dependencies.

#![forbid(unsafe_code)]
// The code follows the protocol's indices. An index also fails on a missing item, which an iterator
// would skip.
#![allow(clippy::needless_range_loop, clippy::too_many_arguments)]

pub mod air;
pub mod codec;
pub mod params;
pub mod transcript;
pub mod verifier;
pub mod vk;

pub use codec::{encode_proof, expected_proof_bytes, ZkProof};
pub use params::{ZkSwirlParams, MAX_RG_DEG, ZEROCHECK_S_DEG};
pub use transcript::{Digest, DuplexTranscript, Poseidon2MerkleHasher, EF, F};
pub use verifier::{verify, verify_and_decode};
pub use vk::{release_key_pvs, ZkVerifyingKey, CODEC_ID, CODEC_VERSION};
