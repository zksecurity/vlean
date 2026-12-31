//! Slim, verifier-only crate for ZK-SWIRL (`vlean-z0-1`).
//!
//! Links no prover, no DFT, no Rayon, no RNG, and no GPU dependencies.

#![forbid(unsafe_code)]

pub mod air;
pub mod codec;
pub mod params;
pub mod transcript;
pub mod verifier;
pub mod vk;

pub use codec::{decode_proof, encode_proof, expected_proof_bytes, ZkProof};
pub use params::{ZkSwirlParams, MAX_RG_DEG, ZEROCHECK_S_DEG};
pub use transcript::{Digest, DuplexTranscript, Poseidon2MerkleHasher, EF, F};
pub use verifier::verify;
pub use vk::{ZkVerifyingKey, CODEC_ID, CODEC_VERSION};
