//! The proof systems of claims of version 3. A node names its release, which fixes the codec and the
//! keys that its proof is checked with.
//!
//! What a proof shows, for the roots that [`Node::roots`] computes: there are axiom sets within the
//! stated ones, for which the join circuit proves the step from `before` to the canonical tree over
//! the statements.
use crate::{bundle::Node, Verifier};
use eyre::Result;

pub trait Release: Sync {
    fn codec(&self) -> &'static str;
    fn verify(&self, verifier: &Verifier, node: &Node) -> Result<()>;
}

/// The release with this number, if this build verifies it.
pub fn find(number: u32) -> Result<&'static dyn Release> {
    match number {
        #[cfg(feature = "clear-release")]
        clear::NUMBER => Ok(&clear::Clear),
        #[cfg(feature = "draft-release")]
        z0::NUMBER => Ok(&z0::Z0),
        _ => eyre::bail!("this verifier does not take proofs of release {number}"),
    }
}

/// A stand-in for tests, which is **not zero knowledge**: the proof of the join circuit and the
/// exact axiom sets, in the clear.
#[cfg(feature = "clear-release")]
pub mod clear {
    use super::*;
    use crate::bundle::{AxiomSet, Entry};
    use eyre::{ensure, OptionExt};
    use vlean_hash as h;

    pub const NUMBER: u32 = 0;
    pub const CODEC: &str = "vlean-clear-not-zk";

    pub struct Clear;

    /// `exact` has the axioms that each statement uses. `proof` is the proof from `before` to the
    /// canonical tree over the statements with these sets.
    pub fn encode(exact: &[AxiomSet], proof: &[u8]) -> Vec<u8> {
        exact
            .iter()
            .map(|set| set.bits())
            .chain(proof.iter().copied())
            .collect()
    }

    impl Release for Clear {
        fn codec(&self) -> &'static str {
            CODEC
        }

        fn verify(&self, verifier: &Verifier, node: &Node) -> Result<()> {
            let split = node.proof().split_at_checked(node.statements().len());
            let (sets, proof) = split.ok_or_eyre("the proof is too short")?;
            let mut leaves = Vec::new();
            for (stated, &bits) in node.entries().zip(sets) {
                let axioms = AxiomSet::from_bits(bits).ok_or_eyre("invalid axiom set")?;
                ensure!(
                    axioms.is_subset(stated.axioms),
                    "{} uses the axioms {axioms}, and the claim permits {}",
                    stated.address,
                    stated.axioms
                );
                leaves.push(Entry { axioms, ..stated }.leaf());
            }
            verifier.authenticate_roots(node.roots().before, h::leaf_tree(&leaves).into(), proof)
        }
    }
}

/// Zero-knowledge proofs of the circuit Z0 for the kernel key of Lean 4.36. The proof system has not
/// been reviewed, so that only builds for its tests take these proofs.
#[cfg(feature = "draft-release")]
pub mod z0 {
    use super::*;
    use std::sync::OnceLock;
    use vlean_zk_verify::ZkVerifyingKey;

    pub const NUMBER: u32 = 1;
    pub const CODEC: &str = vlean_zk_verify::CODEC_ID;
    /// The AIR with the public values.
    const STATEMENT_AIR: usize = 1;
    /// The key of the circuit. The test `z0_key` of `vlean-prove` compares it with a generated one.
    /// Run it with `VLEAN_BLESS` set to write this file.
    pub(crate) static KEY: &[u8] = include_bytes!("release/z0_key.bin");

    fn key() -> Result<&'static ZkVerifyingKey> {
        static PARSED: OnceLock<ZkVerifyingKey> = OnceLock::new();
        if let Some(key) = PARSED.get() {
            return Ok(key);
        }
        let key = bincode::deserialize(KEY)?;
        Ok(PARSED.get_or_init(|| key))
    }

    pub struct Z0;

    impl Release for Z0 {
        fn codec(&self) -> &'static str {
            CODEC
        }

        fn verify(&self, _: &Verifier, node: &Node) -> Result<()> {
            let key = key()?;
            let roots = node.roots();
            let mut public_values = vec![Vec::new(); key.airs.len()];
            public_values[STATEMENT_AIR] = [roots.before.digest(), roots.after.digest()].concat();
            vlean_zk_verify::verify(key, &public_values, node.proof())
        }
    }

    /// Once builds without a draft feature take a release, another key needs another number.
    #[test]
    fn the_key_belongs_to_the_release_number() {
        use sha2::{Digest, Sha256};
        let hash: String = Sha256::digest(KEY)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let expected = "064444450a8a7bc24ec4928d8b030a2b26cdd507d8afbabbc33c8e038e4ea8de";
        assert_eq!((NUMBER, CODEC, &*hash), (1, "vlean-z0-2", expected));
    }
}
