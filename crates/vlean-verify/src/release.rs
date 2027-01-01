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
        #[cfg(feature = "draft-release")]
        z::NUMBER => Ok(&z::Z),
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

    pub fn key() -> Result<&'static ZkVerifyingKey> {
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

/// Zero-knowledge proofs of the recursive circuit Z, for claims that rest on none that they show. The
/// proof system has not been reviewed, so that only builds for its tests take these proofs.
#[cfg(feature = "draft-release")]
pub mod z {
    use super::*;
    use p3_field::PrimeCharacteristicRing;
    use std::sync::OnceLock;
    use vlean_hash::F;
    use vlean_zk_verify::ZkVerifyingKey;

    pub const NUMBER: u32 = 2;
    pub const CODEC: &str = super::z0::CODEC;
    /// The AIRs with public values: the keys of the circuits, and the roots.
    const KEYS_AIR: usize = 0;
    const STATEMENT_AIR: usize = 1;
    /// The key of the circuit. The test `z0_recursive_key` of `vlean-prove` compares this and
    /// [`PINS`] with generated ones. Run it with `VLEAN_BLESS` set to write the files.
    pub(crate) static KEY: &[u8] = include_bytes!("release/z_key.bin");
    /// The digests and fixed columns of the keys that the circuit takes proofs with, as it shows
    /// them: those of Z0, of the circuit that lifts its proofs, and of Z itself. Little-endian limbs.
    pub(crate) static PINS: &[u8; 192] = include_bytes!("release/z_pins.bin");

    pub fn key() -> Result<&'static ZkVerifyingKey> {
        static PARSED: OnceLock<ZkVerifyingKey> = OnceLock::new();
        if let Some(key) = PARSED.get() {
            return Ok(key);
        }
        let key = bincode::deserialize(KEY)?;
        Ok(PARSED.get_or_init(|| key))
    }

    pub fn pins() -> Vec<F> {
        let (limbs, _) = PINS.as_chunks::<4>();
        limbs
            .iter()
            .map(|limb| F::from_u32(u32::from_le_bytes(*limb)))
            .collect()
    }

    pub struct Z;

    impl Release for Z {
        fn codec(&self) -> &'static str {
            CODEC
        }

        fn verify(&self, _: &Verifier, node: &Node) -> Result<()> {
            eyre::ensure!(
                node.assumptions().is_empty(),
                "a proof of release {NUMBER} is from the empty tree, and this node assumes something"
            );
            let key = key()?;
            let roots = node.roots();
            let mut public_values = vec![Vec::new(); key.airs.len()];
            public_values[KEYS_AIR] = pins();
            public_values[STATEMENT_AIR] = [roots.before.digest(), roots.after.digest()].concat();
            vlean_zk_verify::verify(key, &public_values, node.proof())
        }
    }

    /// Once builds without a draft feature take a release, another key needs another number.
    #[test]
    fn the_keys_belong_to_the_release_number() {
        use sha2::{Digest, Sha256};
        let hash: String = Sha256::new_with_prefix(KEY)
            .chain_update(PINS)
            .finalize()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let expected = "cfa29fa8c7c65b2775141208ef7979bde4f5e547af0ae9bdcaa026023a2e8ca2";
        assert_eq!((NUMBER, CODEC, &*hash), (2, "vlean-z0-2", expected));
    }
}
