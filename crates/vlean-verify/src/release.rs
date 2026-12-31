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
