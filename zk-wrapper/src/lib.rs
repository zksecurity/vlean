//! ProveKit wrapper for a closed VLean Join. The sole public value is the output digest.
#![forbid(unsafe_code)]
mod circuit;
mod root;

use eyre::Result;
use openvm_stark_backend::proof::Proof;
use vlean_circuit::SC;
use vlean_hash::Digest;
use vlean_join::{verify_root, Before, VerifyingKeys};

/// Decode the common Join frame and preflight it before OpenVM indexes any child traces.
/// This is for the prover. The circuit must enforce the same statement independently.
fn decode(bytes: &[u8], after: Digest) -> Result<Proof<SC>> {
    let keys = VerifyingKeys::embedded()?;
    let proof = Proof::decode_from_bytes_using_vk(&keys.first().inner, bytes)?;
    verify_root(&keys, &proof, Before::Empty, after)?;
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_verify::wire::Document;

    #[test]
    fn preflight() -> Result<()> {
        let doc = Document::read(
            &include_bytes!("../../examples/riemann-hypothesis/riemannHypothesis.vclaim")[..],
        )?;
        let bytes = doc.proof_bytes()?;
        decode(bytes, doc.after.digest())?;
        assert!(decode(bytes, vlean_hash::empty()).is_err());
        assert!(decode(&bytes[1..], doc.after.digest()).is_err());
        Ok(())
    }
}
