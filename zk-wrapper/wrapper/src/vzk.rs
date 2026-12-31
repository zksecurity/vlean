//! VLean root certificates. Version 1 is an uncompressed Postcard NoirProof
//! prefixed by a magic string and version byte. It contains no VLean document.
use eyre::{ensure, OptionExt, Result};
use provekit_common::NoirProof;
use std::path::Path;
use vlean_hash::Digest;
use vlean_verify::wire::{self, Document, Hex, Kind};

const HEADER: &[u8] = b"VLEANZK\x01";
/// Limit both the reader and the writer for this fixed circuit (about 1 MiB).
pub const MAX_BYTES: usize = vlean_verify::wire::MAX_ZK_CERTIFICATE_BYTES;

fn encode(proof: &NoirProof) -> Result<Vec<u8>> {
    let bytes = postcard::to_extend(proof, HEADER.to_vec())?;
    ensure!(bytes.len() <= MAX_BYTES, "oversized VZK certificate");
    Ok(bytes)
}

fn decode(bytes: &[u8]) -> Result<NoirProof> {
    ensure!(bytes.len() <= MAX_BYTES, "oversized VZK certificate");
    let payload = bytes
        .strip_prefix(HEADER)
        .ok_or_eyre("expected a VZK v1 certificate")?;
    let (proof, rest) = postcard::take_from_bytes(payload)?;
    ensure!(
        rest.is_empty() && encode(&proof)? == bytes,
        "noncanonical VZK certificate"
    );
    Ok(proof)
}

/// Prove the document's closed Join. Keep the document and intermediate STARK private.
pub fn wrap(dir: &Path, doc: &Document) -> Result<(Digest, Vec<u8>)> {
    ensure!(
        matches!(doc.kind, Kind::Publication | Kind::Claim),
        "expected a publication or claim"
    );
    ensure!(
        doc.before == Hex::empty(),
        "nonempty initial root, aggregate the base first"
    );
    let (after, proof) = super::prove_with(dir, || {
        let root = vlean_zk_root::prove(doc.proof_bytes()?)?;
        ensure!(
            root.output_root() == doc.after.digest(),
            "document root mismatch"
        );
        Ok(root)
    })?;
    let bytes = encode(&proof)?;
    verify(dir, after, &bytes)?;
    Ok((after, bytes))
}

/// Verify the eight public inputs against the caller's independent output root.
pub fn verify(dir: &Path, expected: Digest, bytes: &[u8]) -> Result<()> {
    super::verify_proof(dir, expected, &decode(bytes)?)
}

/// Authenticate the root reconstructed by all openings of a closed comparator claim.
pub fn verify_claim(
    dir: &Path,
    path: &Path,
    options: &wire::Options,
) -> Result<Vec<wire::Premise>> {
    wire::verify_zk_claim(path, options, |after, certificate| {
        verify(dir, after.digest(), certificate)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use provekit_common::{FieldElement, PublicInputs, WhirR1CSProof};

    #[test]
    fn exact_framing() -> Result<()> {
        let limbs = [1u32, 2, 3, 4, 5, 6, 7, 0x12345678];
        let proof = NoirProof {
            public_inputs: PublicInputs::from_vec(limbs.map(FieldElement::from).to_vec()),
            whir_r1cs_proof: WhirR1CSProof {
                narg_string: vec![1, 2],
                hints: vec![3],
            },
        };
        let mut bytes = encode(&proof)?;
        // Specify the complete public envelope independently of NoirProof's
        // serializer. Each field is a length-prefixed 32-byte little-endian value.
        let mut expected = b"VLEANZK\x01\x08".to_vec();
        for limb in limbs {
            expected.push(32);
            expected.extend(limb.to_le_bytes());
            expected.extend([0; 28]);
        }
        expected.extend([2, 1, 2, 1, 3]); // transcript and hints
        assert_eq!(bytes, expected);
        assert_eq!(decode(&bytes)?, proof);
        assert!(decode(&bytes[..bytes.len() - 1]).is_err());
        bytes[HEADER.len() - 1] += 1;
        assert!(decode(&bytes).is_err());
        bytes[HEADER.len() - 1] -= 1;
        bytes.push(0);
        assert!(decode(&bytes).is_err());
        assert!(decode(&vec![0; MAX_BYTES + 1]).is_err());
        Ok(())
    }
}
