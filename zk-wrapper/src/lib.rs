//! ProveKit wrapper for a closed VLean Join. The sole public value is the output digest.
#![forbid(unsafe_code)]
mod circuit;
mod export;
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

use acir::circuit::{Circuit, Program};
use eyre::{ensure, Report};
use noirc_artifacts::program::ProgramArtifact;
use provekit_common::{file, NoirElement, NoirProofScheme, Verifier};
use provekit_r1cs_compiler::NoirProofSchemeBuilder;
use std::path::Path;
use vlean_verify::wire::Document;

fn compile(circuit: Circuit<NoirElement>) -> Result<NoirProofScheme> {
    let program = ProgramArtifact {
        artifact_version: noirc_artifacts::ARTIFACT_VERSION,
        noir_version: "ACIR from OpenVM static verifier".into(),
        hash: 0,
        abi: Default::default(),
        debug_symbols: Default::default(),
        file_map: Default::default(),
        bytecode: Program {
            functions: vec![circuit],
            ..Default::default()
        },
    };
    // Compile through Noir to include opening masks for both commitments and
    // the witness split for range-check challenges.
    let mut scheme = NoirProofScheme::from_program(program).map_err(Report::msg)?;
    scheme.validate().map_err(Report::msg)?;
    // prove_with_witness only reads public input indices from the ACIR.
    // Keep the compiled R1CS and all witness builders, drop the source gates.
    scheme.program.functions[0].opcodes = Vec::new();
    Ok(scheme)
}

fn builder(bytes: &[u8], after: Digest) -> Result<circuit::Builder> {
    let child = decode(bytes, after)?;
    let (circuit, proof) = root::prove(child, after)?;
    eprintln!("Verified root STARK");
    circuit::record(&circuit, &proof)
}

/// Derive the circuit from a public example independent of the private proof.
pub fn setup(dir: &Path) -> Result<()> {
    std::fs::create_dir(dir)?;
    let doc = Document::read(
        &include_bytes!("../../examples/riemann-hypothesis/riemannHypothesis.vclaim")[..],
    )?;
    let builder = builder(doc.proof_bytes()?, doc.after.digest())?;
    eprintln!("Recorded static verifier");
    let (circuit, _) = export::export(builder)?;
    eprintln!("Compiling {} ACIR opcodes", circuit.opcodes.len());
    let scheme = compile(circuit)?;
    ensure!(
        scheme.r1cs.num_public_inputs == 8,
        "expected eight root limbs"
    );
    eprintln!(
        "Compiled {} rows and {} witnesses",
        scheme.size().0,
        scheme.size().1
    );
    file::write(&scheme, &dir.join("wrapper.nps")).map_err(Report::msg)?;
    let verifier = Verifier::from_noir_proof_scheme(scheme);
    file::write(&verifier, &dir.join("wrapper.pkv")).map_err(Report::msg)?;
    Ok(())
}
