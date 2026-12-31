//! ProveKit wrapper for a closed VLean Join. The sole public value is the output digest.
#![forbid(unsafe_code)]
mod circuit;
mod export;
mod root;

use acir::{
    circuit::{Circuit, Program},
    native_types::WitnessMap,
};
use eyre::{ensure, OptionExt, Report, Result};
use noirc_artifacts::program::ProgramArtifact;
use openvm_stark_backend::proof::Proof;
use provekit_common::{
    file, FieldElement, NoirElement, NoirProof, NoirProofScheme, Prover, Verifier,
};
use provekit_prover::Prove;
use provekit_r1cs_compiler::NoirProofSchemeBuilder;
use provekit_verifier::Verify;
use sha2::{Digest as _, Sha256};
use std::path::Path;
use vlean_circuit::SC;
use vlean_hash::Digest;
use vlean_join::{verify_root, Before, VerifyingKeys};
use vlean_verify::wire::Document;

/// Decode the common Join frame and preflight it before OpenVM indexes any child traces.
/// This is for the prover. The circuit must enforce the same statement independently.
fn decode(bytes: &[u8]) -> Result<(Proof<SC>, Digest)> {
    let keys = VerifyingKeys::embedded()?;
    let proof = Proof::decode_from_bytes_using_vk(&keys.first().inner, bytes)?;
    let after = proof
        .public_values
        .get(1)
        .and_then(|v| v.get(8..))
        .ok_or_eyre("missing output root")?
        .try_into()?;
    verify_root(&keys, &proof, Before::Empty, after)?;
    Ok((proof, after))
}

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
    // The pinned compiler adds three random opening masks per commitment.
    // Keep this check in release builds too.
    use provekit_common::witness::{WitnessBuilder, WitnessStage};
    let split = &scheme.split_witness_builders;
    ensure!(
        scheme.whir_for_witness.num_challenges > 0,
        "missing range-check challenge"
    );
    for (stage, plan) in [
        (WitnessStage::W1, &split.w1_layers),
        (WitnessStage::W2, &split.w2_layers),
    ] {
        let masks = plan
            .layers
            .iter()
            .flat_map(|l| &l.witness_builders)
            .filter(|w| matches!(w, WitnessBuilder::Random(_, s) if *s == stage))
            .count();
        ensure!(masks == 3, "missing {stage:?} opening masks");
    }
    // prove_with_witness only reads public input indices from the ACIR.
    // Keep the compiled R1CS and all witness builders, drop the source gates.
    scheme.program.functions[0].opcodes = Vec::new();
    Ok(scheme)
}

// Hash the constraints and public IDs, never the assignments. Reject a recording
// that would use different witness numbering or depend on the input proof.
fn record(
    child: Proof<SC>,
    after: Digest,
) -> Result<(Circuit<NoirElement>, WitnessMap<NoirElement>)> {
    let (circuit, proof) = root::prove(child, after)?;
    let builder = circuit::record(&circuit, &proof)?;
    let (acir, witness) = export::export(builder)?;
    let digest = postcard::to_io(&acir, Sha256::new())?.finalize();
    ensure!(
        format!("{digest:x}") == ACIR,
        "unexpected static verifier recording"
    );
    Ok((acir, witness))
}

const EXAMPLE: &[u8] =
    include_bytes!("../../../examples/riemann-hypothesis/riemannHypothesis.vclaim");

/// Derive the circuit from a public example independent of the private proof.
pub fn setup(dir: &Path) -> Result<()> {
    std::fs::create_dir(dir)?;
    let doc = Document::read(EXAMPLE)?;
    let (child, after) = decode(doc.proof_bytes()?)?;
    ensure!(after == doc.after.digest(), "unexpected setup example");
    let (circuit, _) = record(child, after)?;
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
    let proving = file::serialize(&scheme).map_err(Report::msg)?;
    let verifier = Verifier::from_noir_proof_scheme(scheme);
    let verifying = file::serialize(&verifier).map_err(Report::msg)?;
    check_pin(&proving, SCHEME)?;
    check_pin(&verifying, VERIFIER)?;
    std::fs::write(dir.join("wrapper.nps"), proving)?;
    std::fs::write(dir.join("wrapper.pkv"), verifying)?;
    Ok(())
}

// Pin the entire artifacts, including the challenge offsets and WHIR configuration.
// The proof cannot select a circuit or supply a replacement key.
const ACIR: &str = "c776f0e629565aa6e9b360e2f70d72996efa2f0cd2039a20ea8d3bcaa0f2daa5";
const SCHEME: &str = "2e4aa68cdb796acc6d16d38b82aa10097441663a73ae6ca39be827c4989be2fd";
const VERIFIER: &str = "34d01f29cfe600b0dff2e325c24324c41c905ef391c0a8e9469a5efda576c7d8";

fn check_pin(bytes: &[u8], pin: &str) -> Result<()> {
    let digest = format!("{:x}", Sha256::digest(bytes));
    ensure!(
        digest == pin,
        "unexpected wrapper key digest {digest}, expected {pin}"
    );
    Ok(())
}

fn load<T: file::FileFormat>(path: &Path, pin: &str) -> Result<T> {
    let bytes = std::fs::read(path)?;
    check_pin(&bytes, pin)?;
    file::deserialize(&bytes).map_err(Report::msg)
}

/// Wrap a raw openvm-stark-v1 Join. Only the returned ProveKit proof and
/// output digest are intended for publication.
pub fn wrap(dir: &Path, join: &[u8]) -> Result<(Digest, Vec<u8>)> {
    let (child, after) = decode(join)?;
    let scheme = load(&dir.join("wrapper.nps"), SCHEME)?;
    let (_, witness) = record(child, after)?;
    let prover = Prover::from_noir_proof_scheme(scheme);
    let proof = prover.prove_with_witness(witness).map_err(Report::msg)?;
    let bytes = file::serialize(&proof).map_err(Report::msg)?;
    verify(dir, after, &bytes)?;
    Ok((after, bytes))
}

/// Verify against an independently supplied root. This checks no theorem,
/// opening, tree size, or axiom policy.
pub fn verify(dir: &Path, expected: Digest, bytes: &[u8]) -> Result<()> {
    let proof: NoirProof = file::deserialize(bytes).map_err(Report::msg)?;
    ensure!(
        proof.public_inputs.0 == vlean_hash::to_u32s(&expected).map(FieldElement::from),
        "unexpected output root"
    );
    let mut verifier: Verifier = load(&dir.join("wrapper.pkv"), VERIFIER)?;
    verifier.verify(&proof).map_err(Report::msg)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_verify::wire::Document;

    #[test]
    fn masked_round_trip() -> Result<()> {
        use halo2_base::gates::{GateInstructions, RangeInstructions};
        use openvm_static_verifier::Fr;

        let mut b = circuit::Builder::new(false)
            .use_lookup_bits(8)
            .use_instance_columns(1);
        let range = b.range_chip();
        let ctx = b.main(0);
        let mut sum = ctx.load_constant(Fr::from(1));
        for i in 0..256 {
            let x = ctx.load_witness(Fr::from(i));
            range.range_check(ctx, x, 8);
            sum = range.gate().mul_add(ctx, x, x, sum);
        }
        b.assigned_instances[0].push(sum);
        let (c, map) = export::export(b)?;
        let scheme = compile(c)?;
        let verifier = Verifier::from_noir_proof_scheme(scheme.clone());
        let prover = Prover::from_noir_proof_scheme(scheme);
        let mut proof = prover
            .clone()
            .prove_with_witness(map.clone())
            .map_err(Report::msg)?;
        let other = prover.prove_with_witness(map).map_err(Report::msg)?;
        assert_ne!(proof, other);
        verifier.clone().verify(&proof).map_err(Report::msg)?;
        verifier.clone().verify(&other).map_err(Report::msg)?;
        proof.public_inputs.0[0] += FieldElement::from(1u32);
        assert!(verifier.clone().verify(&proof).is_err());
        Ok(())
    }

    #[test]
    fn preflight() -> Result<()> {
        let doc = Document::read(EXAMPLE)?;
        let bytes = doc.proof_bytes()?;
        let (mut child, after) = decode(bytes)?;
        assert_eq!(after, doc.after.digest());
        assert!(decode(&bytes[1..]).is_err());
        use openvm_stark_backend::codec::Encode;
        child.public_values[1][..8].copy_from_slice(&after);
        assert!(decode(&child.encode_to_vec()?).is_err());
        Ok(())
    }
}
