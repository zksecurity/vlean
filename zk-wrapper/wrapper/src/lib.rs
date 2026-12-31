//! ProveKit wrapper for a closed VLean Join. The sole public value is the output digest.
#![forbid(unsafe_code)]
mod circuit;
mod export;
pub mod vzk;

use acir::{
    circuit::{Circuit, Program},
    native_types::WitnessMap,
};
use eyre::{ensure, Report, Result};
use noirc_artifacts::program::ProgramArtifact;
use provekit_common::{
    file, FieldElement, NoirElement, NoirProof, NoirProofScheme, Prover, Verifier,
};
use provekit_prover::Prove;
use provekit_r1cs_compiler::NoirProofSchemeBuilder;
use provekit_verifier::Verify;
use sha2::{Digest as _, Sha256};
use std::{io::Read, path::Path};
use vlean_hash::Digest;
use vlean_verify::wire::Document;
use vlean_zk_root::RootProof;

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
fn record(root: RootProof) -> Result<(Circuit<NoirElement>, WitnessMap<NoirElement>)> {
    let builder = circuit::record(root)?;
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
    ensure!(!dir.try_exists()?, "key directory already exists");
    let doc = Document::read(EXAMPLE)?;
    let root = vlean_zk_root::prove(doc.proof_bytes()?)?;
    ensure!(
        root.output_root() == doc.after.digest(),
        "unexpected setup example"
    );
    let (circuit, _) = record(root)?;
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
    std::fs::create_dir(dir)?;
    std::fs::write(dir.join("wrapper.nps"), proving)?;
    std::fs::write(dir.join("wrapper.pkv"), verifying)?;
    Ok(())
}

// Pin the entire artifacts, including the challenge offsets and WHIR configuration.
// The proof cannot select a circuit or supply a replacement key.
const ACIR: &str = "c776f0e629565aa6e9b360e2f70d72996efa2f0cd2039a20ea8d3bcaa0f2daa5";
const SCHEME: &str = "2e4aa68cdb796acc6d16d38b82aa10097441663a73ae6ca39be827c4989be2fd";
const VERIFIER: &str = "34d01f29cfe600b0dff2e325c24324c41c905ef391c0a8e9469a5efda576c7d8";

/// Namespace the cache by the complete pinned verification artifact.
pub const CIRCUIT_ID: &str = VERIFIER;

fn check_pin(bytes: &[u8], pin: &str) -> Result<()> {
    let digest = format!("{:x}", Sha256::digest(bytes));
    ensure!(
        digest == pin,
        "unexpected wrapper key digest {digest}, expected {pin}"
    );
    Ok(())
}

fn read_key(path: &Path, pin: &str) -> Result<Vec<u8>> {
    // Both pinned files fit in 160 MiB. Bound reads even if a cache file
    // grows between the metadata check and the read.
    const LIMIT: u64 = 160 << 20;
    let file = vlean_verify::wire::open_input(path)?;
    let len = file.metadata()?.len();
    ensure!(len <= LIMIT, "oversized wrapper key");
    let mut bytes = Vec::with_capacity(len as usize);
    file.take(LIMIT + 1).read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 <= LIMIT, "oversized wrapper key");
    check_pin(&bytes, pin)?;
    Ok(bytes)
}

fn load<T: file::FileFormat>(path: &Path, pin: &str) -> Result<T> {
    let bytes = read_key(path, pin)?;
    file::deserialize(&bytes).map_err(Report::msg)
}

/// Wrap a raw openvm-stark-v1 Join. Only the returned ProveKit proof and
/// output digest are intended for publication.
pub fn wrap(dir: &Path, join: &[u8]) -> Result<(Digest, Vec<u8>)> {
    wrap_with(dir, || vlean_zk_root::prove(join))
}

/// Wrap an already proved root STARK without repeating the Join or root proving work.
pub fn wrap_root(dir: &Path, root: RootProof) -> Result<(Digest, Vec<u8>)> {
    wrap_with(dir, || Ok(root))
}

fn wrap_with(
    dir: &Path,
    get_root: impl FnOnce() -> Result<RootProof>,
) -> Result<(Digest, Vec<u8>)> {
    let (after, proof) = prove_with(dir, get_root)?;
    let bytes = file::serialize(&proof).map_err(Report::msg)?;
    verify(dir, after, &bytes)?;
    Ok((after, bytes))
}

fn prove_with(
    dir: &Path,
    get_root: impl FnOnce() -> Result<RootProof>,
) -> Result<(Digest, NoirProof)> {
    // Reject missing or substituted keys before starting the expensive root proof.
    read_key(&dir.join("wrapper.pkv"), VERIFIER)?;
    let scheme = load(&dir.join("wrapper.nps"), SCHEME)?;
    let root = get_root()?;
    let after = root.output_root();
    let (_, witness) = record(root)?;
    let prover = Prover::from_noir_proof_scheme(scheme);
    let proof = prover
        .prove_with_witness(witness)
        .map_err(|_| eyre::eyre!("ProveKit proof generation failed"))?;
    Ok((after, proof))
}

/// Verify against an independently supplied root. This checks no theorem,
/// opening, tree size, or axiom policy.
pub fn verify(dir: &Path, expected: Digest, bytes: &[u8]) -> Result<()> {
    let proof: NoirProof = file::deserialize(bytes).map_err(Report::msg)?;
    verify_proof(dir, expected, &proof)
}

fn verify_proof(dir: &Path, expected: Digest, proof: &NoirProof) -> Result<()> {
    ensure!(
        proof.public_inputs.0 == vlean_hash::to_u32s(&expected).map(FieldElement::from),
        "unexpected output root"
    );
    let mut verifier: Verifier = load(&dir.join("wrapper.pkv"), VERIFIER)?;
    verifier.verify(proof).map_err(Report::msg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires setup in target/keys and a full-size proof"]
    fn wrap_example() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../target/keys");
        let doc = Document::read(EXAMPLE)?;
        let (output, certificate) = wrap(&dir, doc.proof_bytes()?)?;
        assert_eq!(output, doc.after.digest());
        verify(&dir, doc.after.digest(), &certificate)
    }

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
}
