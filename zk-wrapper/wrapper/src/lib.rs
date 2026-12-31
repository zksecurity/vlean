//! ProveKit wrapper for a closed VLean Join. The sole public value is the output digest.
#![forbid(unsafe_code)]
mod circuit;
mod export;
pub mod vzk;

use acir::{
    circuit::{Circuit, Program},
    native_types::WitnessMap,
};
use eyre::{ensure, OptionExt, Report, Result};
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
    check_opening_masks(&scheme)?;
    // prove_with_witness only reads public input indices from the ACIR.
    // Keep the compiled R1CS and all witness builders, drop the source gates.
    scheme.program.functions[0].opcodes = Vec::new();
    Ok(scheme)
}

// ProveKit publishes three evaluation hints per commitment. Check the actual
// compiled gates from add_opening_mask_gates as well as their random builders.
fn check_opening_masks(scheme: &NoirProofScheme) -> Result<()> {
    use provekit_common::witness::{WitnessBuilder, WitnessStage};
    let split = &scheme.split_witness_builders;
    let r1cs = &scheme.r1cs;
    let w1 = scheme.whir_for_witness.w1_size;
    let first = r1cs
        .num_constraints()
        .checked_sub(6)
        .ok_or_eyre("missing mask rows")?;
    ensure!(
        scheme.whir_for_witness.num_challenges > 0,
        "missing range-check challenge"
    );
    let one = FieldElement::from(1u32);
    let two = FieldElement::from(2u32);
    for (stage, plan, columns, row) in [
        (
            WitnessStage::W1,
            &split.w1_layers,
            r1cs.num_public_inputs + 1..w1,
            first,
        ),
        (
            WitnessStage::W2,
            &split.w2_layers,
            w1..r1cs.num_witnesses(),
            first + 3,
        ),
    ] {
        let mut masks = plan
            .layers
            .iter()
            .flat_map(|l| &l.witness_builders)
            .filter_map(|w| match w {
                WitnessBuilder::Random(i, s) if *s == stage => Some(*i),
                _ => None,
            })
            .collect::<Vec<_>>();
        masks.sort_unstable();
        let [a, b, c] = masks[..] else {
            eyre::bail!("missing {stage:?} opening masks")
        };
        ensure!(
            a < b && b < c && columns.contains(&a) && columns.contains(&c),
            "invalid {stage:?} mask columns"
        );
        let gates = [
            [(a, one), (0, one), (a, one)],
            [(0, one), (b, one), (b, one)],
            [(c, one), (0, two), (c, two)],
        ];
        for (i, [left, right, out]) in gates.into_iter().enumerate() {
            ensure!(
                r1cs.a().iter_row(row + i).eq([left])
                    && r1cs.b().iter_row(row + i).eq([right])
                    && r1cs.c().iter_row(row + i).eq([out]),
                "unexpected {stage:?} opening mask gate {i}"
            );
        }
    }
    Ok(())
}

// Hash the constraints and public IDs, never the assignments. Reject a recording
// that would use different witness numbering or depend on the input proof.
fn record(root: RootProof) -> Result<(Circuit<NoirElement>, WitnessMap<NoirElement>)> {
    let builder = circuit::record(root)?;
    let (acir, witness) = export::export(builder)?;
    let digest = postcard::to_io(&acir, Sha256::new())?.finalize();
    ensure!(
        format!("{digest:x}") == ACIR,
        "unexpected static verifier recording {digest:x}, expected {ACIR}"
    );
    Ok((acir, witness))
}

const EXAMPLE: &[u8] =
    include_bytes!("../../../examples/riemann-hypothesis/riemannHypothesis.vclaim");

/// Derive the circuit from a public example independent of the private proof.
pub fn setup(dir: &Path) -> Result<()> {
    ensure!(!dir.try_exists()?, "key directory already exists");
    check_join_keys()?;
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
const JOIN_KEYS: &str = "06617653cae39c22d6714e5bbeda75b37811c54cc6acead3c641b74635a5f476";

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

// Verification bypasses the native Join verifier. Refuse a stale wrapper
// if the current build has moved to a different set of Join keys.
fn check_join_keys() -> Result<()> {
    let keys = vlean_zk_root::join_keys()?.to_bytes()?;
    ensure!(
        format!("{:x}", Sha256::digest(keys)) == JOIN_KEYS,
        "Join keys changed. Regenerate and review the wrapper circuit and both key pins."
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
    check_join_keys()?;
    read_key(&dir.join("wrapper.pkv"), VERIFIER)?;
    let scheme = load(&dir.join("wrapper.nps"), SCHEME)?;
    check_opening_masks(&scheme)?;
    let root = get_root()?;
    let after = root.output_root();
    // Only setup may report a changed recording digest. Its input is public.
    let (_, witness) = record(root).map_err(|_| eyre::eyre!("private root recording failed"))?;
    let prover = Prover::from_noir_proof_scheme(scheme);
    let proof = prover
        .prove_with_witness(witness)
        .map_err(|_| eyre::eyre!("ProveKit proof generation failed"))?;
    Ok((after, proof))
}

/// Bound the file read before decoding either certificate format.
pub fn read_certificate(path: &Path) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    vlean_verify::wire::open_input(path)?
        .take(vzk::MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= vzk::MAX_BYTES, "oversized certificate");
    Ok(bytes)
}

fn decode_np(bytes: &[u8]) -> Result<NoirProof> {
    // ProveKit 1.2.1 writes NPSProof v1.1 followed by Zstandard. Reject other
    // compression formats before invoking the generic ProveKit decoder.
    const HEADER: &[u8] = b"\xdc\xdfOZkp\x01\x00NPSProof\x01\x00\x01\x00\x28\xb5\x2f\xfd";
    ensure!(bytes.len() <= vzk::MAX_BYTES, "oversized certificate");
    ensure!(
        bytes.starts_with(HEADER),
        "unexpected ProveKit proof header"
    );
    let proof: NoirProof = file::deserialize(bytes).map_err(Report::msg)?;
    ensure!(
        file::serialize(&proof).map_err(Report::msg)? == bytes,
        "noncanonical ProveKit certificate"
    );
    Ok(proof)
}

/// Verify an exact standalone .np certificate against an independent root.
/// This checks no theorem, opening, tree size, or axiom policy.
pub fn verify(dir: &Path, expected: Digest, bytes: &[u8]) -> Result<()> {
    let proof = decode_np(bytes)?;
    verify_proof(dir, expected, &proof)
}

fn verify_proof(dir: &Path, expected: Digest, proof: &NoirProof) -> Result<()> {
    ensure!(
        proof.public_inputs.0 == vlean_hash::to_u32s(&expected).map(FieldElement::from),
        "unexpected output root"
    );
    check_join_keys()?;
    let mut verifier: Verifier = load(&dir.join("wrapper.pkv"), VERIFIER)?;
    verifier.verify(proof).map_err(Report::msg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wrapper_targets_the_embedded_join_keys() -> Result<()> {
        check_join_keys()
    }

    #[test]
    #[ignore = "records the full static verifier"]
    fn pinned_static_verifier() -> Result<()> {
        use acir::native_types::Witness;

        let doc = Document::read(EXAMPLE)?;
        let root = vlean_zk_root::prove(doc.proof_bytes()?)?;
        let (circuit, witness) = record(root)?;
        assert_eq!(circuit.public_inputs().indices(), [0, 1, 2, 3, 4, 5, 6, 7]);
        for (i, limb) in vlean_hash::to_u32s(&doc.after.digest())
            .into_iter()
            .enumerate()
        {
            assert_eq!(witness[&Witness(i as u32)], NoirElement::from(limb));
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires setup in target/keys"]
    fn pinned_opening_masks() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../target/keys");
        let scheme = load(&dir.join("wrapper.nps"), SCHEME)?;
        check_opening_masks(&scheme)
    }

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
        let mut changed = scheme.clone();
        // All six random builders are still present but a mask row has moved.
        changed.r1cs.add_constraint(&[], &[], &[]);
        assert!(check_opening_masks(&changed).is_err());
        let verifier = Verifier::from_noir_proof_scheme(scheme.clone());
        let prover = Prover::from_noir_proof_scheme(scheme);
        let mut proof = prover
            .clone()
            .prove_with_witness(map.clone())
            .map_err(Report::msg)?;
        let other = prover.prove_with_witness(map).map_err(Report::msg)?;
        assert_eq!(proof.public_inputs, other.public_inputs);
        assert_ne!(
            proof.whir_r1cs_proof.narg_string,
            other.whir_r1cs_proof.narg_string
        );
        assert_ne!(proof.whir_r1cs_proof.hints, other.whir_r1cs_proof.hints);
        verifier.clone().verify(&proof).map_err(Report::msg)?;
        verifier.clone().verify(&other).map_err(Report::msg)?;
        let mut bytes = file::serialize(&proof).map_err(Report::msg)?;
        assert_eq!(decode_np(&bytes)?, proof);
        bytes[18] += 1;
        assert!(decode_np(&bytes).is_err());
        bytes[18] -= 1;
        bytes.push(0);
        assert!(decode_np(&bytes).is_err());
        let mut extra = proof.clone();
        extra.whir_r1cs_proof.hints.push(0);
        assert!(verifier.clone().verify(&extra).is_err());
        let mut extra = proof.clone();
        extra.whir_r1cs_proof.narg_string.push(0);
        assert!(verifier.clone().verify(&extra).is_err());
        proof.public_inputs.0[0] += FieldElement::from(1u32);
        assert!(verifier.clone().verify(&proof).is_err());
        Ok(())
    }
}
