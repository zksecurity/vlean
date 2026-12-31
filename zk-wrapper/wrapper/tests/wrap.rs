//! Pruning happens before the wrapper, using an ordinary VLean Rearrange.
use eyre::{Report, Result};
use openvm_stark_backend::{codec::Encode, proof::Proof};
use p3_field::PrimeCharacteristicRing;
use provekit_common::{file, FieldElement, NoirProof};
use std::path::Path;
use vlean_circuit::SC;
use vlean_hash as h;
use vlean_join::{generate_keys, VerifyingKeys};
use vlean_prove::{Item, JoinProver, Level, Mode};
use vlean_verify::wire::{Document, Record};
use vlean_zk_wrapper::{verify, wrap_root};

#[test]
#[ignore = "requires setup in target/keys and a full-size proof"]
fn wrap_pruned_join() -> Result<()> {
    let dir = &Path::new(env!("CARGO_MANIFEST_DIR")).join("../target/keys");
    let doc = Document::read(
        &include_bytes!("../../../examples/riemann-hypothesis/riemannHypothesis.vclaim")[..],
    )?;
    let [_, Record::Set { axioms, .. }, Record::Opening {
        address,
        info,
        path,
        ..
    }, _] = doc.records()
    else {
        panic!("unexpected example layout")
    };
    let set = h::axiom_set(&axioms.iter().map(|x| x.digest()).collect::<Vec<_>>())?;
    let leaf = h::leaf(&h::core(&address.digest(), &info.digest(), &set));
    let path: Vec<_> = path
        .iter()
        .map(|&(side, sibling)| Level {
            current_on_right: side == 1,
            sibling: sibling.digest(),
        })
        .collect();
    let keys = VerifyingKeys::embedded()?;
    let child = Proof::<SC>::decode_from_bytes_using_vk(&keys.first().inner, doc.proof_bytes()?)?;
    let (_, recursive) = generate_keys()?;
    let pruned = recursive.prove(&[child], Mode::Rearrange(&[Item::Open(leaf, &path)]))?;
    let root = vlean_zk_root::prove(&pruned.encode_to_vec()?)?;
    assert_eq!(root.output_root(), leaf);
    let (after, bytes) = wrap_root(dir, root)?;
    assert_eq!(after, leaf);
    assert_ne!(after, doc.after.digest());
    verify(dir, leaf, &bytes)?;
    assert!(verify(dir, doc.after.digest(), &bytes).is_err());
    assert!(verify(dir, leaf, &bytes[..bytes.len() / 2]).is_err());

    let proof: NoirProof = file::deserialize(&bytes).map_err(Report::msg)?;
    for i in 0..8 {
        // Change the caller's root too, so rejection requires the proof check.
        let mut wrong = leaf;
        wrong[i] += h::F::ONE;
        let mut changed = proof.clone();
        changed.public_inputs.0[i] = FieldElement::from(h::to_u32s(&wrong)[i]);
        let encoded = file::serialize(&changed).map_err(Report::msg)?;
        assert!(
            verify(dir, wrong, &encoded).is_err(),
            "unbound root limb {i}"
        );
    }
    let mut broken = proof;
    broken.whir_r1cs_proof.narg_string[0] ^= 1;
    let encoded = file::serialize(&broken).map_err(Report::msg)?;
    assert!(verify(dir, leaf, &encoded).is_err());
    Ok(())
}
