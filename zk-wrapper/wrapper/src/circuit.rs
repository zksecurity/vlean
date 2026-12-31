//! OpenVM's static verifier with VLean public values in place of VM continuations.
use eyre::{ensure, Result};
use halo2_base::gates::circuit::builder::BaseCircuitBuilder;
use openvm_static_verifier::{
    backend::Halo2Backend, chip_traits::GateInst, Fr, StaticVerifierCircuit,
};
use p3_field::PrimeField32;
use std::sync::Arc;
use vlean_zk_root::{RootProof, LOG_HEIGHTS};

pub(super) type Builder = BaseCircuitBuilder<Fr>;

pub(super) fn record(root: RootProof) -> Result<Builder> {
    let (root_vk, dag_commit, proof) = root.into_parts();
    let circuit = StaticVerifierCircuit::try_new(root_vk, dag_commit, &LOG_HEIGHTS)?;
    let mut builder = Builder::new(false)
        .use_lookup_bits(22)
        .use_instance_columns(1);
    let mut backend = Halo2Backend::new(Arc::new(builder.range_chip()), builder.main(0));
    let wires = circuit.populate_verify_stark_constraints(&mut backend, &proof);
    ensure!(
        wires.cached_commitment_roots.iter().all(Vec::is_empty)
            && wires.public_values.len() == circuit.root_vk.inner.per_air.len()
            && wires.public_values[0].len() == 8
            && wires.public_values[1].len() == 8
            && wires.public_values[2..].iter().all(Vec::is_empty),
        "unexpected static verifier inputs"
    );
    // The first stock AIR (1 here, 3 in OpenVM) authenticates the symbolic
    // constraint DAG. Without this pin the prover could choose the child AIRs.
    for (wire, limb) in wires.public_values[1]
        .iter()
        .zip(circuit.internal_recursive_dag_onion_commit)
    {
        let fixed = backend.load_constant(Fr::from(limb.as_canonical_u32() as u64));
        backend.constrain_equal(wire.value(), fixed);
    }
    // load_proof_wire uses bb_load_reduced_witness. These are the canonical
    // BabyBear cells absorbed in the transcript, in native digest order.
    builder.assigned_instances[0].extend(wires.public_values[0].iter().map(|w| w.value()));
    Ok(builder)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_verify::wire::Document;

    #[test]
    #[ignore = "records the full static verifier"]
    fn rejects_a_different_dag_commitment() -> Result<()> {
        let expected = {
            let (_, recursive) = vlean_join::generate_keys()?;
            openvm_static_verifier::compute_dag_onion_commit(&recursive.proving_key().get_vk())
        };
        let doc = Document::read(crate::EXAMPLE)?;
        let mut builder = record(vlean_zk_root::prove(doc.proof_bytes()?)?)?;
        let ctx = builder.main(0);
        {
            let mut copies = ctx.copy_manager.lock().unwrap();
            // The DAG limbs are the last constants loaded by record().
            let pins = copies.constant_equalities.last_chunk_mut::<8>().unwrap();
            assert_eq!(
                pins.each_ref().map(|(value, _)| *value),
                expected.map(|limb| Fr::from(limb.as_canonical_u32() as u64))
            );
            // Change the constant and its own advice together. Only the copy
            // to the proof's unchanged DAG limb should now disagree.
            let (value, cell) = &mut pins[0];
            *value += Fr::from(1);
            ctx.advice[cell.offset] = (*value).into();
        }
        let error = crate::export::export(builder).err().unwrap();
        assert_eq!(error.to_string(), "copy mismatch");
        Ok(())
    }
}
