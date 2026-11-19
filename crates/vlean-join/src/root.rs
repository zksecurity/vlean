//! Native closure check. The caller supplies the expected key commitments.
use super::*;
use openvm_stark_backend::proof::Proof;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_hash::Digest;
use vlean_spike::{agg::ExpectedKeys, F};
pub fn verify_root(
    j0: &JoinKey,
    j: &JoinKey,
    proof: &Proof<SC>,
    pins: &ExpectedKeys,
    expected: Digest,
) -> Result<()> {
    ensure!(
        proof.public_values.len() == 45
            && proof.public_values[0].len() == 66
            && proof.public_values[1].len() == 16
            && proof.public_values[2..].iter().all(Vec::is_empty),
        "root PV layout"
    );
    let meta = &proof.public_values[0];
    let depth = meta[49].as_canonical_u32();
    let (vk, layer, actual) = match (meta[0].as_canonical_u32(), depth) {
        (1, 0) => (j0, pins.join_for_link, pins.link),
        (2, 1) => (j, pins.join_recursive, pins.join_for_link),
        (2, 2..=256) => (j, pins.join_recursive, pins.join_recursive),
        _ => eyre::bail!("root flag or depth"),
    };
    let vk = vk.pk.get_vk();
    ensure!(vk.pre_hash == layer.vk_pre_hash, "root VK pre-hash");
    ensure!(
        proof.trace_vdata.len() == 45
            && proof
                .trace_vdata
                .iter()
                .enumerate()
                .all(|(i, t)| if i == 3 {
                    t.as_ref()
                        .is_some_and(|t| t.cached_commitments.as_slice() == [actual.cached_commit])
                } else {
                    t.as_ref().is_none_or(|t| t.cached_commitments.is_empty())
                }),
        "root cached commitment or layout"
    );
    for (offset, pin, set) in [
        (1, pins.kernel, true),
        (17, pins.link, true),
        (33, pins.join_for_link, depth >= 1),
        (50, pins.join_recursive, depth >= 2),
    ] {
        if set {
            ensure!(
                meta[offset..offset + 8] == pin.cached_commit
                    && meta[offset + 8..offset + 16] == pin.vk_pre_hash,
                "root key pair at {offset}"
            );
        } else {
            ensure!(
                meta[offset..offset + 16] == [F::ZERO; 16],
                "unused root key at {offset}"
            );
        }
    }
    ensure!(
        proof.public_values[1][..8] == expected && proof.public_values[1][8..] == expected,
        "root subject or context"
    );
    Engine::new(vk.inner.params.clone())
        .verify(&vk, proof)
        .map_err(|e| eyre::eyre!("root STARK: {e:?}"))?;
    Ok(())
}
