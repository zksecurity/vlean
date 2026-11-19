//! Native closure check. The caller supplies the expected key commitments.
use super::*;
use openvm_stark_backend::proof::Proof;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_hash::Digest;
use vlean_spike::{agg::ExpectedKeys, F};
/// Postorder tree supplied by the verifier, including every accepted declaration triple.
pub enum Assumption {
    Empty,
    Entry {
        address: Digest,
        info: Digest,
        axiom_set: Digest,
    },
    Branch,
}
pub enum Before<'a> {
    Empty,
    Assumptions(&'a [Assumption]),
    /// An independently verified transition from the empty root under the same pins.
    Closed(&'a Proof<SC>),
}

/// Authenticate a transition ending at `expected`. For a theorem claim, pass
/// that same digest and the accepted axiom list to [`verify_theorem`].
pub fn verify_root(
    j0: &JoinKey,
    j: &JoinKey,
    proof: &Proof<SC>,
    pins: &ExpectedKeys,
    before: Before<'_>,
    expected: Digest,
) -> Result<()> {
    let accepted = match before {
        Before::Empty => vlean_hash::empty(),
        Before::Assumptions(items) => {
            let mut stack = Vec::new();
            for item in items {
                let value = match item {
                    Assumption::Empty => vlean_hash::empty(),
                    Assumption::Entry {
                        address,
                        info,
                        axiom_set,
                    } => vlean_hash::leaf(&vlean_hash::core(address, info, axiom_set)),
                    Assumption::Branch => {
                        let right = stack
                            .pop()
                            .ok_or_else(|| eyre::eyre!("incomplete assumptions"))?;
                        let left = stack
                            .pop()
                            .ok_or_else(|| eyre::eyre!("incomplete assumptions"))?;
                        vlean_hash::node(&left, &right)
                    }
                };
                stack.push(value);
            }
            ensure!(stack.len() == 1, "incomplete assumption tree");
            stack[0]
        }
        Before::Closed(prior) => {
            let root = proof
                .public_values
                .get(1)
                .and_then(|s| s.get(..8))
                .ok_or_else(|| eyre::eyre!("root PV layout"))?
                .try_into()?;
            verify_transition(j0, j, prior, pins, vlean_hash::empty(), root)?;
            root
        }
    };
    verify_transition(j0, j, proof, pins, accepted, expected)
}

/// Check the user's kernel-level theorem and accepted axiom list against a verified after root.
pub fn verify_theorem(
    root: Digest,
    universes: u64,
    name: Digest,
    ty: Digest,
    accepted_axioms: &[Digest],
    path: &[vlean_link::Level],
) -> Result<()> {
    let declaration = vlean_hash::theorem(universes, &name, &ty)?;
    let axioms = vlean_hash::axiom_set(accepted_axioms)?;
    let mut value = vlean_hash::leaf(&vlean_hash::core(
        &declaration.address,
        &declaration.info,
        &axioms,
    ));
    for level in path {
        value = if level.current_on_right {
            vlean_hash::node(&level.sibling, &value)
        } else {
            vlean_hash::node(&value, &level.sibling)
        };
    }
    ensure!(value == root, "theorem opening");
    Ok(())
}

fn verify_transition(
    j0: &JoinKey,
    j: &JoinKey,
    proof: &Proof<SC>,
    pins: &ExpectedKeys,
    accepted: Digest,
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
        (2, 2) => (j, pins.join_recursive, pins.join_recursive),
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
        proof.public_values[1][..8] == accepted && proof.public_values[1][8..] == expected,
        "before or after root"
    );
    Engine::new(vk.inner.params.clone())
        .verify(&vk, proof)
        .map_err(|e| eyre::eyre!("root STARK: {e:?}"))?;
    Ok(())
}
