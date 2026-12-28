//! Native closure check. All commitments come from the locally generated circuit keys.
mod metadata;

use super::*;
use openvm_stark_backend::proof::Proof;
use vlean_hash::Digest;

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BeforeBasis {
    Empty,
    Assumptions,
    Closed,
}

/// A transition authenticated under the circuit definitions in this executable.
#[derive(Debug)]
pub struct AuthenticatedRoots {
    before: Digest,
    after: Digest,
    basis: BeforeBasis,
}
impl AuthenticatedRoots {
    pub fn before(&self) -> Digest {
        self.before
    }
    pub fn after(&self) -> Digest {
        self.after
    }
    pub fn basis(&self) -> BeforeBasis {
        self.basis
    }
}
/// Low-level opening for a caller that has already interpreted the statement and
/// checked its axiom policy. Use vlean-verify for consumer theorem checks.
pub trait PrehashedOpening {
    fn check_prehashed_opening(
        &self,
        universes: u64,
        name: Digest,
        ty: Digest,
        exhibited_axioms: &[Digest],
        path: &[vlean_link::Level],
    ) -> Result<()>;
    /// Explicitly accept an opening conditional on the authenticated before tree.
    fn check_prehashed_opening_allow_assumptions(
        &self,
        universes: u64,
        name: Digest,
        ty: Digest,
        exhibited_axioms: &[Digest],
        path: &[vlean_link::Level],
    ) -> Result<()>;
}
impl PrehashedOpening for AuthenticatedRoots {
    fn check_prehashed_opening(
        &self,
        universes: u64,
        name: Digest,
        ty: Digest,
        exhibited_axioms: &[Digest],
        path: &[vlean_link::Level],
    ) -> Result<()> {
        ensure!(
            self.basis != BeforeBasis::Assumptions || self.before == vlean_hash::empty(),
            "theorem check rests on explicit assumptions"
        );
        self.check_prehashed_opening_allow_assumptions(universes, name, ty, exhibited_axioms, path)
    }
    fn check_prehashed_opening_allow_assumptions(
        &self,
        universes: u64,
        name: Digest,
        ty: Digest,
        exhibited_axioms: &[Digest],
        path: &[vlean_link::Level],
    ) -> Result<()> {
        verify_theorem(self.after, universes, name, ty, exhibited_axioms, path)
    }
}
/// Authenticate the requested roots under locally generated K, L, J0 and J keys.
/// The consumer supplies the acceptable assumptions and expected after root. Proof
/// metadata and serialized artifacts never select the expected key commitments.
pub fn verify_root(
    j0: &JoinKey,
    j: &JoinKey,
    proof: &Proof<SC>,
    before: Before<'_>,
    expected: Digest,
) -> Result<AuthenticatedRoots> {
    let pins = &generated_pins(j0, j)?;
    let (accepted, basis) = match before {
        Before::Empty => (vlean_hash::empty(), BeforeBasis::Empty),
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
            (stack[0], BeforeBasis::Assumptions)
        }
        Before::Closed(prior) => {
            let root = proof
                .public_values
                .get(1)
                .and_then(|s| s.get(..8))
                .ok_or_else(|| eyre::eyre!("root PV layout"))?
                .try_into()?;
            verify_transition(j0, j, prior, pins, vlean_hash::empty(), root)?;
            (root, BeforeBasis::Closed)
        }
    };
    verify_transition(j0, j, proof, pins, accepted, expected)?;
    Ok(AuthenticatedRoots {
        before: accepted,
        after: expected,
        basis,
    })
}

fn verify_theorem(
    root: Digest,
    universes: u64,
    name: Digest,
    ty: Digest,
    exhibited_axioms: &[Digest],
    path: &[vlean_link::Level],
) -> Result<()> {
    let declaration = vlean_hash::theorem(universes, &name, &ty)?;
    let axioms = vlean_hash::axiom_set(exhibited_axioms)?;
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

/// Authenticate a transition before interpreting the caller's trust premises.
pub fn verify_claimed_roots(
    j0: &JoinKey,
    j: &JoinKey,
    proof: &Proof<SC>,
    before: Digest,
    after: Digest,
) -> Result<()> {
    verify_transition(j0, j, proof, &generated_pins(j0, j)?, before, after)
}

fn verify_transition(
    j0: &JoinKey,
    j: &JoinKey,
    proof: &Proof<SC>,
    pins: &ExpectedKeys,
    accepted: Digest,
    expected: Digest,
) -> Result<()> {
    let key = metadata::check(
        &proof.public_values,
        &proof.trace_vdata,
        pins,
        accepted,
        expected,
    )?;
    // The final STARK check uses the locally generated VK selected by profile.
    let vk = match key {
        metadata::Key::First => j0,
        metadata::Key::Recursive => j,
    }
    .pk
    .get_vk();
    Engine::new(vk.inner.params.clone())
        .verify(&vk, proof)
        .map_err(|e| eyre::eyre!("root STARK: {e:?}"))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_field::PrimeCharacteristicRing;
    use vlean_hash::{self as hash, F};
    use vlean_link::Level;
    #[test]
    fn native_theorem_opening_has_no_length_limit() -> Result<()> {
        let name = hash::empty();
        let ty = hash::node(&name, &name);
        let th = hash::theorem(1, &name, &ty)?;
        let axs = hash::axiom_set(&[])?;
        let leaf = hash::leaf(&hash::core(&th.address, &th.info, &axs));
        let mut root = leaf;
        let mut levels = Vec::new();
        for i in 0..300 {
            let sibling = [F::from_usize(i); 8];
            let right = i % 2 == 0;
            levels.push(Level {
                sibling,
                current_on_right: right,
            });
            root = if right {
                hash::node(&sibling, &root)
            } else {
                hash::node(&root, &sibling)
            };
        }
        let conditional = AuthenticatedRoots {
            before: leaf,
            after: root,
            basis: BeforeBasis::Assumptions,
        };
        assert_eq!(
            conditional
                .check_prehashed_opening(1, name, ty, &[], &levels)
                .unwrap_err()
                .to_string(),
            "theorem check rests on explicit assumptions"
        );
        conditional.check_prehashed_opening_allow_assumptions(1, name, ty, &[], &levels)?;
        verify_theorem(root, 1, name, ty, &[], &levels)?;
        assert_eq!(
            verify_theorem(root, 1, name, ty, &[name], &levels)
                .unwrap_err()
                .to_string(),
            "theorem opening"
        );
        levels[299].current_on_right = !levels[299].current_on_right;
        assert_eq!(
            verify_theorem(root, 1, name, ty, &[], &levels)
                .unwrap_err()
                .to_string(),
            "theorem opening"
        );
        Ok(())
    }
}
