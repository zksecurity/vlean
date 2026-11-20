//! Native verification of one kernel-level theorem against a locally pinned join proof.
mod export;
pub use export::Export;
use eyre::{ensure, Result};
use openvm_stark_backend::{proof::Proof, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeField32;
use serde::{Deserialize, Serialize};
use std::sync::Arc;
use vlean_hash::{self as h, Digest};
use vlean_join::{Assumption, Before, JoinKey};
use vlean_spike::{agg::ExpectedKeys, Engine, SC};

pub type Words = [u32; 8];
/// Hierarchical name components from anonymous outwards. Numeric components use decimal strings.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Component {
    Str(String),
    Num(String),
}
pub type Name = Vec<Component>;
fn name(parts: &Name) -> Result<Digest> {
    let mut name = h::name_anon();
    for p in parts {
        name = match p {
            Component::Str(s) => h::name_str(&name, s)?,
            Component::Num(n) => h::name_num(&name, n)?,
        };
    }
    Ok(name)
}
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AcceptedNode {
    Empty,
    Entry {
        declaration: Name,
        axioms: Vec<Words>,
    },
    Branch,
}
/// All fields of UserPolicy are supplied by the theorem consumer independently of publication.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UserPolicy {
    pub root: Words,
    pub theorem: Name,
    pub allowed_axioms: Vec<Words>,
    /// Postorder interpreted entries. The empty vector selects the empty root.
    pub before: Vec<AcceptedNode>,
}
#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub sibling: Words,
    pub current_on_right: bool,
}
/// Untrusted opening. The redundant claims give specific errors before folding.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Opening {
    pub address: Words,
    pub axiom_set: Words,
    pub axioms: Vec<Words>,
    pub path: Vec<Step>,
}
fn digest(x: Words) -> Result<Digest> {
    ensure!(
        x.iter().all(|&v| v < h::F::ORDER_U32),
        "noncanonical field limb"
    );
    Ok(h::from_u32s(x))
}
fn axset(xs: &[Words]) -> Result<Digest> {
    ensure!(xs.windows(2).all(|x| x[0] < x[1]), "axiom order");
    Ok(h::axiom_set(
        &xs.iter().copied().map(digest).collect::<Result<Vec<_>>>()?,
    )?)
}
fn check_opening(export: &Export, policy: &UserPolicy, w: &Opening) -> Result<Digest> {
    let t = export.theorem(name(&policy.theorem)?)?;
    ensure!(t.address == digest(w.address)?, "theorem address");
    let set = axset(&w.axioms)?;
    ensure!(set == digest(w.axiom_set)?, "axiom set digest");
    let allowed = policy
        .allowed_axioms
        .iter()
        .copied()
        .map(digest)
        .collect::<Result<std::collections::HashSet<_>>>()?;
    for &a in &w.axioms {
        ensure!(allowed.contains(&digest(a)?), "axiom outside allowlist");
    }
    let mut x = h::leaf(&h::core(&t.address, &t.info, &set));
    for level in &w.path {
        let s = digest(level.sibling)?;
        x = if level.current_on_right {
            h::node(&s, &x)
        } else {
            h::node(&x, &s)
        };
    }
    ensure!(x == digest(policy.root)?, "theorem opening endpoint");
    Ok(x)
}
pub struct Verifier {
    first: JoinKey,
    recursive: JoinKey,
    pins: ExpectedKeys,
}
impl Verifier {
    pub fn local() -> Result<Self> {
        let (_, vk) = vlean_circuit::KernelCircuit::new()
            .keygen(&Engine::new(app_params_with_100_bits_security(24)));
        let vk = Arc::new(vk);
        let (first, recursive) = vlean_join::generate_keys(vk.clone())?;
        let link = vlean_link::LinkProver::new(vk)?;
        let pins = vlean_join::expected_keys(&link, &first, &recursive)?;
        Ok(Self {
            first,
            recursive,
            pins,
        })
    }
    pub fn verify(
        &self,
        export: &Export,
        policy: &UserPolicy,
        opening: &Opening,
        proof: &[u8],
    ) -> Result<()> {
        let root = check_opening(export, policy, opening)?;
        let items = policy
            .before
            .iter()
            .map(|x| {
                Ok(match x {
                    AcceptedNode::Empty => Assumption::Empty,
                    AcceptedNode::Branch => Assumption::Branch,
                    AcceptedNode::Entry {
                        declaration,
                        axioms,
                    } => {
                        let d = export.interpreted(name(declaration)?)?;
                        Assumption::Entry {
                            address: d.address,
                            info: d.info,
                            axiom_set: axset(axioms)?,
                        }
                    }
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let before = if items.is_empty() {
            Before::Empty
        } else {
            Before::Assumptions(&items)
        };
        let vk = self.first.proving_key().get_vk();
        let proof = Proof::<SC>::decode_from_bytes_using_vk(&vk.inner, proof)?;
        vlean_join::verify_root(
            &self.first,
            &self.recursive,
            &proof,
            &self.pins,
            before,
            root,
        )
    }
}
