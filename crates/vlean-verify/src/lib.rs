//! Native verification of one kernel-level theorem against a locally pinned join proof.
mod export;
mod json;
pub use export::Export;
use eyre::{ensure, Result, WrapErr};
use openvm_stark_backend::proof::Proof;
use p3_field::PrimeField32;
use serde::{Deserialize, Serialize};
use vlean_hash::{self as h, Digest};
use vlean_join::{Assumption, Before, JoinKey};
use vlean_spike::SC;

pub type Words = [u32; 8];
/// Hierarchical name components from anonymous outwards. Numeric components use decimal strings.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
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
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum AcceptedNode {
    Empty,
    Entry {
        declaration: Name,
        axioms: Vec<Name>,
    },
    Branch,
}
/// The consumer selects the publication root, theorem and trust policy. Names resolve in the consumer’s own export.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UserPolicy {
    pub root: Words,
    pub theorem: Name,
    pub allowed_axioms: Vec<Name>,
    /// Complete postorder assumption tree. Leave empty to select E or provide a closed prior proof.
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
fn check_opening<'a>(
    export: &Export,
    policy: &'a UserPolicy,
    w: &Opening,
    root: Digest,
) -> Result<(h::AddrInfo, Vec<&'a Name>)> {
    let t = export.theorem(name(&policy.theorem)?)?;
    ensure!(t.address == digest(w.address)?, "theorem address");
    let set = axset(&w.axioms)?;
    ensure!(set == digest(w.axiom_set)?, "axiom set digest");
    let allowed = policy
        .allowed_axioms
        .iter()
        .map(|n| Ok((export.axiom(name(n)?)?, n)))
        .collect::<Result<std::collections::HashMap<_, _>>>()?;
    let bound = w
        .axioms
        .iter()
        .map(|&w| {
            allowed
                .get(&digest(w)?)
                .copied()
                .ok_or_else(|| eyre::eyre!("axiom outside allowlist"))
        })
        .collect::<Result<Vec<_>>>()?;
    let mut x = h::leaf(&h::core(&t.address, &t.info, &set));
    for level in &w.path {
        let s = digest(level.sibling)?;
        x = if level.current_on_right {
            h::node(&s, &x)
        } else {
            h::node(&x, &s)
        };
    }
    ensure!(x == root, "theorem opening endpoint");
    Ok((t, bound))
}
#[derive(Serialize)]
pub struct InterpretedTriple {
    pub address: Words,
    pub info: Words,
    pub axiom_set: Words,
}
/// A successful theorem check records all the premises on which it rests.
#[derive(Serialize)]
pub struct Verification<'a> {
    pub root: Words,
    pub before_root: Words,
    pub conditional: bool,
    pub theorem: &'a Name,
    pub assumptions: &'a [AcceptedNode],
    pub assumed_triples_in_leaf_order: Vec<InterpretedTriple>,
    pub address: Words,
    pub info: Words,
    pub allowed_axioms: &'a [Name],
    pub axiom_bound: Vec<&'a Name>,
}
pub struct Verifier {
    first: JoinKey,
    recursive: JoinKey,
}
impl Verifier {
    pub fn local() -> Result<Self> {
        let (first, recursive) = vlean_join::generate_keys()?;
        Ok(Self { first, recursive })
    }
    pub fn verify<'a>(
        &self,
        export: &Export,
        policy: &'a UserPolicy,
        opening: &Opening,
        proof: &[u8],
        prior_proof: Option<&[u8]>,
    ) -> Result<Verification<'a>> {
        let root = digest(policy.root)?;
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
                            axiom_set: h::axiom_set(
                                &axioms
                                    .iter()
                                    .map(|n| export.axiom(name(n)?))
                                    .collect::<Result<Vec<_>>>()?,
                            )?,
                        }
                    }
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let vk = self.first.proving_key().get_vk();
        let decode = |b: &[u8]| Proof::<SC>::decode_from_bytes_using_vk(&vk.inner, b);
        let proof = decode(proof).wrap_err("final proof does not use the join frame")?;
        let prior = prior_proof.map(decode).transpose()?;
        let before = match (items.is_empty(), prior.as_ref()) {
            (true, Some(p)) => Before::Closed(p),
            (true, None) => Before::Empty,
            (false, None) => Before::Assumptions(&items),
            (false, Some(_)) => {
                eyre::bail!("select a complete assumption tree or a closed prior proof")
            }
        };
        let verified = vlean_join::verify_root(&self.first, &self.recursive, &proof, before, root)?;
        let (statement, bound) = check_opening(export, policy, opening, verified.after())?;
        Ok(Verification {
            root: h::to_u32s(&verified.after()),
            before_root: h::to_u32s(&verified.before()),
            conditional: items.iter().any(|x| matches!(x, Assumption::Entry { .. })),
            theorem: &policy.theorem,
            assumptions: &policy.before,
            assumed_triples_in_leaf_order: items
                .iter()
                .filter_map(|item| match item {
                    Assumption::Entry {
                        address,
                        info,
                        axiom_set,
                    } => Some(InterpretedTriple {
                        address: h::to_u32s(address),
                        info: h::to_u32s(info),
                        axiom_set: h::to_u32s(axiom_set),
                    }),
                    _ => None,
                })
                .collect(),
            address: h::to_u32s(&statement.address),
            info: h::to_u32s(&statement.info),
            allowed_axioms: &policy.allowed_axioms,
            axiom_bound: bound,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    const HEADER: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}"#;
    fn parsed(records: &str) -> Result<Export> {
        Export::read(Cursor::new(format!("{HEADER}\n{records}")))
    }
    #[test]
    fn statement_only_hashing_and_axiom_identity() -> Result<()> {
        let fixture = include_str!("../../../tests/lean/PhaseA.ndjson");
        let original = Export::read(Cursor::new(fixture))?;
        let partial = fixture
            .lines()
            .filter(|l| !l.contains(r#""name":2,"type":1"#))
            .map(|line| {
                if line.contains(r#""thm""#) {
                    let mut x: serde_json::Value = serde_json::from_str(line).unwrap();
                    x["thm"].as_object_mut().unwrap().remove("value");
                    x.to_string()
                } else {
                    line.to_owned()
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        let selected = h::name_str(&h::name_anon(), "useAxiom")?;
        let a = original.theorem(selected)?;
        assert_eq!(a, Export::read(Cursor::new(partial))?.theorem(selected)?);
        let base = h::name_str(&h::name_anon(), "baseP")?;
        assert_eq!(
            original.axiom(base)?,
            h::axiom(0, &base, &h::expr_sort(&h::level_zero()))?.address
        );
        assert!(original.theorem(base).is_err());
        assert!(original.axiom(selected).is_err());
        assert!(digest([h::F::ORDER_U32; 8]).is_err());
        assert!(axset(&[[2; 8], [1; 8]]).is_err());
        Ok(())
    }
    #[test]
    fn interpret_real_block_interfaces() -> Result<()> {
        for bytes in [
            include_str!("../../../tests/lean/InductiveAdmission.ndjson"),
            include_str!("../../../tests/lean/NestedAdmission.ndjson"),
            include_str!("../../../tests/lean/QuotientCases.ndjson"),
        ] {
            let export = Export::read(Cursor::new(bytes))?;
            let mut importer = vlean_import::Import::new();
            importer.read(Cursor::new(bytes))?;
            for member in importer.decls.clone() {
                let hashes = export.interpreted(importer.name_digest(member.name))?;
                assert_eq!(
                    (hashes.address, hashes.info),
                    (member.address, member.info),
                    "{}",
                    importer.name_string(member.name)
                );
            }
        }
        Ok(())
    }
    #[test]
    fn export_format_and_cycles() -> Result<()> {
        assert!(Export::read(Cursor::new("{}")).is_err());
        assert!(parsed(r#"{"in":1,"str":{"pre":0,"str":"x"},"unexpected":0}"#).is_err());
        let env = parsed(
            r#"{"in":1,"str":{"pre":0,"str":"T"}}
{"ie":0,"const":{"name":1,"us":[]}}
{"thm":{"name":1,"levelParams":[],"type":0}}"#,
        )?;
        assert!(env
            .theorem(h::name_str(&h::name_anon(), "T")?)
            .unwrap_err()
            .to_string()
            .contains("cyclic"));
        assert!(parsed(r#"{"in":1,"str":{"pre":0,"str":"x","pre":0}}"#).is_err());
        assert!(parsed(r#"{"in":1,"str":{"pre":0,"str":"x","address":1}}"#).is_err());
        let big = "184467440737095516161";
        let env = parsed(&format!(
            r#"{{"in":1,"num":{{"pre":0,"i":{big}}}}}
{{"ie":0,"sort":0}}
{{"thm":{{"name":1,"levelParams":[],"type":0}}}}"#
        ))?;
        assert!(env.theorem(h::name_num(&h::name_anon(), big)?).is_ok());
        let mut q = include_str!("../../../tests/lean/QuotientCases.ndjson").to_string();
        q = q.replace(r#""str":"Eq""#, r#""str":"AnotherEq""#);
        let env = Export::read(Cursor::new(q))?;
        assert!(env
            .interpreted(h::name_str(&h::name_anon(), "Quot")?)
            .is_err());
        Ok(())
    }
}
