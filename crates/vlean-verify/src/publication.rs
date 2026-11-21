//! The strict publication claim authenticates an entire declaration-only tree from E.
use super::*;
use std::collections::{HashMap, HashSet};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    name: String,
    address: Words,
    info: Words,
    axioms: Vec<Words>,
}

impl Entry {
    fn leaf(&self, export: &mut super::export::Resolver) -> Result<Digest> {
        let address = digest(self.address)?;
        let info = digest(self.info)?;
        export.check_interface(&self.name, address, info)?;
        Ok(h::leaf(&h::core(&address, &info, &axset(&self.axioms)?)))
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Token {
    Empty,
    Entry(Entry),
    Branch,
    Batch(usize),
    Subtree(Words),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Subtree {
    role: String,
    root: Words,
    tree: Vec<Token>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Publication {
    before: Vec<Token>,
    before_root: Words,
    after_root: Words,
    after: Option<Vec<Token>>,
    library_base: Option<Vec<Token>>,
    subtrees: Vec<Subtree>,
    batches: Vec<Vec<Entry>>,
}

fn fold(
    export: &mut super::export::Resolver,
    tokens: &[Token],
    reference: &mut impl FnMut(&Token) -> Result<Digest>,
) -> Result<Digest> {
    let mut stack = Vec::new();
    for t in tokens {
        let value = match t {
            Token::Empty => h::empty(),
            Token::Branch => {
                let r = stack
                    .pop()
                    .ok_or_else(|| eyre::eyre!("missing right child"))?;
                let l = stack
                    .pop()
                    .ok_or_else(|| eyre::eyre!("missing left child"))?;
                h::node(&l, &r)
            }
            Token::Entry(e) => e.leaf(export)?,
            t => reference(t)?,
        };
        stack.push(value);
    }
    ensure!(stack.len() == 1, "incomplete publication tree");
    Ok(stack[0])
}

impl Publication {
    /// Recompute all typed leaves. The caller also authenticates E -> expected under the pinned keys.
    pub fn check_layout(&self, export: &Export, expected: Words) -> Result<()> {
        ensure!(
            self.before_root == h::to_u32s(&h::empty()),
            "strict publication must start at E"
        );
        ensure!(
            self.after_root == expected,
            "publication root differs from policy"
        );
        let export = &mut super::export::Resolver::new(export);
        let mut expansions = HashMap::new();
        for sub in &self.subtrees {
            ensure!(
                matches!(sub.role.as_str(), "base" | "assumptions"),
                "unknown subtree role"
            );
            let root = fold(export, &sub.tree, &mut |_| {
                eyre::bail!("invalid subtree reference")
            })?;
            ensure!(
                h::to_u32s(&root) == sub.root && expansions.insert(sub.root, root).is_none(),
                "invalid subtree expansion"
            );
        }
        let mut used = HashSet::new();
        let mut subtree = |t: &Token| {
            let Token::Subtree(w) = t else {
                eyre::bail!("expected subtree reference")
            };
            used.insert(*w);
            expansions
                .get(w)
                .copied()
                .ok_or_else(|| eyre::eyre!("missing subtree expansion"))
        };
        ensure!(
            fold(export, &self.before, &mut subtree)? == h::empty(),
            "strict before layout"
        );
        let batches = self
            .batches
            .iter()
            .map(|batch| {
                ensure!(!batch.is_empty(), "empty publication batch");
                let leaves = batch
                    .iter()
                    .map(|e| e.leaf(export))
                    .collect::<Result<Vec<_>>>()?;
                Ok(h::leaf_tree(&leaves))
            })
            .collect::<Result<Vec<_>>>()?;
        let root = if let Some(after) = &self.after {
            ensure!(self.library_base.is_none(), "ambiguous after layout");
            let mut next = 0;
            let root = fold(export, after, &mut |t| {
                ensure!(
                    matches!(t, Token::Batch(i) if *i == next),
                    "invalid after batch reference"
                );
                let d = batches
                    .get(next)
                    .copied()
                    .ok_or_else(|| eyre::eyre!("missing batch"))?;
                next += 1;
                Ok(d)
            })?;
            ensure!(next == batches.len(), "unused batch");
            root
        } else {
            let lib = h::leaf_tree(&batches);
            if let Some(base) = &self.library_base {
                ensure!(!batches.is_empty(), "base with zero batches");
                let base = fold(export, base, &mut subtree)?;
                if base == h::empty() {
                    lib
                } else {
                    h::node(&base, &lib)
                }
            } else {
                lib
            }
        };
        ensure!(used.len() == expansions.len(), "unused subtree expansion");
        ensure!(h::to_u32s(&root) == expected, "strict after layout");
        Ok(())
    }
}

impl Verifier {
    pub fn verify_publication<'a>(
        &self,
        export: &Export,
        policy: &'a UserPolicy,
        opening: &Opening,
        proof: &[u8],
        publication: &Publication,
    ) -> Result<Verification<'a>> {
        ensure!(policy.before.is_empty(), "strict publication requires E");
        publication.check_layout(export, policy.root)?;
        self.verify(export, policy, opening, proof, None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn audit_every_leaf_including_batch_expansions() -> Result<()> {
        let export = Export::read(include_bytes!("../../../tests/lean/PhaseA.ndjson").as_slice())?;
        let ai = export.theorem(h::name_str(&h::name_anon(), "useAxiom")?)?;
        let set = h::axiom_set(&[])?;
        let e = h::to_u32s(&h::empty());
        let d = h::leaf(&h::core(&ai.address, &ai.info, &set));
        let entry = json!({"name":"useAxiom","address":h::to_u32s(&ai.address),"info":h::to_u32s(&ai.info),"axioms":[]});
        let mut manifest = json!({"before":["empty"], "before_root":e, "after_root":h::to_u32s(&d), "subtrees":[], "batches":[[entry]], "after":[{"batch":0}]});
        let audit = |m: &serde_json::Value| -> Result<()> {
            let p: Publication = serde_json::from_value(m.clone())?;
            p.check_layout(&export, p.after_root)
        };
        audit(&manifest)?;
        for (key, value, reason) in [
            (
                "after",
                json!([{"subtree":h::to_u32s(&d)}]),
                "invalid after batch",
            ),
            ("before", json!([{"batch":0}]), "expected subtree"),
            (
                "subtrees",
                json!([{"root":e,"role":"base","tree":["empty"]},{"root":e,"role":"base","tree":["empty"]}]),
                "invalid subtree expansion",
            ),
        ] {
            let mut bad = manifest.clone();
            bad[key] = value;
            assert!(audit(&bad).unwrap_err().to_string().contains(reason));
        }
        let j = h::judgment(4, 0, 0, &h::level_zero(), &h::level_zero())?;
        let mixed = h::node(&d, &h::leaf(&h::core(&j.address, &j.info, &set)));
        manifest["after_root"] = json!(h::to_u32s(&mixed));
        assert!(audit(&manifest).is_err());
        let fake = json!({"name":"useAxiom","address":h::to_u32s(&j.address),"info":h::to_u32s(&j.info),"axioms":[]});
        manifest["batches"][0]
            .as_array_mut()
            .unwrap()
            .push(fake.clone());
        assert!(audit(&manifest)
            .unwrap_err()
            .to_string()
            .contains("interface mismatch"));
        manifest["before"] = json!([{"entry": fake}]);
        manifest["before_root"] = json!(h::to_u32s(&h::leaf(&h::core(&j.address, &j.info, &set))));
        assert!(audit(&manifest)
            .unwrap_err()
            .to_string()
            .contains("start at E"));
        assert!(serde_json::from_value::<AcceptedNode>(json!({"judgment": fake})).is_err());
        Ok(())
    }
}
