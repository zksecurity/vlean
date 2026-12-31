//! Hide the claims that a claim rests on.
//!
//! The recursive circuit Z shows a step from the empty tree. What the claim assumes is proved from
//! the claims that state it, and the claim's own proof is appended. The result is one proof, with the
//! same length and the same public values but for the roots, whether there was a claim to hide or not.
use super::{in_scope, Request};
use crate::{attach::canonical_postorder, pipeline::publish, timing::Job};
use eyre::{ensure, OptionExt, Result};
use serde::{Deserialize, Serialize};
use std::{fs, io::Write, path::Path};
use vlean_hash as h;
use vlean_verify::{
    bundle::{AxiomSet, Entry, Node, Roots},
    release::{z, z0},
    wire::{Hex, PathStep},
};
use vlean_zk_rec::{
    vlean_ops::RearrangeTree,
    z_frame::ChildKind,
    zk_frame_builder::{
        prove_z, prove_z1, ChildProofInput, ZFrameKeys, ZOpWitness, DEFAULT_Z_REC_LOG_FINAL,
        DEFAULT_Z_REC_LOG_HEIGHTS,
    },
};

/// Leaves that one Rearrange can open besides an empty one. The circuit has 256 rows for a tree and
/// 4096 for the paths, of up to 32 levels.
const MAX_OPENED: usize = 64;
/// More than the measured peak of a step.
pub(super) const MEMORY_MIB: u64 = 28 << 10;

/// A part of a tree in postorder.
#[derive(Clone, Deserialize, Serialize)]
enum Item {
    Empty,
    Branch,
    Open { root: Hex, path: Vec<PathStep> },
}

/// How to get a proof. A number is the position of a given proof or of an earlier step.
#[derive(Deserialize, Serialize)]
enum Step {
    /// Take a given proof of the circuit Z.
    Take(usize),
    /// Lift a given proof of the circuit Z0.
    Lift(usize),
    /// Prove the same again, with the circuit Z.
    Again(usize),
    /// Put the trees of two proofs from the empty tree next to each other.
    Join(usize, usize),
    /// Append the second proof, which starts where the first one ends.
    Append(usize, usize),
    /// Build a tree of parts of the proof's tree.
    Rearrange(usize, Vec<Item>),
}

#[derive(Default)]
struct Plan<'a> {
    given: Vec<&'a [u8]>,
    /// With the roots that the proof connects.
    steps: Vec<(Step, [Hex; 2])>,
}

fn node(left: Hex, right: Hex) -> Hex {
    h::node(&left.digest(), &right.digest()).into()
}

/// The way from a leaf to the root of the canonical tree.
fn canonical_path(leaves: &[Hex], i: usize) -> Vec<PathStep> {
    if leaves.len() == 1 {
        return Vec::new();
    }
    let root = |leaves: &[Hex]| -> Hex {
        h::leaf_tree(&leaves.iter().map(|leaf| leaf.digest()).collect::<Vec<_>>()).into()
    };
    let (left, right) = leaves.split_at(h::largest_power_of_two_below(leaves.len()));
    let (mut path, step) = match i.checked_sub(left.len()) {
        None => (canonical_path(left, i), (0, root(right))),
        Some(i) => (canonical_path(right, i), (1, root(left))),
    };
    path.push(step);
    path
}

fn canonical_items(opened: &[(Hex, Vec<PathStep>)]) -> Vec<Item> {
    let item = |token: Option<usize>| {
        token.map_or(Item::Branch, |i| Item::Open {
            root: opened[i].0,
            path: opened[i].1.clone(),
        })
    };
    canonical_postorder(opened.len())
        .into_iter()
        .map(item)
        .collect()
}

impl<'a> Plan<'a> {
    /// A proof for `own` from the empty tree. The nodes in `earlier` are what it rests on, and only
    /// rest on earlier ones themselves.
    fn new(own: &'a Node, earlier: &'a [Node]) -> Result<Self> {
        let mut plan = Self::default();
        let mut closed = Vec::new();
        for node in earlier {
            closed.push((node, plan.close(node, &closed)?));
        }
        let last = plan.close(own, &closed)?;
        if own.assumptions().is_empty() {
            let roots = plan.steps[last].1;
            plan.push(Step::Again(last), roots);
        }
        Ok(plan)
    }

    fn push(&mut self, step: Step, roots: [Hex; 2]) -> usize {
        self.steps.push((step, roots));
        self.steps.len() - 1
    }

    /// Prove what a node states from the empty tree.
    fn close(&mut self, node: &'a Node, closed: &[(&Node, usize)]) -> Result<usize> {
        let given = self.given.len();
        let step = match node.release() {
            z0::NUMBER => Step::Lift(given),
            z::NUMBER => Step::Take(given),
            other => eyre::bail!("a claim with a proof of release {other} cannot be hidden"),
        };
        self.given.push(node.proof());
        let Roots { before, after } = node.roots();
        let own = self.push(step, [before, after]);
        if node.assumptions().is_empty() {
            return Ok(own);
        }
        let start = self.provide(node.assumptions(), closed)?;
        ensure!(
            self.steps[start].1 == [Hex::empty(), before],
            "the assumptions are not proved"
        );
        Ok(self.push(Step::Append(start, own), [Hex::empty(), after]))
    }

    /// Prove the tree of these assumptions, next to an empty one, from the nodes that state them.
    fn provide(&mut self, assumptions: &[Entry], closed: &[(&Node, usize)]) -> Result<usize> {
        let mut providers = Vec::new();
        let mut places = Vec::new();
        for entry in assumptions {
            let find = |(i, (node, _)): (usize, &(&Node, usize))| {
                Some((i, node.entries().position(|stated| stated == *entry)?))
            };
            let (provider, statement) = closed
                .iter()
                .enumerate()
                .find_map(find)
                .ok_or_eyre("an assumption is not stated")?;
            let known = providers.iter().position(|&other| other == provider);
            let provider = known.unwrap_or_else(|| {
                providers.push(provider);
                providers.len() - 1
            });
            places.push((provider, statement));
        }
        let steps: Vec<_> = providers.iter().map(|&i| closed[i].1).collect();
        let roots: Vec<_> = steps.iter().map(|&step| self.steps[step].1[1]).collect();
        let all = self.join(&steps)?;
        let opened: Vec<_> = assumptions
            .iter()
            .zip(places)
            .map(|(entry, (provider, statement))| {
                let node = closed[providers[provider]].0;
                let leaves: Vec<Hex> = node.entries().map(|entry| entry.leaf().into()).collect();
                let mut path = canonical_path(&leaves, statement);
                path.extend(canonical_path(&roots, provider));
                (entry.leaf().into(), path)
            })
            .collect();
        let (from, opened) = if opened.len() <= MAX_OPENED {
            (all, opened)
        } else {
            let tree = self.select(all, &opened)?;
            (tree, vec![(self.steps[tree].1[1], Vec::new())])
        };
        let mut items = vec![Item::Empty];
        items.extend(canonical_items(&opened));
        items.push(Item::Branch);
        self.rearrange(from, items)
    }

    /// Prove the canonical tree over what these steps prove.
    fn join(&mut self, steps: &[usize]) -> Result<usize> {
        if let [step] = steps {
            return Ok(*step);
        }
        let (left, right) = steps.split_at(h::largest_power_of_two_below(steps.len()));
        let (left, right) = (self.join(left)?, self.join(right)?);
        self.pair(left, right)
    }

    fn pair(&mut self, left: usize, right: usize) -> Result<usize> {
        let [[from, a], [other, b]] = [left, right].map(|step| self.steps[step].1);
        ensure!(
            [from, other] == [Hex::empty(); 2],
            "a proof starts at an assumption"
        );
        Ok(self.push(Step::Join(left, right), [from, node(a, b)]))
    }

    /// Prove the canonical tree over any number of opened leaves.
    fn select(&mut self, from: usize, opened: &[(Hex, Vec<PathStep>)]) -> Result<usize> {
        if opened.len() <= MAX_OPENED {
            return self.rearrange(from, canonical_items(opened));
        }
        let (left, right) = opened.split_at(h::largest_power_of_two_below(opened.len()));
        let (left, right) = (self.select(from, left)?, self.select(from, right)?);
        self.pair(left, right)
    }

    fn rearrange(&mut self, from: usize, items: Vec<Item>) -> Result<usize> {
        let [before, source] = self.steps[from].1;
        let mut stack = Vec::new();
        for item in &items {
            let root = match item {
                Item::Empty => Hex::empty(),
                Item::Branch => {
                    let right = stack.pop().ok_or_eyre("missing right item")?;
                    let left = stack.pop().ok_or_eyre("missing left item")?;
                    node(left, right)
                }
                Item::Open { root, path } => {
                    let end = path.iter().fold(*root, |at, &(side, sibling)| {
                        if side == 1 {
                            node(sibling, at)
                        } else {
                            node(at, sibling)
                        }
                    });
                    ensure!(end == source, "an opened leaf is in another tree");
                    *root
                }
            };
            stack.push(root);
        }
        let [after] = stack[..] else {
            eyre::bail!("the items are not one tree");
        };
        Ok(self.push(Step::Rearrange(from, items), [before, after]))
    }
}

/// `own` as one node that assumes nothing. Its proof hides everything about `earlier`, on which `own`
/// rests.
pub(super) fn hide(request: &Request<'_>, earlier: &[Node], own: &Node) -> Result<Node> {
    let plan = Plan::new(own, earlier)?;
    let names: Vec<_> = (0..plan.given.len())
        .map(|i| format!("given-{i}.proof"))
        .collect();
    let steps = serde_json::to_vec(&plan.steps)?;
    let mut files = vec![("steps.json", &steps[..])];
    for (name, proof) in names.iter().zip(&plan.given) {
        files.push((name, proof));
    }
    let result = format!("step-{}.proof", plan.steps.len() - 1);
    let proof = in_scope(request, "z", MEMORY_MIB, &files, &result)?;
    Node::new(z::NUMBER, z::CODEC, &[], own.statements(), &proof)
}

fn tree(items: &[Item]) -> Result<RearrangeTree> {
    let mut stack = Vec::new();
    for item in items {
        let tree = match item {
            Item::Empty => RearrangeTree::Empty,
            Item::Branch => {
                let right = stack.pop().ok_or_eyre("missing right item")?;
                let left = stack.pop().ok_or_eyre("missing left item")?;
                RearrangeTree::Branch(Box::new(left), Box::new(right))
            }
            Item::Open { root, path } => RearrangeTree::Open {
                leaf: root.digest(),
                path: path
                    .iter()
                    .map(|(side, sibling)| (sibling.digest(), *side == 1))
                    .collect(),
            },
        };
        stack.push(tree);
    }
    let tree = stack.pop().ok_or_eyre("no items")?;
    ensure!(stack.is_empty(), "the items are not one tree");
    Ok(tree)
}

pub(crate) fn worker(run: &Path, timings: &Job) -> Result<bool> {
    let steps = timings.measure("descriptor_read", || -> Result<Vec<(Step, [Hex; 2])>> {
        Ok(serde_json::from_slice(&fs::read(run.join("steps.json"))?)?)
    })?;
    let read = |name: String| {
        timings.measure("input_read", || {
            Ok::<_, eyre::Report>(fs::read(run.join(name))?)
        })
    };
    // There can be thousands of proofs, so only those in use are in memory.
    let proof = |i: usize| match steps[i].0 {
        Step::Take(file) => Ok((ChildKind::Z, read(format!("given-{file}.proof"))?)),
        Step::Lift(_) => Ok((ChildKind::Z1, read(format!("step-{i}.proof"))?)),
        _ => Ok::<_, eyre::Report>((ChildKind::Z, read(format!("step-{i}.proof"))?)),
    };
    let axioms = AxiomSet::ALL.addresses();
    let axioms = [0, 1, 2].map(|i: usize| axioms[i].digest());
    let z0_key = z0::key()?;
    let keys = timings.measure("keygen", || {
        ZFrameKeys::generate(
            z0_key,
            &axioms,
            &DEFAULT_Z_REC_LOG_HEIGHTS,
            DEFAULT_Z_REC_LOG_FINAL,
        )
    })?;
    for (i, (step, roots)) in steps.iter().enumerate() {
        let [before, after] = roots.map(|root| root.digest());
        let recurse = |first: usize, second: Option<usize>, op: ZOpWitness| {
            let children: Vec<_> = [Some(first), second]
                .into_iter()
                .flatten()
                .map(|i| Ok::<_, eyre::Report>((steps[i].1, proof(i)?)))
                .collect::<Result<_>>()?;
            let inputs: Vec<_> = children
                .iter()
                .map(|([before, after], (kind, bytes))| ChildProofInput {
                    kind: *kind,
                    before: before.digest(),
                    after: after.digest(),
                    proof_bytes: bytes,
                })
                .collect();
            timings.measure("prove", || prove_z(&keys, &inputs[0], inputs.get(1), &op))
        };
        let (proof, proved) = match step {
            Step::Take(_) => continue,
            Step::Lift(file) => {
                let proof = read(format!("given-{file}.proof"))?;
                timings.measure("prove", || prove_z1(&keys, z0_key, before, after, &proof))?
            }
            Step::Again(from) => recurse(*from, None, ZOpWitness::Identity)?,
            Step::Join(left, right) => recurse(*left, Some(*right), ZOpWitness::JoinEmpty)?,
            Step::Append(first, next) => recurse(*first, Some(*next), ZOpWitness::Replace)?,
            Step::Rearrange(from, items) => {
                recurse(*from, None, ZOpWitness::Rearrange(tree(items)?))?
            }
        };
        ensure!(
            proved == *[before, after].as_flattened(),
            "step {i} proves other roots"
        );
        timings.measure("output_write", || {
            publish(&run.join(format!("step-{i}.proof")), |w| {
                Ok(w.write_all(&proof)?)
            })
        })?;
        eprintln!(
            "{}",
            serde_json::json!({"event": "seal_progress", "steps_done": i + 1, "steps_total": steps.len()})
        );
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_verify::bundle::{Statement, MAX_ASSUMPTIONS};

    fn statements(names: std::ops::Range<usize>) -> Vec<Statement> {
        let statement = |n: usize| {
            let mut statement = super::super::tests::statement(&format!("t{n}"));
            statement.entry.axioms = AxiomSet::ALL;
            statement
        };
        names.map(statement).collect()
    }

    fn claim(
        release: u32,
        assumed: impl IntoIterator<Item = usize>,
        stated: std::ops::Range<usize>,
    ) -> Result<Node> {
        let entry = |n: usize| statements(n..n + 1)[0].entry;
        let mut assumed: Vec<_> = assumed.into_iter().map(entry).collect();
        assumed.sort_by_key(|entry| entry.address);
        Node::new(release, z::CODEC, &assumed, &statements(stated), b"proof")
    }

    /// The kinds of the steps, after checking that the last one proves what `own` states.
    fn steps(own: &Node, earlier: &[Node]) -> Result<Vec<&'static str>> {
        let plan = Plan::new(own, earlier)?;
        let (_, roots) = plan.steps.last().unwrap();
        assert_eq!(*roots, [Hex::empty(), own.roots().after]);
        let kind = |(step, _): &(Step, [Hex; 2])| match step {
            Step::Take(_) => "take",
            Step::Lift(_) => "lift",
            Step::Again(_) => "again",
            Step::Join(..) => "join",
            Step::Append(..) => "append",
            Step::Rearrange(_, items) => {
                // The circuit has room for this tree.
                assert!(items.len() <= 256, "{} items", items.len());
                tree(items).unwrap();
                "rearrange"
            }
        };
        Ok(plan.steps.iter().map(kind).collect())
    }

    #[test]
    fn a_claim_becomes_a_proof_from_the_empty_tree() -> Result<()> {
        let own = claim(z0::NUMBER, [], 0..3)?;
        assert_eq!(steps(&own, &[])?, ["lift", "again"]);

        // It rests on two of the five theorems of another one.
        let other = claim(z::NUMBER, [], 0..5)?;
        let own = claim(z0::NUMBER, [1, 4], 5..6)?;
        let expected = ["take", "lift", "rearrange", "append"];
        assert_eq!(steps(&own, &[other])?, expected);
        assert!(Plan::new(&own, &[]).is_err());

        // The other claims show what they rest on: 2 and 3 rest on 1, and 4 on both.
        let diamond = [
            claim(z0::NUMBER, [], 0..2)?,
            claim(z0::NUMBER, [1], 2..3)?,
            claim(z0::NUMBER, [1], 3..4)?,
        ];
        let own = claim(z0::NUMBER, [2, 3], 4..5)?;
        let expected = [
            "lift",
            "lift",
            "rearrange",
            "append",
            "lift",
            "rearrange",
            "append",
            "lift",
            "join",
            "rearrange",
            "append",
        ];
        assert_eq!(steps(&own, &diamond)?, expected);
        Ok(())
    }

    #[test]
    fn many_assumptions_are_opened_in_parts() -> Result<()> {
        let all = MAX_ASSUMPTIONS;
        let others = (0..all / 64)
            .map(|i| claim(z::NUMBER, [], 64 * i..64 * (i + 1)))
            .collect::<Result<Vec<_>>>()?;
        for n in [1, 63, 64, 65, 150, all] {
            let own = claim(z0::NUMBER, 0..n, all..all + 1)?;
            let used = &others[..n.div_ceil(64)];
            let steps = steps(&own, used)?;
            let parts = steps.iter().filter(|&&step| step == "rearrange").count();
            assert_eq!(parts > 1, n > MAX_OPENED, "{n}: {steps:?}");
        }
        Ok(())
    }

    #[test]
    fn a_proof_in_the_clear_is_not_hidden() -> Result<()> {
        let own = claim(0, [], 0..1)?;
        let error = Plan::new(&own, &[]).err().ok_or_eyre("release 0")?;
        assert!(error.to_string().contains("release 0"), "{error}");
        Ok(())
    }
}
