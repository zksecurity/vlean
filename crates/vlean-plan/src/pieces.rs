//! Refine a logical declaration insertion B -> A to a sequence of piece links
//! followed by a Rearrange with the same endpoints. Other logical insertions
//! therefore keep their original declaration paths.
use super::*;
use crate::cut::{Cost, Piece};
use std::collections::BTreeMap;
use vlean_refcheck::CheckedOpening;
#[derive(Debug, Serialize, Deserialize)]
pub struct Materialized {
    pub certificate: vlean_cert::Certificate,
    pub cost: Cost,
    pub logical_batch: usize,
    pub imports: Vec<Occurrence>,
    pub exports: Vec<Occurrence>,
}
#[derive(Debug, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum Occurrence {
    Declaration {
        slot: u64,
    },
    Judgment {
        opening: vlean_cert::Judgment,
        left: Words,
        right: Words,
        payload: [Words; 3],
    },
}
pub(crate) fn occurrences(
    ops: &[CheckedOpening],
    cores: &[vlean_refcheck::Core],
) -> Vec<Occurrence> {
    ops.iter()
        .zip(cores)
        .map(|(op, c)| match *op {
            CheckedOpening::Declaration { slot } => Occurrence::Declaration { slot },
            CheckedOpening::Judgment {
                opening,
                left_digest: left,
                right_digest: right,
            } => Occurrence::Judgment {
                opening,
                left,
                right,
                payload: [c.address, c.info, c.axioms],
            },
        })
        .collect()
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Item {
    Open { digest: Words, path: Vec<Step> },
    Branch,
}
#[derive(Debug, Serialize, Deserialize)]
pub struct Prune {
    pub items: Vec<Item>,
    pub path_rows: usize,
    pub padded_item_and_path_cells: usize,
}

/// Resolve a logical right-spine append against B's expanded tree.
fn retained(a: &Arena, root: usize, path: &[Step], append: bool) -> Result<Vec<usize>> {
    let mut i = root;
    let mut keep = vec![];
    for step in path.iter().rev() {
        let [l, r] = a.nodes[i]
            .children
            .ok_or_eyre("logical anchor outside before tree")?;
        ensure!(
            step.current_on_right && a.words(l) == step.sibling,
            "logical anchor path"
        );
        keep.push(l);
        i = r;
    }
    if append {
        keep.push(i);
    }
    Ok(keep)
}

pub(super) fn refine(mut p: Plan, mut groups: BTreeMap<usize, Vec<Piece>>) -> Result<Plan> {
    if groups.is_empty() {
        return Ok(p);
    }
    p.nodes.clear();
    let mut ends = vec![];
    let logical = std::mem::take(&mut p.batches);
    let mut prefix = Arena::default();
    let initial = prefix.before(&p.manifest)?;
    let mut declared = vec![];
    for (index, batch) in logical.into_iter().enumerate() {
        let before = if declared.is_empty() {
            initial
        } else {
            let lib = prefix.canonical(&declared);
            if prefix.nodes[initial].digest == h::empty() {
                lib
            } else {
                prefix.node(initial, lib)
            }
        };
        ensure!(prefix.words(before) == batch.before, "logical prefix");
        if let Some(pieces) = groups.remove(&batch.indices[0]) {
            ensure!(
                batch.indices.len() == 1,
                "piece admission shares logical batch"
            );
            let base = Manifest {
                before: prefix.tokens(before),
                after: None,
                library_base: None,
                subtrees: vec![],
                batches: vec![],
                before_root: batch.before,
                after_root: batch.before,
            };
            let mut chosen = vec![];
            for piece in pieces {
                let c = &piece.checked;
                let id = p.batches.len() + chosen.len();
                let entries = c
                    .export_openings
                    .iter()
                    .zip(&c.exports)
                    .map(|(o, c)| match o {
                        CheckedOpening::Declaration { .. } => p.manifest.batches[index][0].clone(),
                        // Used only by the transient tree builder. Typed records and the certified
                        // preimages below are the durable representation of judgment occurrences.
                        CheckedOpening::Judgment { .. } => Entry {
                            name: String::new(),
                            address: c.address,
                            info: c.info,
                            axioms: vec![],
                        },
                    })
                    .collect();
                chosen.push(Selected {
                    indices: batch.indices.clone(),
                    units: batch.units.clone(),
                    entries,
                    imports: c.imports.iter().map(select::core).collect(),
                    rows: piece.cost.rows,
                    estimate_mib: Budget::padded_mib(piece.cost.padded_cells),
                });
                p.pieces.insert(
                    id,
                    Materialized {
                        certificate: piece.certificate,
                        cost: piece.cost,
                        logical_batch: index,
                        imports: occurrences(&c.import_openings, &c.imports),
                        exports: occurrences(&c.export_openings, &c.exports),
                    },
                );
            }
            let mut segment = assemble(p.budget, Some(&base), vec![], vec![], chosen, vec![])?;
            let mut a = Arena::default();
            let mixed = a.read(&segment.manifest)?;
            let has_base = batch.before != h::to_u32s(&h::empty());
            let left = retained(&prefix, before, &batch.anchor_path, batch.append)?;
            let mut items = vec![];
            for id in left {
                let mut path = prefix.path(id, before)?;
                let sibling = a.nodes[mixed]
                    .children
                    .ok_or_eyre("missing mixed root children")?[1];
                path.push(Step {
                    sibling: a.words(sibling),
                    current_on_right: false,
                });
                items.push(Item::Open {
                    digest: prefix.words(id),
                    path,
                });
            }
            let last = a.entries[&p.manifest.batches[index][0].core()?];
            ensure!(
                has_base || items.is_empty(),
                "empty base retained during prune"
            );
            let branches = items.len();
            items.push(Item::Open {
                digest: a.words(last),
                path: a.path(last, mixed)?,
            });
            items.extend((0..branches).map(|_| Item::Branch));
            let path_rows = items
                .iter()
                .map(|x| match x {
                    Item::Open { path, .. } => path.len() + 1,
                    _ => 0,
                })
                .sum::<usize>();
            ensure!(
                items.len() <= 1 << 19 && path_rows <= 1 << 19,
                "prune exceeds item or path capacity"
            );
            let prune = Prune {
                padded_item_and_path_cells: 51 * items.len().next_power_of_two()
                    + 45 * path_rows.next_power_of_two(),
                items,
                path_rows,
            };
            prune.check(a.words(mixed), batch.after)?;
            let base_id = p.nodes.len();
            for n in &mut segment.nodes {
                if let Some(i) = &mut n.batch {
                    *i += p.batches.len();
                }
                for i in &mut n.children {
                    *i += base_id;
                }
            }
            p.nodes.extend(segment.nodes);
            p.batches.extend(segment.batches);
            let child = p.nodes.len() - 1;
            let end = join(&mut p.nodes, vec![child]);
            p.nodes[end].after = batch.after;
            p.prunes.insert(end, prune);
            ends.push(end);
        } else {
            ends.push(p.nodes.len());
            p.nodes.push(ProofNode {
                layer: 0,
                batch: Some(p.batches.len()),
                children: vec![],
                before: batch.before,
                after: batch.after,
            });
            p.batches.push(batch);
        }
        declared.push(prefix.batch(&p.manifest.batches[index])?);
    }
    if ends.len() > 1 {
        compose(&mut p.nodes, &ends);
    }
    ensure!(groups.is_empty(), "unscheduled split declaration");
    Ok(p)
}

fn fold(mut value: h::Digest, path: &[Step]) -> Result<h::Digest> {
    ensure!(path.len() <= 256, "circuit path exceeds 256 levels");
    for step in path {
        let sibling = tree::digest(step.sibling)?;
        value = if step.current_on_right {
            h::node(&sibling, &value)
        } else {
            h::node(&value, &sibling)
        };
    }
    Ok(value)
}

impl Batch {
    /// Authenticate the stored paths even when a resumed Link needs no new proof.
    pub fn check_paths(&self) -> Result<()> {
        let before = tree::digest(self.before)?;
        for i in &self.imports {
            ensure!(
                fold(h::leaf(&tree::digest(i.core)?), &i.path)? == before,
                "import opening does not reach before root"
            );
        }
        let leaves = self
            .export_payloads
            .iter()
            .map(|d| {
                Ok(h::leaf(&h::core(
                    &tree::digest(d[0])?,
                    &tree::digest(d[1])?,
                    &tree::digest(d[2])?,
                )))
            })
            .collect::<Result<Vec<_>>>()?;
        let x = h::leaf_tree(&leaves);
        ensure!(
            self.export_leaves
                .iter()
                .copied()
                .eq(leaves.iter().map(h::to_u32s))
                && h::to_u32s(&x) == self.export_tree,
            "batch export tree"
        );
        let anchor = tree::digest(self.anchor)?;
        ensure!(
            fold(anchor, &self.anchor_path)? == before,
            "anchor before root"
        );
        let replacement = if self.append { h::node(&anchor, &x) } else { x };
        ensure!(
            fold(replacement, &self.anchor_path)? == tree::digest(self.after)?,
            "anchor after root"
        );
        Ok(())
    }
}

impl Prune {
    pub(crate) fn check(&self, old: Words, new: Words) -> Result<()> {
        let mut stack = vec![];
        for item in &self.items {
            let d = match item {
                Item::Open { digest, path } => {
                    let d = tree::digest(*digest)?;
                    ensure!(fold(d, path)? == tree::digest(old)?, "prune opening");
                    d
                }
                Item::Branch => {
                    let r = stack.pop().ok_or_eyre("missing right subtree")?;
                    let l = stack.pop().ok_or_eyre("missing left subtree")?;
                    h::node(&l, &r)
                }
            };
            stack.push(d);
        }
        ensure!(stack.as_slice() == [tree::digest(new)?], "pruned tree root");
        Ok(())
    }
}
