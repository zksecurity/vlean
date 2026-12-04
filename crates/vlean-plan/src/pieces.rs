//! Refine a logical declaration insertion B -> A to a sequence of piece links
//! followed by a Rearrange with the same endpoints. Other logical insertions
//! therefore keep their original declaration paths.
use super::*;
use crate::cut::{Cost, Piece};
use std::collections::BTreeMap;
use vlean_refcheck::CheckedOpening;
#[derive(Debug, Serialize, Deserialize)]
pub struct Materialized {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub certificate: Option<vlean_cert::Certificate>,
    #[serde(skip)]
    pub(crate) archive: Option<String>,
    pub cost: Cost,
    pub logical_batch: usize,
    pub imports: Vec<Occurrence>,
    pub exports: Vec<Occurrence>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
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
#[derive(Clone, Debug, Serialize, Deserialize)]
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

impl Prune {
    fn new(items: Vec<Item>) -> Self {
        // Stock Join main widths (ItemRow and PathRow). Neither table pads
        // a singleton to height two. proving_ctx checks the complete trace.
        let path_rows = items
            .iter()
            .map(|item| match item {
                Item::Open { path, .. } => path.len() + 1,
                Item::Branch => 0,
            })
            .sum::<usize>();
        Self {
            padded_item_and_path_cells: 51 * items.len().next_power_of_two()
                + 45 * path_rows.next_power_of_two(),
            path_rows,
            items,
        }
    }
    fn fits(&self, rows: usize) -> bool {
        self.items.len().next_power_of_two() <= rows && self.path_rows.next_power_of_two() <= rows
    }
}

fn node_words(l: Words, r: Words) -> Result<Words> {
    Ok(h::to_u32s(&h::node(&tree::digest(l)?, &tree::digest(r)?)))
}

/// Extract the declaration and rebuild the logical append bottom-up. In a
/// staged job the left child keeps the original base, so a later stage can
/// still authenticate every remaining left sibling.
fn pruning_jobs(
    base: Words,
    mixed: Words,
    right: Words,
    left: Vec<Item>,
    end: Item,
    rows: usize,
) -> Result<Vec<(Words, Prune)>> {
    let Item::Open {
        digest: declaration,
        ..
    } = end
    else {
        unreachable!()
    };
    let mut after = declaration;
    for item in left.iter().rev() {
        let Item::Open { digest, .. } = item else {
            unreachable!()
        };
        after = node_words(*digest, after)?;
    }
    let build = |mut opens: Vec<Item>| {
        let joins = opens.len() - 1;
        opens.extend((0..joins).map(|_| Item::Branch));
        Prune::new(opens)
    };
    let direct = build(left.iter().cloned().chain([end.clone()]).collect());
    if direct.fits(rows) {
        direct.check(mixed, after)?;
        return Ok(vec![(after, direct)]);
    }
    ensure!(
        !left.is_empty(),
        "indivisible prune needs {} path rows, {} padded item/path cells (row limit {rows})",
        direct.path_rows,
        direct.padded_item_and_path_cells
    );
    let base_item = |right| Item::Open {
        digest: base,
        path: vec![Step {
            sibling: right,
            current_on_right: false,
        }],
    };
    let first = build(vec![base_item(right), end]);
    let mut root = node_words(base, declaration)?;
    ensure!(first.fits(rows), "indivisible prune opening needs {} path rows, {} padded item/path cells (row limit {rows})", first.path_rows,first.padded_item_and_path_cells);
    first.check(mixed, root)?;
    let mut jobs = vec![(root, first)];
    let mut suffix = declaration;
    for (i, item) in left.into_iter().enumerate().rev() {
        let Item::Open { digest, mut path } = item else {
            unreachable!()
        };
        path.last_mut()
            .ok_or_eyre("missing base path step")?
            .sibling = suffix;
        let mut opens = vec![];
        if i > 0 {
            opens.push(base_item(suffix));
        }
        opens.push(Item::Open { digest, path });
        opens.push(Item::Open {
            digest: suffix,
            path: vec![Step {
                sibling: base,
                current_on_right: true,
            }],
        });
        let stage = build(opens);
        ensure!(stage.fits(rows), "indivisible prune stage needs {} path rows, {} padded item/path cells (row limit {rows})",stage.path_rows,stage.padded_item_and_path_cells);
        suffix = node_words(digest, suffix)?;
        let next = if i > 0 {
            node_words(base, suffix)?
        } else {
            suffix
        };
        stage.check(root, next)?;
        jobs.push((next, stage));
        root = next;
    }
    ensure!(root == after, "staged prune changed declaration layout");
    Ok(jobs)
}

pub(super) struct CheckedPiece {
    pub certificate: Option<vlean_cert::Certificate>,
    pub archive: Option<String>,
    pub checked: vlean_refcheck::CheckedBatch,
    pub cost: Cost,
}

impl From<Piece> for CheckedPiece {
    fn from(piece: Piece) -> Self {
        Self {
            certificate: Some(piece.certificate),
            archive: None,
            checked: piece.checked,
            cost: piece.cost,
        }
    }
}

pub(super) fn refine_checked(
    mut p: Plan,
    mut groups: BTreeMap<usize, Vec<CheckedPiece>>,
    prune_rows: usize,
) -> Result<Plan> {
    ensure!(
        (1..=1 << 19).contains(&prune_rows),
        "prune row limit must fit the internal preset"
    );
    if groups.is_empty() {
        return Ok(p);
    }
    p.nodes.clear();
    let logical = std::mem::take(&mut p.batches);
    let mut refinement = Refinement::new(&p.manifest, prune_rows)?;
    for (index, batch) in logical.into_iter().enumerate() {
        let pieces = groups.remove(&batch.indices[0]);
        refinement.push(&mut p, index, batch, pieces)?;
    }
    ensure!(groups.is_empty(), "unscheduled split declaration");
    refinement.finish(&mut p);
    Ok(p)
}

pub(super) struct Refinement {
    prefix: Arena,
    initial: usize,
    declared: Vec<usize>,
    ends: Vec<usize>,
    prune_rows: usize,
}

impl Refinement {
    pub(super) fn new(manifest: &Manifest, prune_rows: usize) -> Result<Self> {
        ensure!(
            (1..=1 << 19).contains(&prune_rows),
            "prune row limit must fit the internal preset"
        );
        let mut prefix = Arena::default();
        let initial = prefix.before(manifest)?;
        Ok(Self {
            prefix,
            initial,
            declared: Vec::new(),
            ends: Vec::new(),
            prune_rows,
        })
    }

    pub(super) fn push(
        &mut self,
        p: &mut Plan,
        index: usize,
        batch: Batch,
        pieces: Option<Vec<CheckedPiece>>,
    ) -> Result<()> {
        let prefix = &mut self.prefix;
        let declared = &mut self.declared;
        let initial = self.initial;
        let prune_rows = self.prune_rows;
        let before = if declared.is_empty() {
            initial
        } else {
            let lib = prefix.canonical(declared);
            if prefix.nodes[initial].digest == h::empty() {
                lib
            } else {
                prefix.node(initial, lib)
            }
        };
        ensure!(prefix.words(before) == batch.before, "logical prefix");
        if let Some(pieces) = pieces {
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
            for CheckedPiece {
                certificate,
                archive,
                checked: c,
                cost,
            } in pieces
            {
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
                    rows: cost.rows,
                    estimate_mib: Budget::padded_mib(cost.padded_cells),
                    kernel_shape: cost.shape(),
                    extended_recording: false,
                });
                p.pieces.insert(
                    id,
                    Materialized {
                        certificate,
                        archive,
                        cost,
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
            let left = retained(prefix, before, &batch.anchor_path, batch.append)?;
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
            let last = *a
                .entries
                .get(&p.manifest.batches[index][0].core()?)
                .ok_or_eyre("missing declaration in mixed root")?;
            ensure!(
                has_base || items.is_empty(),
                "empty base retained during prune"
            );
            let right = a.nodes[mixed]
                .children
                .map(|children| a.words(children[1]))
                .unwrap_or_else(|| a.words(mixed));
            let jobs = pruning_jobs(
                batch.before,
                a.words(mixed),
                right,
                items,
                Item::Open {
                    digest: a.words(last),
                    path: a.path(last, mixed)?,
                },
                prune_rows,
            )?;
            ensure!(
                jobs.last().map(|j| j.0) == Some(batch.after),
                "prune logical root"
            );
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
            let mut end = p.nodes.len() - 1;
            for (after, prune) in jobs {
                end = join(&mut p.nodes, vec![end]);
                p.nodes[end].after = after;
                p.prunes.insert(end, prune);
            }
            self.ends.push(end);
        } else {
            self.ends.push(p.nodes.len());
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
        Ok(())
    }

    pub(super) fn finish(self, p: &mut Plan) {
        if self.ends.len() > 1 {
            compose(&mut p.nodes, &self.ends);
        } else if let [end] = self.ends.as_slice() {
            if p.nodes[*end].layer == 0 {
                join(&mut p.nodes, self.ends);
            }
        }
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_a_prune_at_the_padded_path_budget() -> Result<()> {
        let tips: Vec<_> = (1..=8).map(|i| [i; 8]).collect();
        let mut suffixes = tips.clone();
        for i in (0..tips.len() - 1).rev() {
            suffixes[i] = node_words(tips[i], suffixes[i + 1])?;
        }
        let base = suffixes[0];
        let declaration = [42; 8];
        let mixed = node_words(base, declaration)?;
        let mut left = Vec::new();
        for (i, &digest) in tips.iter().enumerate() {
            let mut path = Vec::new();
            if let Some(&sibling) = suffixes.get(i + 1) {
                path.push(Step {
                    sibling,
                    current_on_right: false,
                });
            }
            for &sibling in tips[..i].iter().rev() {
                path.push(Step {
                    sibling,
                    current_on_right: true,
                });
            }
            path.push(Step {
                sibling: declaration,
                current_on_right: false,
            });
            left.push(Item::Open { digest, path });
        }
        let end = Item::Open {
            digest: declaration,
            path: vec![Step {
                sibling: base,
                current_on_right: true,
            }],
        };
        let direct = pruning_jobs(base, mixed, declaration, left.clone(), end.clone(), 128)?;
        let staged = pruning_jobs(base, mixed, declaration, left, end, 16)?;
        assert_eq!(direct.len(), 1);
        assert!(staged.len() > 1);
        assert_eq!(direct[0].0, staged.last().unwrap().0);
        let mut old = mixed;
        for (new, job) in staged {
            assert!(job.fits(16));
            job.check(old, new)?;
            old = new;
        }
        Ok(())
    }
}
