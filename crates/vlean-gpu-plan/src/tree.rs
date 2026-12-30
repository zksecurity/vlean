//! The accumulator that starts empty or at an authenticated root and receives one canonical subtree per batch.
//!
//! After `n` batches the root is the canonical tree over the `n` subtrees. That tree is a list
//! of perfect trees of decreasing size, the peaks, joined from the right.
use crate::{Node, Step, Words};
use eyre::{ensure, OptionExt, Result};
use rustc_hash::FxHashMap;
use vlean_hash::{self as h, Digest};

/// The longest path the link circuit opens.
const PATH_LIMIT: usize = 256;

struct Peak {
    node: usize,
    // Zero denotes the immutable initial tree. It never merges with a
    // positive-size peak, so it remains the left child of the root.
    batches: usize,
}

#[derive(Default)]
pub struct Accumulator {
    digests: Vec<Digest>,
    /// Parent and side of a node inside its peak. `None` for a peak.
    parents: Vec<Option<(usize, usize)>>,
    children: Vec<Option<[usize; 2]>>,
    leaves: FxHashMap<Words, usize>,
    peaks: Vec<Peak>,
}

/// Where a batch was placed.
pub struct Placement {
    pub before: Digest,
    pub after: Digest,
    pub anchor: Digest,
    pub anchor_path: Vec<Step>,
    pub append: bool,
}

fn fold(leaf: Digest, path: &[Step]) -> Digest {
    path.iter().fold(leaf, |x, step| {
        let sibling = h::from_u32s(step.sibling);
        if step.current_on_right {
            h::node(&sibling, &x)
        } else {
            h::node(&x, &sibling)
        }
    })
}

impl Accumulator {
    /// Treat a previously published tree as one immutable subtree. The
    /// extension only needs its root when reconstructing the new layout.
    pub fn from_root(root: Digest) -> Self {
        let mut tree = Self::default();
        let node = tree.push(root, None);
        tree.peaks.push(Peak { node, batches: 0 });
        tree
    }

    /// Retain the exact (possibly noncanonical) shape of a complete publication
    /// so that its leaves have openings against the original root.
    pub fn initial(path: &std::path::Path) -> Result<(Self, u64)> {
        use vlean_verify::wire::{Document, Hex, Kind};
        let doc = Document::load(path)?;
        ensure!(
            doc.kind == Kind::Publication
                && doc.before == Hex::empty()
                && doc.after != Hex::empty(),
            "expected a nonempty publication proved from the empty tree"
        );
        vlean_verify::Verifier::local()?.authenticate(&doc)?;
        Self::from_document(&doc)
    }

    /// The tree of a publication without a base and the depth of its deepest leaf.
    pub fn from_document(doc: &vlean_verify::wire::Document) -> Result<(Self, u64)> {
        use vlean_verify::wire::Record;
        let mut tree = Self::default();
        let mut stack = Vec::new();
        let mut sets = Vec::new();
        for record in doc.records() {
            match record {
                Record::Header { .. } | Record::Proof { .. } => (),
                Record::Set { axioms, .. } => sets.push(h::axiom_set(
                    &axioms.iter().map(|x| x.digest()).collect::<Vec<_>>(),
                )?),
                Record::Leaf {
                    address, info, set, ..
                } => {
                    let core = h::core(&address.digest(), &info.digest(), &sets[*set]);
                    let id = tree.push(h::leaf(&core), None);
                    tree.leaves.entry(h::to_u32s(&core)).or_insert(id);
                    stack.push((id, 0u64));
                }
                Record::Empty {} => stack.push((tree.push(h::empty(), None), 0)),
                Record::Node {} => {
                    let (right, r) = stack.pop().ok_or_eyre("missing right subtree")?;
                    let (left, l) = stack.pop().ok_or_eyre("missing left subtree")?;
                    stack.push((tree.branch(left, right), l.max(r) + 1));
                }
                _ => eyre::bail!("initial publication must contain the entire tree"),
            }
        }
        let (node, depth) = stack.pop().ok_or_eyre("empty initial publication")?;
        ensure!(
            stack.is_empty() && tree.digests[node] == doc.after.digest(),
            "wrong initial root"
        );
        tree.peaks.push(Peak { node, batches: 0 });
        Ok((tree, depth))
    }

    pub fn contains(&self, core: &Words) -> bool {
        self.leaves.contains_key(core)
    }

    fn push(&mut self, digest: Digest, children: Option<[usize; 2]>) -> usize {
        let id = self.digests.len();
        self.digests.push(digest);
        self.parents.push(None);
        self.children.push(children);
        for (side, child) in children.into_iter().flatten().enumerate() {
            self.parents[child] = Some((id, side));
        }
        id
    }

    fn branch(&mut self, left: usize, right: usize) -> usize {
        let digest = h::node(&self.digests[left], &self.digests[right]);
        self.push(digest, Some([left, right]))
    }

    fn canonical(&mut self, ids: &[usize]) -> usize {
        if let [id] = ids {
            return *id;
        }
        let (left, right) = ids.split_at(h::largest_power_of_two_below(ids.len()));
        let (left, right) = (self.canonical(left), self.canonical(right));
        self.branch(left, right)
    }

    /// The canonical tree over a list of peaks.
    fn joined(&self, peaks: &[Peak]) -> Digest {
        let Some((last, rest)) = peaks.split_last() else {
            return h::empty();
        };
        rest.iter().rev().fold(self.digests[last.node], |x, peak| {
            h::node(&self.digests[peak.node], &x)
        })
    }

    pub fn root(&self) -> Digest {
        self.joined(&self.peaks)
    }

    fn step(sibling: &Digest, current_on_right: bool) -> Step {
        Step {
            sibling: h::to_u32s(sibling),
            current_on_right,
        }
    }

    fn peak_path(&self, peak: usize) -> Vec<Step> {
        let mut path = Vec::new();
        if peak + 1 < self.peaks.len() {
            path.push(Self::step(&self.joined(&self.peaks[peak + 1..]), false));
        }
        path.extend(
            self.peaks[..peak]
                .iter()
                .rev()
                .map(|p| Self::step(&self.digests[p.node], true)),
        );
        path
    }

    /// Open a published core under the current root.
    pub fn open(&self, core: Words) -> Result<Vec<Step>> {
        let leaf = *self
            .leaves
            .get(&core)
            .ok_or_eyre("import is not published by an earlier batch")?;
        let mut at = leaf;
        let mut path = Vec::new();
        while let Some((parent, side)) = self.parents[at] {
            let sibling = self.children[parent].expect("parent has children")[1 - side];
            path.push(Self::step(&self.digests[sibling], side == 1));
            at = parent;
        }
        let peak = self
            .peaks
            .iter()
            .position(|p| p.node == at)
            .ok_or_eyre("leaf outside the accumulator")?;
        path.extend(self.peak_path(peak));
        ensure!(
            path.len() <= PATH_LIMIT,
            "import path exceeds circuit limit"
        );
        ensure!(
            fold(self.digests[leaf], &path) == self.root(),
            "import path does not open the accumulator"
        );
        Ok(path)
    }

    /// Append one batch of cores, in export order.
    pub fn append(&mut self, cores: &[Digest]) -> Result<Placement> {
        ensure!(!cores.is_empty(), "empty batch");
        let before = self.root();
        let anchor = self
            .peaks
            .last()
            .map_or(before, |peak| self.digests[peak.node]);
        let anchor_path = match self.peaks.len() {
            0 => Vec::new(),
            n => self.peak_path(n - 1),
        };
        let append = !self.peaks.is_empty();
        let mut ids = Vec::with_capacity(cores.len());
        for core in cores {
            let id = self.push(h::leaf(core), None);
            ensure!(
                self.leaves.insert(h::to_u32s(core), id).is_none(),
                "declaration published twice"
            );
            ids.push(id);
        }
        let mut peak = Peak {
            node: self.canonical(&ids),
            batches: 1,
        };
        let subtree = self.digests[peak.node];
        while self
            .peaks
            .last()
            .is_some_and(|last| last.batches == peak.batches)
        {
            let left = self.peaks.pop().expect("checked above");
            peak = Peak {
                node: self.branch(left.node, peak.node),
                batches: 2 * peak.batches,
            };
        }
        self.peaks.push(peak);
        let after = self.root();
        let placed = if append {
            h::node(&anchor, &subtree)
        } else {
            subtree
        };
        ensure!(
            fold(anchor, &anchor_path) == before && fold(placed, &anchor_path) == after,
            "batch placement does not open the accumulator"
        );
        Ok(Placement {
            before,
            after,
            anchor,
            anchor_path,
            append,
        })
    }
}

/// The links of `roots` and the joins that compose them, in dependency order.
pub fn proof_tree(roots: &[(Words, Words)]) -> Vec<Node> {
    fn join(nodes: &mut Vec<Node>, children: Vec<usize>) -> usize {
        let (first, last) = (&nodes[children[0]], &nodes[children[children.len() - 1]]);
        nodes.push(Node {
            layer: (first.layer + 1).min(2),
            batch: None,
            before: first.before,
            after: last.after,
            children,
        });
        nodes.len() - 1
    }
    fn compose(nodes: &mut Vec<Node>, range: std::ops::Range<usize>) -> usize {
        if range.len() == 1 {
            return range.start;
        }
        let middle = range.start + h::largest_power_of_two_below(range.len());
        let mut left = compose(nodes, range.start..middle);
        let mut right = compose(nodes, middle..range.end);
        while nodes[left].layer < nodes[right].layer {
            left = join(nodes, vec![left]);
        }
        while nodes[right].layer < nodes[left].layer {
            right = join(nodes, vec![right]);
        }
        join(nodes, vec![left, right])
    }
    let mut nodes: Vec<_> = roots
        .iter()
        .enumerate()
        .map(|(i, &(before, after))| Node {
            layer: 0,
            batch: Some(i),
            children: Vec::new(),
            before,
            after,
        })
        .collect();
    match roots.len() {
        0 => {}
        1 => {
            join(&mut nodes, vec![0]);
        }
        n => {
            compose(&mut nodes, 0..n);
        }
    }
    nodes
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cores(batch: u32, count: u32) -> Vec<Digest> {
        (0..count)
            .map(|i| h::from_u32s([batch + 1, i, 0, 0, 0, 0, 0, 7]))
            .collect()
    }

    #[test]
    fn base_stays_left_of_the_canonical_extension() -> Result<()> {
        let base = h::leaf(&cores(42, 1)[0]);
        let mut tree = Accumulator::from_root(base);
        let mut subtrees = vec![];
        for i in 0..15 {
            let entries = cores(i, 2);
            let placement = tree.append(&entries)?;
            assert!(placement.append);
            subtrees.push(h::leaf_tree(
                &entries.iter().map(h::leaf).collect::<Vec<_>>(),
            ));
            let right = h::canonical_tree(&subtrees, &h::node, h::empty());
            assert_eq!(tree.root(), h::node(&base, &right));
            tree.open(h::to_u32s(&entries[0]))?;
        }
        Ok(())
    }

    #[test]
    fn every_prefix_is_canonical_and_opens_every_leaf() -> Result<()> {
        let mut tree = Accumulator::default();
        assert_eq!(tree.root(), h::empty());
        let mut subtrees = Vec::new();
        let mut published = Vec::new();
        for i in 0..20 {
            let batch = cores(i, i % 6 + 1);
            let placement = tree.append(&batch)?;
            assert_eq!(placement.append, i != 0);
            let leaves: Vec<_> = batch.iter().map(h::leaf).collect();
            subtrees.push(h::leaf_tree(&leaves));
            assert_eq!(
                placement.after,
                h::canonical_tree(&subtrees, &h::node, h::empty())
            );
            published.extend(batch);
            // `open` folds each path to the root.
            for core in &published {
                tree.open(h::to_u32s(core))?;
            }
        }
        assert!(tree.open([5; 8]).is_err());
        assert!(tree.append(&cores(3, 1)).is_err());
        assert!(tree.append(&[]).is_err());
        Ok(())
    }

    #[test]
    fn proof_trees_join_equal_layers_and_use_each_node_once() {
        for n in 1..40u32 {
            let word = |i| [i; 8];
            let roots: Vec<_> = (0..n).map(|i| (word(i), word(i + 1))).collect();
            let nodes = proof_tree(&roots);
            let mut used = vec![0; nodes.len()];
            for (i, node) in nodes.iter().enumerate() {
                assert_eq!(node.batch, (i < n as usize).then_some(i));
                for &c in &node.children {
                    assert!(c < i);
                    used[c] += 1;
                    assert_eq!(node.layer, (nodes[c].layer + 1).min(2));
                    assert_eq!(nodes[c].layer, nodes[node.children[0]].layer);
                }
                if let [a, b] = node.children[..] {
                    assert_eq!(nodes[a].after, nodes[b].before);
                }
            }
            let last = used.pop().unwrap();
            assert!(last == 0 && used.iter().all(|&u| u == 1));
            let root = nodes.last().unwrap();
            assert!(root.layer > 0 && root.before == word(0) && root.after == word(n));
        }
    }
}
