//! Publication format and the accumulator tree used while placing batches.
use eyre::{ensure, OptionExt, Result};
use p3_field::PrimeField32;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use vlean_hash as h;
pub use vlean_verify::{Step, Words};
pub fn digest(x: Words) -> Result<h::Digest> {
    ensure!(
        x.iter().all(|&v| v < h::F::ORDER_U32),
        "noncanonical digest"
    );
    Ok(h::from_u32s(x))
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    pub name: String,
    pub address: Words,
    pub info: Words,
    pub axioms: Vec<Words>,
}
impl Entry {
    pub fn payload(&self) -> Result<[h::Digest; 3]> {
        ensure!(self.axioms.windows(2).all(|x| x[0] < x[1]), "axiom order");
        let set = h::axiom_set(
            &self
                .axioms
                .iter()
                .copied()
                .map(digest)
                .collect::<Result<Vec<_>>>()?,
        )?;
        Ok([digest(self.address)?, digest(self.info)?, set])
    }
    pub fn core(&self) -> Result<h::Digest> {
        let [address, info, axioms] = self.payload()?;
        Ok(h::core(&address, &info, &axioms))
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Token {
    Empty,
    Entry(Entry),
    Branch,
    Subtree(Words),
    /// The digest of a subtree of the base whose entries this run does not need. Only plans in a
    /// work directory have it.
    Pruned(Words),
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Subtree {
    pub root: Words,
    pub role: String,
    pub tree: Vec<Token>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AfterItem {
    Empty,
    Entry(Entry),
    Batch(usize),
    Branch,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub before: Vec<Token>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub after: Option<Vec<AfterItem>>,
    /// The base present in the after tree when a prior transition was composed at publication.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub library_base: Option<Vec<Token>>,
    pub subtrees: Vec<Subtree>,
    pub before_root: Words,
    pub batches: Vec<Vec<Entry>>,
    pub after_root: Words,
}
pub(crate) struct TreeNode {
    pub digest: h::Digest,
    pub children: Option<[usize; 2]>,
    pub(crate) parent: Option<(usize, usize)>,
    pub(crate) entry: Option<Entry>,
    /// A digest whose entries are not in the plan.
    pub(crate) pruned: bool,
}
#[derive(Default)]
pub(crate) struct Arena {
    pub nodes: Vec<TreeNode>,
    pub entries: HashMap<h::Digest, usize>,
}
impl Arena {
    fn add(&mut self, v: h::Digest, children: Option<[usize; 2]>, entry: Option<Entry>) -> usize {
        let id = self.nodes.len();
        self.nodes.push(TreeNode {
            digest: v,
            children,
            parent: None,
            entry,
            pruned: false,
        });
        id
    }
    fn pruned(&mut self, digest: h::Digest) -> usize {
        let id = self.add(digest, None, None);
        self.nodes[id].pruned = true;
        id
    }
    pub fn empty(&mut self) -> usize {
        self.add(h::empty(), None, None)
    }
    pub fn leaf(&mut self, e: &Entry) -> Result<usize> {
        let core = e.core()?;
        let id = self.add(h::leaf(&core), None, Some(e.clone()));
        self.entries.insert(core, id);
        Ok(id)
    }
    pub fn node(&mut self, l: usize, r: usize) -> usize {
        let id = self.add(
            h::node(&self.nodes[l].digest, &self.nodes[r].digest),
            Some([l, r]),
            None,
        );
        self.nodes[l].parent = Some((id, 0));
        self.nodes[r].parent = Some((id, 1));
        id
    }
    pub fn canonical(&mut self, ids: &[usize]) -> usize {
        match ids {
            [] => self.empty(),
            [id] => *id,
            _ => {
                let k = h::largest_power_of_two_below(ids.len());
                let l = self.canonical(&ids[..k]);
                let r = self.canonical(&ids[k..]);
                self.node(l, r)
            }
        }
    }
    pub fn batch(&mut self, entries: &[Entry]) -> Result<usize> {
        ensure!(!entries.is_empty(), "empty planner batch");
        let ids = entries
            .iter()
            .map(|e| self.leaf(e))
            .collect::<Result<Vec<_>>>()?;
        Ok(self.canonical(&ids))
    }
    pub fn path(&self, mut id: usize, root: usize) -> Result<Vec<Step>> {
        let mut path = vec![];
        while id != root {
            let (p, side) = self.nodes[id].parent.ok_or_eyre("entry outside tree")?;
            let sibling = self.nodes[p].children.unwrap()[1 - side];
            path.push(Step {
                sibling: self.words(sibling),
                current_on_right: side == 1,
            });
            id = p;
        }
        Ok(path)
    }
    pub fn words(&self, id: usize) -> Words {
        h::to_u32s(&self.nodes[id].digest)
    }
    pub fn tokens(&self, id: usize) -> Vec<Token> {
        let mut out = Vec::new();
        let mut work = vec![(id, false)];
        while let Some((i, visited)) = work.pop() {
            let n = &self.nodes[i];
            if let Some([l, r]) = n.children {
                if visited {
                    out.push(Token::Branch)
                } else {
                    work.extend([(i, true), (r, false), (l, false)])
                }
            } else if let Some(e) = &n.entry {
                out.push(Token::Entry(e.clone()))
            } else if n.pruned {
                out.push(Token::Pruned(self.words(i)))
            } else {
                out.push(Token::Empty)
            }
        }
        out
    }
    pub(crate) fn decode(&mut self, xs: &[Token], subtrees: &[Subtree]) -> Result<usize> {
        let mut stack = vec![];
        for x in xs {
            let id = match x {
                Token::Empty => self.empty(),
                Token::Entry(e) => self.leaf(e)?,
                Token::Pruned(w) => self.pruned(digest(*w)?),
                Token::Branch => {
                    let r = stack.pop().ok_or_eyre("before tree underflow")?;
                    let l = stack.pop().ok_or_eyre("before tree underflow")?;
                    self.node(l, r)
                }
                Token::Subtree(w) => {
                    let t = subtrees
                        .iter()
                        .find(|t| t.root == *w)
                        .ok_or_eyre("missing subtree expansion")?;
                    let i = self.decode(&t.tree, &[])?;
                    ensure!(self.words(i) == *w, "subtree root");
                    i
                }
            };
            stack.push(id)
        }
        ensure!(stack.len() == 1, "incomplete before tree");
        Ok(stack[0])
    }
    pub fn before(&mut self, m: &Manifest) -> Result<usize> {
        let referenced: HashSet<_> = m
            .before
            .iter()
            .chain(m.library_base.iter().flatten())
            .filter_map(|t| {
                if let Token::Subtree(w) = t {
                    Some(*w)
                } else {
                    None
                }
            })
            .collect();
        let mut available = HashSet::new();
        for t in &m.subtrees {
            ensure!(
                matches!(t.role.as_str(), "base" | "assumptions"),
                "unknown subtree role"
            );
            ensure!(available.insert(t.root), "duplicate subtree expansion");
        }
        ensure!(
            available == referenced,
            "missing or unused subtree expansion"
        );
        let i = self.decode(&m.before, &m.subtrees)?;
        ensure!(self.words(i) == m.before_root, "manifest before root");
        Ok(i)
    }
    fn composed(&mut self, m: &Manifest) -> Result<(usize, Vec<usize>)> {
        ensure!(m.library_base.is_none(), "two after shapes");
        let mut batches = vec![];
        let mut stack = vec![];
        for t in m.after.as_ref().ok_or_eyre("missing composed shape")? {
            let i = match t {
                AfterItem::Empty => self.empty(),
                AfterItem::Entry(e) => self.leaf(e)?,
                AfterItem::Batch(i) => {
                    ensure!(*i == batches.len(), "after batch order");
                    let b = self.batch(m.batches.get(*i).ok_or_eyre("after batch index")?)?;
                    batches.push(b);
                    b
                }
                AfterItem::Branch => {
                    let r = stack.pop().ok_or_eyre("after tree underflow")?;
                    let l = stack.pop().ok_or_eyre("after tree underflow")?;
                    self.node(l, r)
                }
            };
            stack.push(i)
        }
        ensure!(
            batches.len() == m.batches.len()
                && stack.len() == 1
                && self.words(stack[0]) == m.after_root,
            "manifest after tree"
        );
        Ok((stack[0], batches))
    }
    pub fn read(&mut self, m: &Manifest) -> Result<usize> {
        Ok(self.layout(m)?.0)
    }
    // Node indices for the publication root and the base retained under it.
    fn layout(&mut self, m: &Manifest) -> Result<(usize, usize)> {
        if m.after.is_some() {
            Arena::default().before(m)?;
            let (r, _) = self.composed(m)?;
            return Ok((r, r));
        }
        ensure!(
            !m.batches.is_empty() || m.library_base.is_none(),
            "library base on zero-batch plan"
        );
        let before = match &m.library_base {
            Some(ts) => {
                Arena::default().before(m)?;
                self.decode(ts, &m.subtrees)?
            }
            None => self.before(m)?,
        };
        let xs = m
            .batches
            .iter()
            .map(|b| self.batch(b))
            .collect::<Result<Vec<_>>>()?;
        let root = if xs.is_empty() {
            before
        } else {
            let lib = self.canonical(&xs);
            if self.nodes[before].digest == h::empty() {
                lib
            } else {
                self.node(before, lib)
            }
        };
        ensure!(self.words(root) == m.after_root, "manifest after root");
        Ok((root, before))
    }
}
impl Manifest {
    /// Nothing on top of the empty tree.
    pub(crate) fn empty() -> Self {
        let root = h::to_u32s(&h::empty());
        Self {
            before: vec![Token::Empty],
            before_root: root,
            after_root: root,
            after: None,
            library_base: None,
            batches: vec![],
            subtrees: vec![],
        }
    }
    /// Open a specified occurrence, including when other leaves carry the same core.
    pub fn batch_opening(&self, batch: usize, index: usize) -> Result<Vec<Step>> {
        let xs = self.batches.get(batch).ok_or_eyre("missing batch")?;
        ensure!(index < xs.len(), "entry position");
        let mut a = Arena::default();
        let descend = |a: &Arena, mut node: usize, mut i: usize, mut n: usize| -> usize {
            while n > 1 {
                let k = h::largest_power_of_two_below(n);
                let ch = a.nodes[node].children.unwrap();
                if i < k {
                    node = ch[0];
                    n = k
                } else {
                    node = ch[1];
                    i -= k;
                    n -= k
                }
            }
            node
        };
        let (r, b) = if self.after.is_some() {
            Arena::default().before(self)?;
            let (r, ids) = a.composed(self)?;
            (r, ids[batch])
        } else {
            let (r, base) = a.layout(self)?;
            let lib = if a.nodes[base].digest == h::empty() {
                r
            } else {
                a.nodes[r].children.ok_or_eyre("library subtree")?[1]
            };
            (r, descend(&a, lib, batch, self.batches.len()))
        };
        a.path(descend(&a, b, index, xs.len()), r)
    }
    /// Open the index-th base entry in left-to-right leaf order under the after root.
    pub fn base_opening(&self, index: usize) -> Result<Vec<Step>> {
        Ok(self.base_entry_opening(index)?.1)
    }
    pub fn base_entry_opening(&self, index: usize) -> Result<(Entry, Vec<Step>)> {
        ensure!(
            self.after.is_none(),
            "use a leaf position for an explicit after shape"
        );
        self.positional_opening(index, true)
    }
    /// Open a leaf by left-to-right position in the complete after tree.
    pub fn leaf_opening(&self, index: usize) -> Result<(Entry, Vec<Step>)> {
        self.positional_opening(index, false)
    }
    fn positional_opening(&self, index: usize, base_only: bool) -> Result<(Entry, Vec<Step>)> {
        let mut a = Arena::default();
        let (r, base) = a.layout(self)?;
        let mut stack = vec![if base_only { base } else { r }];
        let mut pos = 0;
        while let Some(i) = stack.pop() {
            let n = &a.nodes[i];
            if let Some([l, r]) = n.children {
                stack.extend([r, l]);
            } else if let Some(entry) = &n.entry {
                if pos == index {
                    return Ok((entry.clone(), a.path(i, r)?));
                }
                pos += 1;
            } else {
                ensure!(!n.pruned, "entry positions need the complete base");
            }
        }
        eyre::bail!("entry position")
    }
    /// Open any occurrence of the core. Use a positional opening to distinguish duplicates.
    pub fn opening(&self, core: Words) -> Result<Vec<Step>> {
        let mut a = Arena::default();
        let r = a.read(self)?;
        a.path(
            *a.entries.get(&digest(core)?).ok_or_eyre("missing core")?,
            r,
        )
    }
}
