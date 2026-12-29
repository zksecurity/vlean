//! The libraries a run builds on. A run mentions few of their entries, so it keeps those and
//! replaces every other subtree by its digest. An index of each file finds them.
//!
//! Only the producer uses this. Verification reads every entry of an initial tree from its files.
use crate::{Entry, Manifest, Token, Words};
use eyre::{ensure, OptionExt, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use std::{
    collections::HashSet,
    fs,
    io::Cursor,
    path::{Path, PathBuf},
};
use vlean_hash as h;
use vlean_verify::{
    wire::{self, declaration_name, Document, Hex, Kind, Record},
    Verifier,
};

const VERSION: u32 = 1;
/// Smaller files are indexed again on each use.
const CACHED_FROM: usize = 16 << 20;

/// Where the tree of a publication or list is in its file.
#[derive(Serialize, Deserialize)]
struct Index {
    version: u32,
    kind: Kind,
    before: Words,
    after: Words,
    /// The tree in postorder: digest and number of nodes in the subtree.
    nodes: Vec<(Words, u32)>,
    base: Option<u32>,
    /// In postorder: name digest, node and offset of the record.
    leaves: Vec<(Words, u32, u64)>,
    /// The offset of each set.
    sets: Vec<u64>,
    proof: Option<u64>,
}

impl Index {
    /// Read and check the whole file.
    fn build(bytes: &[u8]) -> Result<Self> {
        let doc = Document::read_layout(Cursor::new(bytes))?;
        let mut offsets = vec![0];
        offsets.extend(
            (0..bytes.len())
                .filter(|&i| bytes[i] == b'\n')
                .map(|i| i as u64 + 1),
        );
        let mut index = Self {
            version: VERSION,
            kind: doc.kind,
            before: words(doc.before),
            after: words(doc.after),
            nodes: vec![],
            base: None,
            leaves: vec![],
            sets: vec![],
            proof: None,
        };
        // The nodes of the trees on the stack are consecutive. A list can leave several.
        let mut stack = Vec::new();
        for (record, &offset) in doc.records().iter().zip(&offsets) {
            let next = index.nodes.len() as u32;
            match record {
                Record::Set { .. } => {
                    index.sets.push(offset);
                    continue;
                }
                Record::Proof { .. } => {
                    index.proof = Some(offset);
                    continue;
                }
                Record::Leaf {
                    address,
                    info,
                    decl,
                    set,
                    ..
                } => {
                    let axioms: Vec<_> = doc.axioms(*set).iter().map(|a| a.digest()).collect();
                    let set = h::axiom_set(&axioms)?;
                    let leaf = h::leaf(&h::core(&address.digest(), &info.digest(), &set));
                    let name = h::to_u32s(&declaration_name(decl));
                    index.nodes.push((h::to_u32s(&leaf), 1));
                    index.leaves.push((name, next, offset));
                }
                Record::Empty {} => index.nodes.push((h::to_u32s(&h::empty()), 1)),
                Record::Base { root } => {
                    index.base = Some(next);
                    index.nodes.push((words(*root), 1));
                }
                Record::Node {} => {
                    let right = stack.pop().ok_or_eyre("node underflow")?;
                    let left = stack.pop().ok_or_eyre("node underflow")?;
                    index.branch(left, right);
                }
                Record::Header { .. } => continue,
                Record::Opening { .. } => eyre::bail!("expected a publication or list"),
            }
            stack.push(index.nodes.len() as u32 - 1);
        }
        if stack.len() > 1 {
            index.join(&stack);
        }
        ensure!(
            index.nodes.last().is_some_and(|n| n.0 == index.after),
            "indexed root differs from the header"
        );
        Ok(index)
    }

    fn branch(&mut self, left: u32, right: u32) {
        let (l, r) = (self.nodes[left as usize], self.nodes[right as usize]);
        let digest = h::node(&h::from_u32s(l.0), &h::from_u32s(r.0));
        self.nodes.push((h::to_u32s(&digest), 1 + l.1 + r.1));
    }

    /// Put the canonical tree over the trees that end at `roots` in postorder.
    fn join(&mut self, roots: &[u32]) {
        let nodes = std::mem::take(&mut self.nodes);
        let leaves = std::mem::take(&mut self.leaves);
        let base = self.base.take();
        self.place(roots, &nodes, &leaves, base);
    }
    fn place(
        &mut self,
        roots: &[u32],
        nodes: &[(Words, u32)],
        leaves: &[(Words, u32, u64)],
        base: Option<u32>,
    ) -> u32 {
        if let &[root] = roots {
            let size = nodes[root as usize].1;
            let (from, to) = (root + 1 - size, self.nodes.len() as u32);
            let inside = |node: u32| (from..=root).contains(&node);
            self.base = self
                .base
                .or(base.filter(|&b| inside(b)).map(|b| b - from + to));
            let first = leaves.partition_point(|l| l.1 < from);
            self.leaves.extend(
                leaves[first..]
                    .iter()
                    .take_while(|l| inside(l.1))
                    .map(|&(name, node, offset)| (name, node - from + to, offset)),
            );
            self.nodes
                .extend_from_slice(&nodes[from as usize..=root as usize]);
        } else {
            let (l, r) = roots.split_at(h::largest_power_of_two_below(roots.len()));
            let l = self.place(l, nodes, leaves, base);
            let r = self.place(r, nodes, leaves, base);
            self.branch(l, r);
        }
        self.nodes.len() as u32 - 1
    }

    fn usable(&self) -> bool {
        self.version == VERSION && self.nodes.last().is_some_and(|n| n.0 == self.after)
    }

    /// The tree with the entries whose name is wanted. `below` is that of the base.
    fn prune(
        &self,
        bytes: &[u8],
        below: Vec<Token>,
        wanted: &HashSet<Words>,
    ) -> Result<Vec<Token>> {
        let kept: Vec<_> = self
            .leaves
            .iter()
            .filter(|leaf| wanted.contains(&leaf.0))
            .collect();
        let mut below = Some(below);
        let mut out = Vec::new();
        let mut stack = vec![(self.nodes.len() as u32 - 1, false)];
        while let Some((node, children_done)) = stack.pop() {
            if children_done {
                out.push(Token::Branch);
                continue;
            }
            let (digest, size) = self.nodes[node as usize];
            let from = node + 1 - size;
            let first = kept.partition_point(|leaf| leaf.1 < from);
            let entry = kept.get(first).filter(|leaf| leaf.1 <= node);
            if self.base == Some(node) {
                out.extend(below.take().ok_or_eyre("two bases")?);
            } else if digest == h::to_u32s(&h::empty()) {
                out.push(Token::Empty);
            } else if entry.is_none() && !self.base.is_some_and(|b| (from..=node).contains(&b)) {
                out.push(Token::Pruned(digest));
            } else if size == 1 {
                let entry = self.entry(bytes, entry.ok_or_eyre("missing entry")?.2)?;
                ensure!(
                    h::to_u32s(&h::leaf(&entry.core()?)) == digest,
                    "indexed entry differs from the file"
                );
                out.push(Token::Entry(entry));
            } else {
                let right = node - 1;
                let left = right - self.nodes[right as usize].1;
                stack.extend([(node, true), (right, false), (left, false)]);
            }
        }
        Ok(out)
    }

    fn entry(&self, bytes: &[u8], offset: u64) -> Result<Entry> {
        let Record::Leaf {
            name,
            address,
            info,
            set,
            ..
        } = record(bytes, offset)?
        else {
            eyre::bail!("indexed entry is not a leaf");
        };
        let set = *self.sets.get(set).ok_or_eyre("undefined set")?;
        let Record::Set { axioms, .. } = record(bytes, set)? else {
            eyre::bail!("indexed set is not a set");
        };
        Ok(Entry {
            name,
            address: words(address),
            info: words(info),
            axioms: axioms.into_iter().map(words).collect(),
        })
    }
}

fn words(digest: Hex) -> Words {
    h::to_u32s(&digest.digest())
}

fn record(bytes: &[u8], offset: u64) -> Result<Record> {
    let rest = bytes
        .get(usize::try_from(offset)?..)
        .ok_or_eyre("indexed offset outside the file")?;
    let end = rest.iter().position(|&b| b == b'\n');
    Ok(serde_json::from_slice(
        &rest[..end.ok_or_eyre("unterminated record")?],
    )?)
}

/// Indexes are kept by the checksum of the file they belong to.
fn cached_at(bytes: &[u8]) -> Option<PathBuf> {
    if bytes.len() < CACHED_FROM {
        return None;
    }
    let cache = std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .filter(|dir| dir.is_absolute())
        .or_else(|| Some(PathBuf::from(std::env::var_os("HOME")?).join(".cache")))?;
    Some(cache.join(format!("vlean/{:x}.index", Sha256::digest(bytes))))
}

/// A publication or list with its index.
struct Layer {
    path: PathBuf,
    bytes: Vec<u8>,
    index: Index,
}
impl Layer {
    fn load(path: &Path) -> Result<Self> {
        let read = || -> Result<Self> {
            wire::open_input(path)?;
            let bytes = fs::read(path)?;
            let cached = cached_at(&bytes);
            let known = cached
                .as_ref()
                .and_then(|at| bincode::deserialize::<Index>(&fs::read(at).ok()?).ok())
                .filter(Index::usable);
            let index = match known {
                Some(index) => index,
                None => {
                    let index = Index::build(&bytes)?;
                    if let Some(at) = cached {
                        if let Err(error) = save(&at, &index) {
                            eprintln!("cannot keep the index of {}: {error:#}", path.display());
                        }
                    }
                    index
                }
            };
            Ok(Self {
                path: path.to_owned(),
                bytes,
                index,
            })
        };
        read().wrap_err_with(|| format!("read {}", path.display()))
    }
}

fn save(at: &Path, index: &Index) -> Result<()> {
    fs::create_dir_all(at.parent().ok_or_eyre("index directory")?)?;
    crate::pipeline::publish(at, |w| Ok(bincode::serialize_into(w, index)?))
}

/// The file and the bases below it, from the newest to the deepest. None may be the output.
fn layers(path: &Path, bases: &[PathBuf], output: Option<&Path>) -> Result<Vec<Layer>> {
    let mut found = vec![Layer::load(path)?];
    ensure!(
        found[0].index.kind != Kind::Claim,
        "{}: expected a publication or list",
        path.display()
    );
    let mut seen = HashSet::from([found[0].index.after]);
    let mut warned = HashSet::new();
    while let Some(base) = found.last().and_then(|l| l.index.base) {
        let layer = found.last().unwrap();
        let root = layer.index.nodes[base as usize].0;
        let root = Hex::from(crate::tree::digest(root)?);
        ensure!(seen.insert(words(root)), "cyclic base {root}");
        let (path, next) = wire::resolve(&layer.path, root, bases, &mut warned, Layer::load)?;
        if let Some(output) = output {
            wire::distinct_output(output, std::iter::once(path.as_path()))?;
        }
        found.push(next);
    }
    Ok(found)
}

/// The initial tree of a run as a manifest without batches, with the entries `wanted` names.
pub(crate) fn initial(
    path: &Path,
    bases: &[PathBuf],
    output: Option<&Path>,
    wanted: &HashSet<Words>,
) -> Result<Manifest> {
    let layers = layers(path, bases, output)?;
    let root = layers[0].index.after;
    let mut before = Vec::new();
    for layer in layers.into_iter().rev() {
        before = layer
            .index
            .prune(&layer.bytes, before, wanted)
            .wrap_err_with(|| format!("read entries of {}", layer.path.display()))?;
    }
    let manifest = Manifest {
        before,
        before_root: root,
        after_root: root,
        after: None,
        library_base: None,
        batches: vec![],
        subtrees: vec![],
    };
    crate::tree::Arena::default().before(&manifest)?;
    Ok(manifest)
}

/// Check that the bases of a file resolve and that none of them is the output.
pub(crate) fn protect(path: &Path, bases: &[PathBuf], output: &Path) -> Result<()> {
    layers(path, bases, Some(output)).map(drop)
}

/// The roots and the authenticated proof of a publication.
pub(crate) struct Proven {
    pub before: Hex,
    pub after: Hex,
    pub proof: Vec<u8>,
}
impl Proven {
    pub fn load(path: &Path, verifier: &Verifier) -> Result<Self> {
        Self::of(Layer::load(path)?, verifier)
    }

    /// Also check its bases like [`protect`].
    pub fn load_protected(
        path: &Path,
        bases: &[PathBuf],
        output: &Path,
        verifier: &Verifier,
    ) -> Result<Self> {
        let layers = layers(path, bases, Some(output))?;
        let newest = layers.into_iter().next().ok_or_eyre("missing layer")?;
        Self::of(newest, verifier)
    }

    fn of(layer: Layer, verifier: &Verifier) -> Result<Self> {
        let Layer { path, bytes, index } = layer;
        ensure!(
            index.kind == Kind::Publication,
            "{}: expected publication, found {}",
            path.display(),
            index.kind
        );
        let proof = record(&bytes, index.proof.ok_or_eyre("missing proof")?)?;
        let proven = Self {
            before: crate::tree::digest(index.before)?.into(),
            after: crate::tree::digest(index.after)?.into(),
            proof: proof.proof_bytes()?,
        };
        verifier
            .authenticate_roots(proven.before, proven.after, &proven.proof)
            .wrap_err_with(|| format!("authenticate {}", path.display()))?;
        Ok(proven)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree::Arena;
    use vlean_verify::wire::{Preimage, Sets};

    /// The theorem `t.N` with the axioms `a.0` to `a.(axioms - 1)`.
    fn leaf(n: usize, axioms: usize, sets: &mut Sets, records: &mut Vec<Record>) -> Result<()> {
        let name = |prefix: &str, n: usize| {
            let prefix = h::name_str(&h::name_anon(), prefix)?;
            h::name_num(&prefix, &n.to_string())
        };
        let (name, ty) = (name("t", n)?, h::expr_sort(&h::level_zero()));
        let mut set: Vec<Hex> = (0..axioms)
            .map(|i| Ok(h::name_num(&ty, &i.to_string())?.into()))
            .collect::<Result<_>>()?;
        set.sort();
        let set = sets.intern(&set, records);
        records.push(Record::Leaf {
            name: format!("t.{n}"),
            address: h::hash_tagged(h::tag::ADDR_THM, &[0], &[name, ty])?.into(),
            info: h::hash_tagged(h::tag::INFO_THM, &[0], &[ty])?.into(),
            decl: [
                Preimage(h::tag::ADDR_THM, vec![0], vec![name.into(), ty.into()]),
                Preimage(h::tag::INFO_THM, vec![0], vec![ty.into()]),
            ],
            set,
        });
        Ok(())
    }

    fn save(kind: Kind, mut records: Vec<Record>, at: &Path) -> Result<Hex> {
        records.insert(0, Record::header(kind, Hex::empty(), Hex::empty()));
        if kind == Kind::Publication {
            records.push(Record::proof(b"proof"));
        }
        // The reader names the root it computes.
        let error = match Document::from_records(records.clone()) {
            Ok(_) => String::new(),
            Err(error) => error.to_string(),
        };
        let root: Hex = match error.rsplit_once("computed ") {
            Some((_, root)) => root.parse()?,
            None => Hex::empty(),
        };
        records[0] = Record::header(kind, Hex::empty(), root);
        Document::from_records(records)?.save(at)?;
        Ok(root)
    }

    fn wanted(names: &[usize]) -> Result<HashSet<Words>> {
        let prefix = h::name_str(&h::name_anon(), "t")?;
        names
            .iter()
            .map(|n| Ok(h::to_u32s(&h::name_num(&prefix, &n.to_string())?)))
            .collect()
    }

    /// The entries with their paths to the root.
    fn openings(manifest: &Manifest) -> Result<Vec<(String, usize, String)>> {
        let mut a = Arena::default();
        let root = a.before(manifest)?;
        let mut found = Vec::new();
        for id in 0..a.nodes.len() {
            if let Some(entry) = &a.nodes[id].entry {
                let path = serde_json::to_string(&a.path(id, root)?)?;
                found.push((entry.name.clone(), entry.axioms.len(), path));
            }
        }
        Ok(found)
    }

    fn scratch(name: &str) -> Result<PathBuf> {
        let dir = std::env::temp_dir().join(format!("vlean-base-{name}-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(dir)
    }

    #[test]
    fn a_pruned_tree_keeps_the_root_and_the_paths_of_its_entries() -> Result<()> {
        let dir = scratch("paths")?;
        for n in 1..=9 {
            // A list without nodes, with an empty subtree and a second entry for name 1.
            let (mut records, mut sets) = (vec![], Sets::default());
            for i in 0..n {
                leaf(i, i % 3, &mut sets, &mut records)?;
            }
            records.push(Record::Empty {});
            leaf(1, 4, &mut sets, &mut records)?;
            let lower = dir.join("lower.vlist");
            let below = save(Kind::List, records, &lower)?;
            // A publication on top, with one more entry under a name of the base.
            let (mut records, mut sets) = (vec![Record::Base { root: below }], Sets::default());
            leaf(100, 0, &mut sets, &mut records)?;
            leaf(0, 5, &mut sets, &mut records)?;
            records.extend([Record::Node {}, Record::Node {}]);
            let upper = dir.join("upper.vlean");
            let root = save(Kind::Publication, records, &upper)?;

            let names: Vec<_> = (0..n).chain([1, 100]).collect();
            let complete = initial(&upper, &[], None, &wanted(&names)?)?;
            assert_eq!(complete.before_root, words(root));
            let list = wire::expanded_list(&upper, &[])?;
            let entries = |r: &&Record| matches!(r, Record::Leaf { .. });
            let complete = openings(&complete)?;
            assert_eq!(
                complete.len(),
                list.records().iter().filter(entries).count()
            );
            for selection in [&[][..], &[0], &[1], &[100], &[0, n - 1], &[1, 100]] {
                let pruned = initial(&upper, &[], None, &wanted(selection)?)?;
                assert_eq!(pruned.before_root, words(root));
                let expected: Vec<_> = complete
                    .iter()
                    .filter(|(name, ..)| selection.iter().any(|n| *name == format!("t.{n}")))
                    .cloned()
                    .collect();
                assert_eq!(openings(&pruned)?, expected, "{n} {selection:?}");
                let again: Manifest = serde_json::from_str(&serde_json::to_string(&pruned)?)?;
                assert_eq!(openings(&again)?, expected);
                if selection.is_empty() {
                    // The base stays a subtree of its own.
                    assert_eq!(pruned.before.len(), 3);
                    let error = pruned.base_opening(0).unwrap_err().to_string();
                    assert!(error.contains("complete base"), "{error}");
                }
            }
            fs::remove_file(&lower)?;
            let error = initial(&upper, &[], None, &wanted(&[100])?).err().unwrap();
            assert!(
                format!("{error:#}").contains("unresolved base"),
                "{error:#}"
            );
        }
        Ok(fs::remove_dir_all(dir)?)
    }

    #[test]
    fn a_saved_index_finds_the_same_entries_and_a_damaged_one_is_not_used() -> Result<()> {
        let dir = scratch("index")?;
        let (mut records, mut sets) = (vec![], Sets::default());
        for i in 0..7 {
            leaf(i, i % 2, &mut sets, &mut records)?;
        }
        let path = dir.join("list.vlist");
        save(Kind::List, records, &path)?;
        let bytes = fs::read(&path)?;
        let index = Index::build(&bytes)?;
        let saved = bincode::serialize(&index)?;
        let read: Index = bincode::deserialize(&saved)?;
        assert!(read.usable());
        let tokens = |index: &Index| -> Result<String> {
            let tokens = index.prune(&bytes, vec![], &wanted(&[2, 5])?)?;
            Ok(serde_json::to_string(&tokens)?)
        };
        assert_eq!(tokens(&read)?, tokens(&index)?);
        let mut old: Index = bincode::deserialize(&saved)?;
        old.version = VERSION + 1;
        assert!(!old.usable());
        assert!(bincode::deserialize::<Index>(&saved[..saved.len() - 1]).is_err());
        // An offset that points to another record is noticed.
        let mut wrong: Index = bincode::deserialize(&saved)?;
        wrong.leaves[2].2 = wrong.leaves[3].2;
        assert!(tokens(&wrong).is_err());
        Ok(fs::remove_dir_all(dir)?)
    }
}
