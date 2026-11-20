//! Untrusted planning, from admission-unit measurements to checked proof boundaries.
pub mod pipeline;
mod select;
pub mod tree;
use eyre::{ensure, OptionExt, Result};
pub use select::{plan, records, Budget, Mode, Record};
use serde::{Deserialize, Serialize};
use tree::{Arena, Subtree};
pub use tree::{Entry, Manifest, Step, Token, Words};
use vlean_hash as h;

#[derive(Debug, Serialize, Deserialize)]
pub struct Refusal {
    pub name: String,
    pub reason: String,
}
#[derive(Debug, Serialize, Deserialize)]
pub struct ImportPath {
    pub core: Words,
    pub path: Vec<Step>,
}
#[derive(Debug, Serialize, Deserialize)]
pub struct Batch {
    pub units: Vec<String>,
    pub indices: Vec<usize>,
    pub rows: u64,
    pub estimate_mib: u64,
    pub export_leaves: Vec<Words>,
    pub export_tree: Words,
    pub export_payloads: Vec<Words>,
    pub before: Words,
    pub after: Words,
    pub anchor: Words,
    pub anchor_path: Vec<Step>,
    pub append: bool,
    pub imports: Vec<ImportPath>,
}
#[derive(Debug, Serialize, Deserialize)]
pub struct ProofNode {
    pub layer: u8,
    pub batch: Option<usize>,
    pub children: Vec<usize>,
    pub before: Words,
    pub after: Words,
}
#[derive(Debug, Serialize, Deserialize)]
pub struct Plan {
    pub budget: Budget,
    pub manifest: Manifest,
    pub batches: Vec<Batch>,
    pub nodes: Vec<ProofNode>,
    pub assumed: Vec<Refusal>,
    pub excluded: Vec<Refusal>,
    pub cycle_splits: Vec<Vec<String>>,
}
pub(crate) struct Selected {
    pub units: Vec<String>,
    pub indices: Vec<usize>,
    pub entries: Vec<Entry>,
    pub imports: Vec<Words>,
    pub rows: u64,
}
fn join(nodes: &mut Vec<ProofNode>, children: Vec<usize>) -> usize {
    let a = &nodes[children[0]];
    let b = &nodes[*children.last().unwrap()];
    let n = ProofNode {
        layer: (a.layer + 1).min(2),
        batch: None,
        before: a.before,
        after: b.after,
        children,
    };
    nodes.push(n);
    nodes.len() - 1
}
fn compose(nodes: &mut Vec<ProofNode>, range: &[usize]) -> usize {
    if range.len() == 1 {
        return range[0];
    }
    let (l, r) = range.split_at(h::largest_power_of_two_below(range.len()));
    let mut l = compose(nodes, l);
    let mut r = compose(nodes, r);
    while nodes[l].layer < nodes[r].layer {
        l = join(nodes, vec![l])
    }
    while nodes[r].layer < nodes[l].layer {
        r = join(nodes, vec![r])
    }
    join(nodes, vec![l, r])
}
fn assemble(
    budget: Budget,
    base: Option<&Manifest>,
    assumptions: Vec<(Entry, String)>,
    excluded: Vec<Refusal>,
    selected: Vec<Selected>,
    cycle_splits: Vec<Vec<String>>,
) -> Result<Plan> {
    let mut a = Arena::default();
    let mut before = vec![];
    let mut subtrees = vec![];
    if let Some(base) = base {
        let i = a.read(base)?;
        if a.nodes[i].digest != h::empty() {
            subtrees.push(Subtree {
                root: a.words(i),
                role: "base".into(),
                tree: a.tokens(i),
            });
            before.push(Token::Subtree(a.words(i)))
        }
    }
    let mut assumed = vec![];
    if !assumptions.is_empty() {
        let mut ids = vec![];
        for (e, reason) in assumptions {
            assumed.push(Refusal {
                name: e.name.clone(),
                reason,
            });
            ids.push(a.leaf(&e)?);
        }
        let i = a.canonical(&ids);
        subtrees.push(Subtree {
            root: a.words(i),
            role: "assumptions".into(),
            tree: a.tokens(i),
        });
        before.push(Token::Subtree(a.words(i)));
    }
    if before.len() == 2 {
        before.push(Token::Branch)
    } else if before.is_empty() {
        before.push(Token::Empty)
    }
    let mut manifest = Manifest {
        before,
        library_base: None,
        subtrees,
        before_root: [0; 8],
        after_root: [0; 8],
        batches: vec![],
    };
    let mut a = Arena::default();
    let initial = a.decode(&manifest.before, &manifest.subtrees)?;
    manifest.before_root = a.words(initial);
    let mut root = initial;
    let mut batches = vec![];
    let mut nodes = vec![];
    for (i, b) in selected.into_iter().enumerate() {
        let imports = b
            .imports
            .into_iter()
            .map(|core| {
                let id = a
                    .entries
                    .get(&tree::digest(core)?)
                    .ok_or_eyre("missing earlier import")?;
                let path = a.path(*id, root)?;
                ensure!(path.len() <= 256, "import path exceeds circuit limit");
                Ok(ImportPath { core, path })
            })
            .collect::<Result<_>>()?;
        let has_base = a.nodes[initial].digest != h::empty();
        let mut anchor = root;
        if i != 0 {
            if has_base {
                anchor = a.nodes[root].children.unwrap()[1]
            }
            let mut count = i;
            while !count.is_power_of_two() {
                count -= h::largest_power_of_two_below(count);
                anchor = a.nodes[anchor].children.unwrap()[1]
            }
        }
        let path = a.path(anchor, root)?;
        ensure!(path.len() <= 256, "anchor path exceeds circuit limit");
        let mut cursor = anchor;
        let mut siblings = vec![];
        while cursor != root {
            let (p, s) = a.nodes[cursor].parent.unwrap();
            siblings.push(a.nodes[p].children.unwrap()[1 - s]);
            ensure!(s == 1, "anchor branch order");
            cursor = p
        }
        let before = a.words(root);
        let ids = b
            .entries
            .iter()
            .map(|e| a.leaf(e))
            .collect::<Result<Vec<_>>>()?;
        let leaves = ids.iter().map(|&n| a.words(n)).collect();
        let x = a.canonical(&ids);
        let append = i != 0 || has_base;
        root = if append { a.node(anchor, x) } else { x };
        for left in siblings {
            root = a.node(left, root)
        }
        let after = a.words(root);
        batches.push(Batch {
            units: b.units,
            indices: b.indices,
            rows: b.rows,
            estimate_mib: budget.mib(b.rows),
            export_leaves: leaves,
            export_tree: a.words(x),
            export_payloads: b
                .entries
                .iter()
                .map(|e| Ok(h::to_u32s(&e.payload()?)))
                .collect::<Result<_>>()?,
            before,
            after,
            anchor: a.words(anchor),
            anchor_path: path,
            append,
            imports,
        });
        manifest.batches.push(b.entries);
        nodes.push(ProofNode {
            before,
            after,
            batch: Some(i),
            children: vec![],
            layer: 0,
        });
    }
    manifest.after_root = a.words(root);
    let links = (0..nodes.len()).collect::<Vec<_>>();
    if links.len() == 1 {
        join(&mut nodes, links);
    } else if !links.is_empty() {
        compose(&mut nodes, &links);
    }
    Ok(Plan {
        budget,
        manifest,
        batches,
        nodes,
        assumed,
        excluded,
        cycle_splits,
    })
}

impl Plan {
    pub fn statistics(&self) -> Result<serde_json::Value> {
        use serde_json::json;
        let mut a = Arena::default();
        let r = a.read(&self.manifest)?;
        let mut stack = vec![(r, 0usize)];
        let mut depth = 0;
        while let Some((i, d)) = stack.pop() {
            depth = depth.max(d);
            if let Some([l, r]) = a.nodes[i].children {
                stack.extend([(l, d + 1), (r, d + 1)])
            }
        }
        let mut paths = self
            .batches
            .iter()
            .flat_map(|b| b.imports.iter().map(|x| x.path.len()))
            .collect::<Vec<_>>();
        paths.sort_unstable();
        let middle = paths.len() / 2;
        let median =
            (!paths.is_empty()).then(|| (paths[middle] + paths[(paths.len() - 1) / 2]) as f64 / 2.);
        let counts = |items: &[Refusal]| {
            let mut m = std::collections::BTreeMap::new();
            for x in items {
                *m.entry(x.reason.clone()).or_insert(0usize) += 1
            }
            m
        };
        Ok(
            json!({"budget":self.budget,"batches":self.batches.len(),"covered":self.manifest.batches.iter().map(Vec::len).sum::<usize>(),
            "excluded":self.excluded.len(),"excluded_reasons":counts(&self.excluded),"assumed":self.assumed.len(),"assumed_reasons":counts(&self.assumed),
            "tree_depth":depth,"max_import_path":paths.last(),"median_import_path":median,"imports":paths.len(),
            "max_anchor_path":self.batches.iter().map(|b|b.anchor_path.len()).max(),"links":self.batches.len(),
            "joins":self.nodes.iter().filter(|n|n.children.len()==2).count(),"lifts":self.nodes.iter().filter(|n|n.children.len()==1).count(),
            "before_root":self.manifest.before_root,"after_root":self.manifest.after_root}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    // Independent recursive oracle storing the complete expanded tree at each step.
    #[derive(Clone)]
    enum Tree {
        Tip(h::Digest),
        Pair(Box<Tree>, Box<Tree>),
    }
    impl Tree {
        fn pair(l: Tree, r: Tree) -> Self {
            Self::Pair(Box::new(l), Box::new(r))
        }
        fn root(&self) -> h::Digest {
            match self {
                Self::Tip(x) => *x,
                Self::Pair(l, r) => h::node(&l.root(), &r.root()),
            }
        }
        fn canonical(xs: &[Tree]) -> Self {
            match xs {
                [] => Self::Tip(h::empty()),
                [x] => x.clone(),
                _ => {
                    let k = (xs.len() - 1).next_power_of_two();
                    let k = if k == xs.len().next_power_of_two() {
                        k / 2
                    } else {
                        k
                    };
                    Self::pair(Self::canonical(&xs[..k]), Self::canonical(&xs[k..]))
                }
            }
        }
        fn openings(
            &self,
            path: &mut Vec<(h::Digest, bool)>,
            f: &mut impl FnMut(h::Digest, &[(h::Digest, bool)]),
        ) {
            match self {
                Self::Tip(x) => f(*x, path),
                Self::Pair(l, r) => {
                    path.push((r.root(), false));
                    l.openings(path, f);
                    path.pop();
                    path.push((l.root(), true));
                    r.openings(path, f);
                    path.pop();
                }
            }
        }
    }
    fn entry(i: u32) -> Entry {
        Entry {
            name: format!("e{i}"),
            address: [i; 8],
            info: [i + 1; 8],
            axioms: vec![],
        }
    }
    fn leaf(e: &Entry) -> h::Digest {
        h::leaf(&h::core(
            &h::from_u32s(e.address),
            &h::from_u32s(e.info),
            &h::axiom_set(
                &e.axioms
                    .iter()
                    .copied()
                    .map(h::from_u32s)
                    .collect::<Vec<_>>(),
            )
            .unwrap(),
        ))
    }
    fn fold(mut x: h::Digest, path: &[Step]) -> h::Digest {
        for s in path {
            let sibling = h::from_u32s(s.sibling);
            x = if s.current_on_right {
                h::node(&sibling, &x)
            } else {
                h::node(&x, &sibling)
            }
        }
        x
    }
    #[test]
    fn composed_publication_and_repeated_base_occurrences() -> Result<()> {
        let e = entry(9);
        let w = h::to_u32s(&leaf(&e));
        let empty = h::empty();
        let base = h::node(&leaf(&e), &leaf(&e));
        let batch = entry(10);
        let after = h::node(&base, &leaf(&batch));
        let mut m = Manifest {
            before: vec![Token::Empty, Token::Subtree(w), Token::Branch],
            library_base: Some(vec![Token::Subtree(w), Token::Subtree(w), Token::Branch]),
            subtrees: vec![Subtree {
                root: w,
                role: "base".into(),
                tree: vec![Token::Entry(e.clone())],
            }],
            before_root: h::to_u32s(&h::node(&empty, &leaf(&e))),
            batches: vec![vec![batch.clone()]],
            after_root: h::to_u32s(&after),
        };
        for i in 0..2 {
            let path = m.base_opening(i)?;
            assert_eq!(path[0].current_on_right, i == 1);
            assert_eq!(fold(leaf(&e), &path), after);
        }
        assert_eq!(fold(leaf(&batch), &m.batch_opening(0, 0)?), after);
        m.subtrees[0].role = "unknown".into();
        assert!(m.base_opening(0).is_err());
        Ok(())
    }
    #[test]
    fn canonical_library_anchors_and_every_opening() -> Result<()> {
        let budget = Budget {
            rows: 500,
            memory_mib: 2048,
        };
        let base = assemble(
            budget,
            None,
            vec![],
            vec![],
            vec![Selected {
                units: vec![],
                indices: vec![],
                entries: vec![entry(50), entry(51)],
                rows: 2,
                imports: vec![],
            }],
            vec![],
        )?;
        for n in 1..=9 {
            for supplied in [None, Some(&base.manifest)] {
                let inputs = (0..n)
                    .map(|i| Selected {
                        units: vec![],
                        indices: vec![],
                        entries: vec![entry(2 * i), entry(2 * i + 1)],
                        rows: 2,
                        imports: if i > 0 {
                            vec![h::to_u32s(&entry(2 * i - 1).core().unwrap())]
                        } else {
                            vec![]
                        },
                    })
                    .collect();
                let plan = assemble(budget, supplied, vec![], vec![], inputs, vec![])?;
                let m = &plan.manifest;
                let build_before = |tokens: &[Token]| -> Result<Tree> {
                    let mut s = vec![];
                    for t in tokens {
                        match t {
                            Token::Branch => {
                                let r = s.pop().unwrap();
                                let l = s.pop().unwrap();
                                s.push(Tree::pair(l, r));
                            }
                            Token::Entry(e) => s.push(Tree::Tip(leaf(e))),
                            Token::Empty => s.push(Tree::Tip(h::empty())),
                            _ => panic!(),
                        }
                    }
                    Ok(s.pop().unwrap())
                };
                let initial = if m.subtrees.is_empty() {
                    build_before(&m.before)?
                } else {
                    let t = &m.subtrees[0];
                    let tree = build_before(&t.tree)?;
                    assert_eq!(h::to_u32s(&tree.root()), t.root);
                    tree
                };
                let mut prefix = vec![];
                let mut full = initial.clone();
                let mut entries = supplied
                    .into_iter()
                    .flat_map(|m| m.batches.iter().flatten())
                    .collect::<Vec<_>>();
                for (i, b) in plan.batches.iter().enumerate() {
                    assert_eq!(full.root(), h::from_u32s(b.before));
                    for o in &b.imports {
                        assert_eq!(fold(h::leaf(&h::from_u32s(o.core)), &o.path), full.root())
                    }
                    let x = Tree::canonical(
                        &m.batches[i]
                            .iter()
                            .map(|e| Tree::Tip(leaf(e)))
                            .collect::<Vec<_>>(),
                    );
                    assert_eq!(h::to_u32s(&x.root()), b.export_tree);
                    let anchor = h::from_u32s(b.anchor);
                    assert_eq!(fold(anchor, &b.anchor_path), full.root());
                    let replacement = if b.append {
                        h::node(&anchor, &x.root())
                    } else {
                        x.root()
                    };
                    prefix.push(x);
                    let lib = Tree::canonical(&prefix);
                    full = if supplied.is_some() {
                        Tree::pair(initial.clone(), lib)
                    } else {
                        lib
                    };
                    assert_eq!(full.root(), fold(replacement, &b.anchor_path));
                    assert_eq!(h::to_u32s(&full.root()), b.after);
                    entries.extend(&m.batches[i]);
                }
                let root = full.root();
                assert_eq!(h::to_u32s(&root), m.after_root);
                full.openings(&mut vec![], &mut |v, path| {
                    let e = entries.iter().find(|e| leaf(e) == v).unwrap();
                    let got = m.opening(h::to_u32s(&e.core().unwrap())).unwrap();
                    assert_eq!(got.len(), path.len());
                    for (step, (s, r)) in got.iter().zip(path.iter().rev()) {
                        assert_eq!(
                            (h::from_u32s(step.sibling), step.current_on_right),
                            (*s, *r)
                        )
                    }
                    assert_eq!(fold(v, &got), root);
                });
            }
        }
        Ok(())
    }
}
