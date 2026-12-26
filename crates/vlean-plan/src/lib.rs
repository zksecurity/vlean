//! Untrusted planning, from admission-unit measurements to checked proof boundaries.
pub mod cut;
pub mod pieces;
pub mod pipeline;
pub mod publication;
pub mod rearrange;
mod select;
mod timing;
pub mod tree;
pub mod workflow;
use eyre::{ensure, OptionExt, Result};
pub use select::{
    estimate_plan, plan, plan_selected, plan_selected_in, plan_selected_timed, records, Budget,
    Coverage, LayoutPolicy, Mode, PlanTimings, Record, Selection, StoreRows, WorkerLimit,
};
use serde::{Deserialize, Serialize};
use tree::{Arena, Subtree};
pub use tree::{Entry, Manifest, Step, Token, Words};
use vlean_hash as h;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Refusal {
    pub name: String,
    pub address: Option<Words>,
    pub reason: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ImportPath {
    pub core: Words,
    pub path: Vec<Step>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Batch {
    pub units: Vec<String>,
    pub indices: Vec<usize>,
    pub rows: u64,
    pub estimate_mib: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_shape: Option<cut::KernelShape>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(crate) extended_recording: bool,
    pub export_leaves: Vec<Words>,
    pub export_tree: Words,
    pub export_payloads: Vec<[Words; 3]>,
    pub before: Words,
    pub after: Words,
    pub anchor: Words,
    pub anchor_path: Vec<Step>,
    pub append: bool,
    pub imports: Vec<ImportPath>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) layout: Option<LayoutPolicy>,
    #[serde(default)]
    pub estimated_singleton_rows: u64,
    pub manifest: Manifest,
    pub batches: Vec<Batch>,
    pub nodes: Vec<ProofNode>,
    #[serde(default)]
    pub inventory: Inventory,
    pub assumed: Vec<Refusal>,
    pub excluded: Vec<Refusal>,
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub pieces: std::collections::BTreeMap<usize, pieces::Materialized>,
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub prunes: std::collections::BTreeMap<usize, pieces::Prune>,
    pub cycle_splits: Vec<Vec<String>>,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Inventory {
    pub covered: Vec<String>,
    pub skipped: Vec<String>,
    pub excluded: Vec<Exclusion>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Exclusion {
    pub unit: String,
    pub members: Vec<String>,
    pub reason: String,
}
pub(crate) struct Selected {
    pub units: Vec<String>,
    pub indices: Vec<usize>,
    pub entries: Vec<Entry>,
    pub imports: Vec<Words>,
    pub rows: u64,
    pub estimate_mib: u64,
    pub kernel_shape: Option<cut::KernelShape>,
    pub extended_recording: bool,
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
    let mut assembly = Assembly::new(budget, base, assumptions)?;
    for selected in selected {
        assembly.push(selected)?;
    }
    Ok(assembly.finish(excluded, cycle_splits))
}

struct Assembly {
    arena: Arena,
    initial: usize,
    root: usize,
    plan: Plan,
}

impl Assembly {
    fn new(
        budget: Budget,
        base: Option<&Manifest>,
        assumptions: Vec<(Entry, String)>,
    ) -> Result<Self> {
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
                    address: Some(e.address),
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
            after: None,
            library_base: None,
            subtrees,
            before_root: [0; 8],
            after_root: [0; 8],
            batches: vec![],
        };
        let mut a = Arena::default();
        let initial = a.decode(&manifest.before, &manifest.subtrees)?;
        manifest.before_root = a.words(initial);
        manifest.after_root = manifest.before_root;
        Ok(Self {
            arena: a,
            initial,
            root: initial,
            plan: Plan {
                budget,
                layout: None,
                estimated_singleton_rows: 0,
                manifest,
                batches: Vec::new(),
                nodes: Vec::new(),
                inventory: Inventory::default(),
                assumed,
                excluded: Vec::new(),
                pieces: Default::default(),
                prunes: Default::default(),
                cycle_splits: Vec::new(),
            },
        })
    }

    fn push(&mut self, selected: Selected) -> Result<()> {
        let batch = self.next(selected)?;
        self.plan.nodes.push(ProofNode {
            before: batch.before,
            after: batch.after,
            batch: Some(self.plan.batches.len()),
            children: Vec::new(),
            layer: 0,
        });
        self.plan.batches.push(batch);
        Ok(())
    }

    fn next(&mut self, b: Selected) -> Result<Batch> {
        let a = &mut self.arena;
        let initial = self.initial;
        let mut root = self.root;
        let i = self.plan.manifest.batches.len();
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
        let batch = Batch {
            units: b.units,
            indices: b.indices,
            rows: b.rows,
            estimate_mib: b.estimate_mib,
            kernel_shape: b.kernel_shape,
            extended_recording: b.extended_recording,
            export_leaves: leaves,
            export_tree: a.words(x),
            export_payloads: b
                .entries
                .iter()
                .map(|e| Ok(e.payload()?.map(|d| h::to_u32s(&d))))
                .collect::<Result<_>>()?,
            before,
            after,
            anchor: a.words(anchor),
            anchor_path: path,
            append,
            imports,
        };
        self.plan.manifest.batches.push(b.entries);
        self.root = root;
        self.plan.manifest.after_root = after;
        Ok(batch)
    }

    fn finish(mut self, excluded: Vec<Refusal>, cycle_splits: Vec<Vec<String>>) -> Plan {
        self.plan.excluded = excluded;
        self.plan.cycle_splits = cycle_splits;
        let nodes = &mut self.plan.nodes;
        let links = (0..nodes.len()).collect::<Vec<_>>();
        if links.len() == 1 {
            join(nodes, links);
        } else if !links.is_empty() {
            compose(nodes, &links);
        }
        self.plan
    }
}

impl Plan {
    fn logical_index(&self, physical: usize) -> usize {
        physical
            - self
                .pieces
                .range(..physical)
                .filter(|(_, p)| {
                    p.exports
                        .iter()
                        .all(|o| matches!(o, pieces::Occurrence::Judgment { .. }))
                })
                .count()
    }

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
        let mut stats = json!({"budget":self.budget,"batches":self.batches.len(),"covered":self.manifest.batches.iter().map(Vec::len).sum::<usize>(),
            "excluded":self.excluded.len(),"excluded_reasons":counts(&self.excluded),"assumed":self.assumed.len(),"assumed_reasons":counts(&self.assumed),
            "tree_depth":depth,"max_import_path":paths.last(),"median_import_path":median,"imports":paths.len(),
            "max_anchor_path":self.batches.iter().map(|b|b.anchor_path.len()).max(),"links":self.batches.len(),
            "joins":self.nodes.iter().filter(|n|n.children.len()==2).count(),"lifts":self.nodes.iter().enumerate().filter(|(i,n)|n.children.len()==1 && !self.prunes.contains_key(i)).count(),
            "before_root":self.manifest.before_root,"after_root":self.manifest.after_root});
        if !self.prunes.is_empty() {
            stats["prunes"] = json!(self.prunes.len());
            stats["pieces"] = json!(self.pieces.len());
        }
        Ok(stats)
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
            after: None,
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
    fn explicit_after_shape_opens_batch_occurrences_and_individual_entries() -> Result<()> {
        use tree::AfterItem;
        let e = entry(1);
        let x = leaf(&e);
        let root = h::node(&x, &h::node(&x, &x));
        let mut m = Manifest {
            before: vec![Token::Empty],
            before_root: h::to_u32s(&h::empty()),
            library_base: None,
            subtrees: vec![],
            batches: vec![vec![e.clone()], vec![e.clone()]],
            after: Some(vec![
                AfterItem::Batch(0),
                AfterItem::Entry(e),
                AfterItem::Batch(1),
                AfterItem::Branch,
                AfterItem::Branch,
            ]),
            after_root: h::to_u32s(&root),
        };
        for (i, directions) in [vec![false], vec![false, true], vec![true, true]]
            .into_iter()
            .enumerate()
        {
            let (e, path) = m.leaf_opening(i)?;
            assert_eq!(fold(leaf(&e), &path), root);
            assert!(path.iter().map(|s| s.current_on_right).eq(directions));
        }
        assert_eq!(m.batch_opening(1, 0)?.len(), 2);
        assert!(m.leaf_opening(3).is_err());
        m.after.as_mut().unwrap()[2] = AfterItem::Batch(0);
        assert!(m.batch_opening(0, 0).is_err());
        Ok(())
    }
    #[test]
    fn manifest_must_reject_invalid_shapes_digests_and_lists() {
        use serde_json::{json, Value};
        let e = entry(1);
        let w = h::to_u32s(&leaf(&e));
        let expansion = json!({"root":w,"role":"base","tree":[{"entry":e}]});
        let valid = json!({"before":[{"subtree":w}],"subtrees":[expansion],"before_root":w,
            "batches":[[e]],"after_root":h::to_u32s(&h::node(&leaf(&e), &leaf(&e)))});
        let read = |doc: Value| -> Result<()> {
            let m: Manifest = serde_json::from_value(doc)?;
            Arena::default().read(&m)?;
            Ok(())
        };
        read(valid.clone()).unwrap();
        for (pointer, value, message) in [
            ("/before", json!([]), "missing or unused"),
            ("/before", json!(["branch", {"subtree":w}]), "underflow"),
            (
                "/before",
                json!(["empty", {"subtree":w}]),
                "incomplete before",
            ),
            ("/before/0", json!("other"), "unknown variant"),
            (
                "/before_root",
                json!([10, 0, 0, 0, 0, 0, 0, 0]),
                "manifest before root",
            ),
            ("/after_root", json!(w), "manifest after root"),
            ("/subtrees", json!([]), "missing or unused"),
            (
                "/subtrees",
                json!([expansion, expansion]),
                "duplicate subtree",
            ),
            (
                "/subtrees/0/tree",
                json!([{"subtree":w}]),
                "missing subtree expansion",
            ),
            ("/subtrees/0/tree", json!(["empty"]), "subtree root"),
            ("/subtrees/0/role", json!("unknown"), "subtree role"),
            ("/batches/0", json!([]), "empty planner batch"),
            (
                "/batches/0/0/address/0",
                json!(2_013_265_921u32),
                "noncanonical digest",
            ),
            ("/batches/0/0/axioms", json!([w, w]), "axiom order"),
            (
                "/batches/0/0/axioms",
                json!([w, [0, 0, 0, 0, 0, 0, 0, 0]]),
                "axiom order",
            ),
        ] {
            let mut doc = valid.clone();
            *doc.pointer_mut(pointer).unwrap() = value;
            assert!(
                read(doc).unwrap_err().to_string().contains(message),
                "{pointer}: {message}"
            );
        }
        let mut doc = valid.clone();
        doc["library_base"] = json!(["empty"]);
        assert!(read(doc.clone())
            .unwrap_err()
            .to_string()
            .contains("manifest after root"));
        doc["batches"] = json!([]);
        assert!(read(doc).unwrap_err().to_string().contains("zero-batch"));
        let mut zero =
            json!({"before":[],"subtrees":[],"before_root":w,"batches":[],"after_root":w});
        assert!(read(zero.clone())
            .unwrap_err()
            .to_string()
            .contains("incomplete before"));
        let ee = h::to_u32s(&h::node(&h::empty(), &h::empty()));
        zero["before"] = json!([{"empty":null},"empty",{"branch":null}]);
        zero["before_root"] = json!(ee);
        zero["after_root"] = json!(ee);
        read(zero).unwrap();
    }

    fn before_tree(tokens: &[Token], expansions: &[Subtree]) -> Tree {
        let mut stack = vec![];
        for token in tokens {
            let tree = match token {
                Token::Empty => Tree::Tip(h::empty()),
                Token::Entry(e) => Tree::Tip(leaf(e)),
                Token::Subtree(root) => {
                    let t = expansions.iter().find(|t| t.root == *root).unwrap();
                    let tree = before_tree(&t.tree, &[]);
                    assert_eq!(h::to_u32s(&tree.root()), *root);
                    tree
                }
                Token::Branch => {
                    let right = stack.pop().unwrap();
                    Tree::pair(stack.pop().unwrap(), right)
                }
            };
            stack.push(tree);
        }
        assert_eq!(stack.len(), 1);
        stack.pop().unwrap()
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
                estimate_mib: budget.mib(2, 1),
                kernel_shape: None,
                extended_recording: false,
                imports: vec![],
            }],
            vec![],
        )?;
        for n in 1..=9 {
            for (supplied, assume) in [
                (None, false),
                (None, true),
                (Some(&base.manifest), false),
                (Some(&base.manifest), true),
            ] {
                let inputs = (0..n)
                    .map(|i| Selected {
                        units: vec![],
                        indices: vec![],
                        entries: vec![entry(2 * i), entry(2 * i), entry(2 * i + 1)],
                        rows: 2,
                        estimate_mib: budget.mib(2, 1),
                        kernel_shape: None,
                        extended_recording: false,
                        imports: if i > 0 {
                            vec![h::to_u32s(&entry(2 * i - 1).core().unwrap())]
                        } else {
                            [supplied.map(|_| entry(51)), assume.then(|| entry(70))]
                                .into_iter()
                                .flatten()
                                .map(|e| h::to_u32s(&e.core().unwrap()))
                                .collect()
                        },
                    })
                    .collect();
                let assumptions = if assume {
                    vec![(entry(70), "uncovered".into())]
                } else {
                    vec![]
                };
                let plan = assemble(budget, supplied, assumptions, vec![], inputs, vec![])?;
                let m = &plan.manifest;
                let initial = before_tree(&m.before, &m.subtrees);
                let mroot = h::from_u32s(base.manifest.after_root);
                let expected = match (supplied.is_some(), assume) {
                    (true, true) => h::node(&mroot, &leaf(&entry(70))),
                    (true, false) => mroot,
                    (false, true) => leaf(&entry(70)),
                    (false, false) => h::empty(),
                };
                assert_eq!(expected, initial.root());
                assert_eq!(m.before_root, h::to_u32s(&expected));
                let base_count = usize::from(supplied.is_some()) * 2 + usize::from(assume);
                let mut paths = (0..base_count)
                    .map(|i| m.base_opening(i))
                    .collect::<Result<Vec<_>>>()?;
                let mut prefix = vec![];
                let mut full = initial.clone();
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
                    full = if expected != h::empty() {
                        Tree::pair(initial.clone(), lib)
                    } else {
                        lib
                    };
                    assert_eq!(full.root(), fold(replacement, &b.anchor_path));
                    assert_eq!(h::to_u32s(&full.root()), b.after);
                    for j in 0..m.batches[i].len() {
                        paths.push(m.batch_opening(i, j)?);
                    }
                }
                let root = full.root();
                assert_eq!(h::to_u32s(&root), m.after_root);
                let mut paths = paths.into_iter();
                full.openings(&mut vec![], &mut |v, path| {
                    let got = paths.next().unwrap();
                    assert_eq!(got.len(), path.len());
                    for (step, (s, r)) in got.iter().zip(path.iter().rev()) {
                        assert_eq!(
                            (h::from_u32s(step.sibling), step.current_on_right),
                            (*s, *r)
                        )
                    }
                    assert_eq!(fold(v, &got), root);
                });
                assert!(paths.next().is_none());
            }
        }
        Ok(())
    }
}
