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
