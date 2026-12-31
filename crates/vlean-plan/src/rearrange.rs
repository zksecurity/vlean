//! Accumulator inspection and one-step Rearrange for wire publications.
mod expression;
mod proving;

pub use proving::prove;
pub(crate) use proving::worker;

use self::expression::{valid_name, valid_path, Expr};
use eyre::{bail, ensure, OptionExt, Result, WrapErr};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, HashMap},
    io::{BufRead, BufReader},
    path::{Path, PathBuf},
};
use vlean_hash as h;
use vlean_link::Level;
use vlean_verify::wire::{self, Document, Hex, Kind, Record, Selector};

// The item and path table bounds in vlean-prove's ItemTree::build.
const MAX_ITEMS: usize = 1 << 19;
const MAX_PATH_ROWS: usize = 1 << 19;
pub const MAX_OPENING_DEPTH: usize = 256;

#[derive(Clone, Copy, Serialize)]
pub struct Subtree {
    pub root: Hex,
    pub declarations: usize,
    pub height: usize,
}

impl Subtree {
    fn branch(left: Self, right: Self) -> Result<Self> {
        Ok(Self {
            root: h::node(&left.root.digest(), &right.root.digest()).into(),
            declarations: left
                .declarations
                .checked_add(right.declarations)
                .ok_or_eyre("declaration count overflow")?,
            height: 1 + left.height.max(right.height),
        })
    }

    fn empty() -> Self {
        Self {
            root: Hex::empty(),
            declarations: 0,
            height: 0,
        }
    }
}

struct Node {
    tree: Subtree,
    parent: Option<(usize, bool)>,
    children: Option<[usize; 2]>,
    first: usize,
    leaf_end: usize,
}

pub struct Layout {
    input: Document,
    nodes: Vec<Node>,
    leaf_records: Vec<usize>,
    pub before: Hex,
}

impl Layout {
    pub fn load(path: &Path, bases: &[PathBuf]) -> Result<Self> {
        Self::read(path, bases, None, false)
    }

    fn read(
        path: &Path,
        bases: &[PathBuf],
        output: Option<&Path>,
        publication_only: bool,
    ) -> Result<Self> {
        // The layout expansion returns a list rooted at the input's after root.
        // Read just the original header to retain the kind and proof's before root.
        let mut header = String::new();
        BufReader::new(wire::open_input(path)?).read_line(&mut header)?;
        let Record::Header {
            kind,
            before,
            after,
            ..
        } = serde_json::from_str(&header).wrap_err_with(|| format!("read header of {path:?}"))?
        else {
            bail!("expected a vlean header in {path:?}");
        };
        ensure!(
            !publication_only || kind == Kind::Publication,
            "rearrange expects a publication"
        );
        ensure!(
            kind != Kind::Claim,
            "inspect expects a publication or declaration list"
        );
        let input = wire::expanded_list_for_output(path, bases, output)?;
        ensure!(
            input.after == after,
            "input root changed while reading {path:?}"
        );

        let mut sets = Vec::new();
        let mut nodes: Vec<Node> = Vec::new();
        let mut stack: Vec<usize> = Vec::new();
        let mut leaf_records = Vec::new();
        // The resolver emits a single explicit postorder tree, including implicit list joins.
        for (index, record) in input.records().iter().enumerate().skip(1) {
            let id = nodes.len();
            let (tree, children) = match record {
                Record::Set { axioms, .. } => {
                    sets.push(h::axiom_set(
                        &axioms
                            .iter()
                            .map(|axiom| axiom.digest())
                            .collect::<Vec<_>>(),
                    )?);
                    continue;
                }
                Record::Leaf {
                    address, info, set, ..
                } => {
                    leaf_records.push(index);
                    let core = h::core(&address.digest(), &info.digest(), &sets[*set]);
                    (
                        Subtree {
                            root: h::leaf(&core).into(),
                            declarations: 1,
                            height: 0,
                        },
                        None,
                    )
                }
                Record::Empty {} => (Subtree::empty(), None),
                Record::Node {} => {
                    let right = stack.pop().ok_or_eyre("missing right subtree")?;
                    let left = stack.pop().ok_or_eyre("missing left subtree")?;
                    let tree = Subtree::branch(nodes[left].tree, nodes[right].tree)?;
                    nodes[left].parent = Some((id, false));
                    nodes[right].parent = Some((id, true));
                    (tree, Some([left, right]))
                }
                _ => bail!("expected an expanded layout"),
            };
            nodes.push(Node {
                tree,
                parent: None,
                children,
                first: children.map_or(id, |[left, _]| nodes[left].first),
                leaf_end: leaf_records.len(),
            });
            stack.push(id);
        }
        ensure!(
            stack.len() == 1 && nodes[stack[0]].tree.root == after,
            "expanded layout root mismatch"
        );
        Ok(Self {
            input,
            nodes,
            leaf_records,
            before,
        })
    }

    fn root(&self) -> usize {
        self.nodes.len() - 1
    }

    pub fn tree(&self) -> Subtree {
        self.nodes[self.root()].tree
    }

    fn leaf_name(&self, occurrence: usize) -> &str {
        let Record::Leaf { name, .. } = &self.input.records()[self.leaf_records[occurrence]] else {
            unreachable!("leaf index must refer to a leaf record");
        };
        name
    }

    // Visit the leftmost occurrence first, retaining only the pending branches.
    fn preorder(&self, limit: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut stack = vec![(self.root(), 0)];
        std::iter::from_fn(move || {
            let (id, depth) = stack.pop()?;
            if let Some([left, right]) = self.nodes[id].children.filter(|_| depth < limit) {
                stack.extend([(right, depth + 1), (left, depth + 1)]);
            }
            Some((id, depth))
        })
    }

    pub fn inspect(&self, depth: Option<usize>) -> impl Iterator<Item = Inspection<'_>> + '_ {
        let mut path = String::new();
        self.preorder(depth.unwrap_or(usize::MAX))
            .map(move |(id, depth)| {
                let node = &self.nodes[id];
                if let Some((_, right)) = node.parent {
                    path.truncate(depth - 1);
                    path.push(if right { 'R' } else { 'L' });
                }
                // The subtree's leaves occupy a contiguous range in left-to-right order.
                let (first_name, last_name) = if node.tree.declarations == 0 {
                    (None, None)
                } else {
                    (
                        Some(self.leaf_name(node.leaf_end - node.tree.declarations)),
                        Some(self.leaf_name(node.leaf_end - 1)),
                    )
                };
                Inspection {
                    path: if path.is_empty() {
                        ".".into()
                    } else {
                        path.clone()
                    },
                    tree: node.tree,
                    first_name,
                    last_name,
                }
            })
    }

    fn locate(&self, path: &str) -> Result<usize> {
        ensure!(
            valid_path(path),
            "invalid subtree path {path:?}; use '.' or a sequence of L and R"
        );
        let mut id = self.root();
        if path != "." {
            for side in path.bytes() {
                let children = self.nodes[id].children.ok_or_else(|| {
                    eyre::eyre!("subtree path {path:?} continues past a terminal node")
                })?;
                id = children[usize::from(side == b'R')];
            }
        }
        Ok(id)
    }

    // Resolve against the very same expanded tree used to build the witness.
    // Keep an index only for requested keys, even for large libraries.
    fn prune(&self, selectors: &[Selector]) -> Result<Plan> {
        #[derive(Clone, Copy, Eq, PartialEq, Hash)]
        enum Key<'a> {
            Name(&'a str),
            Address(Hex),
            Leaf(Hex),
        }
        let keys: Vec<_> = selectors
            .iter()
            .map(|s| match s {
                Selector::Name(name) => Key::Name(name),
                Selector::Address(address) => Key::Address(*address),
                Selector::Core(core) => Key::Leaf(h::leaf(&core.digest()).into()),
            })
            .collect();
        let mut matches: HashMap<_, Option<(usize, usize)>> =
            keys.iter().copied().map(|key| (key, None)).collect();
        for (id, depth) in self.preorder(usize::MAX) {
            let node = &self.nodes[id];
            if node.children.is_some() || node.tree.declarations == 0 {
                continue;
            }
            let record = self.leaf_records[node.leaf_end - 1];
            let Record::Leaf { name, address, .. } = &self.input.records()[record] else {
                unreachable!()
            };
            for key in [
                Key::Name(name),
                Key::Address(*address),
                Key::Leaf(node.tree.root),
            ] {
                if let Some(slot) = matches.get_mut(&key) {
                    let best = slot.get_or_insert((id, depth));
                    ensure!(
                        self.nodes[best.0].tree.root == node.tree.root,
                        "ambiguous selector for {name:?} (address={address}), select by core instead"
                    );
                    if depth < best.1 {
                        *best = (id, depth);
                    }
                }
            }
        }
        let ids = keys
            .iter()
            .zip(selectors)
            .map(|(key, selector)| {
                matches[key]
                    .map(|(id, _)| id)
                    .ok_or_else(|| eyre::eyre!("no declaration matches {selector}"))
            })
            .collect::<Result<Vec<_>>>()?;
        let expr = expression::selected(&ids)?;
        let mut plan = self.plan_tree(&expr, &BTreeMap::new())?;
        for id in ids {
            let node = &self.nodes[id];
            let record = self.leaf_records[node.leaf_end - 1];
            let Record::Leaf { name, address, .. } = &self.input.records()[record] else {
                unreachable!()
            };
            plan.report.selected.push(Selection {
                name: name.clone(),
                address: *address,
                root: node.tree.root,
            });
        }
        Ok(plan)
    }

    fn opening(&self, mut id: usize) -> Result<Vec<Level>> {
        let mut path = Vec::new();
        while let Some((parent, current_on_right)) = self.nodes[id].parent {
            ensure!(
                path.len() < MAX_OPENING_DEPTH,
                "subtree opening exceeds {MAX_OPENING_DEPTH} levels"
            );
            let sibling = self.nodes[parent].children.unwrap()[usize::from(!current_on_right)];
            path.push(Level {
                sibling: self.nodes[sibling].tree.root.digest(),
                current_on_right,
            });
            id = parent;
        }
        Ok(path)
    }

    fn names(&self, bindings: BTreeMap<String, Binding>) -> Result<BTreeMap<String, usize>> {
        let mut digests = HashMap::new();
        for binding in bindings.values() {
            if let Binding::Digest { digest } = binding {
                digests.insert(*digest, None);
            }
        }
        if !digests.is_empty() {
            for (id, depth) in self.preorder(usize::MAX) {
                if let Some(best) = digests.get_mut(&self.nodes[id].tree.root) {
                    if best.is_none_or(|(_, other)| depth < other) {
                        *best = Some((id, depth));
                    }
                }
            }
        }
        bindings
            .into_iter()
            .map(|(name, binding)| {
                ensure!(valid_name(&name), "invalid subtree name {name:?}");
                let id = match binding {
                    Binding::Short(path) | Binding::Path { path } => self.locate(&path),
                    Binding::Digest { digest } => digests[&digest]
                        .map(|(id, _)| id)
                        .ok_or_else(|| eyre::eyre!("subtree digest {digest} is absent from input")),
                }
                .wrap_err_with(|| format!("recipe subtree @{name}"))?;
                Ok((name, id))
            })
            .collect()
    }

    /// Check the recipe and expression syntax before expanding a potentially large publication.
    pub fn plan(
        input: &Path,
        bases: &[PathBuf],
        output: Option<&Path>,
        source: Source<'_>,
    ) -> Result<(Self, Plan)> {
        let recipe;
        let (tree, bindings) = match source {
            Source::Prune(selectors) => {
                let layout = Self::read(input, bases, output, true)?;
                let plan = layout.prune(selectors)?;
                return Ok((layout, plan));
            }
            Source::Tree(tree) => (tree, BTreeMap::new()),
            Source::Recipe(path) => {
                recipe =
                    serde_json::from_reader::<_, Recipe>(BufReader::new(wire::open_input(path)?))
                        .wrap_err_with(|| format!("read recipe {path:?}"))?;
                ensure!(
                    recipe.version == 1,
                    "unsupported recipe version {}",
                    recipe.version
                );
                (recipe.tree.as_str(), recipe.subtrees)
            }
        };
        let expr = expression::parse(tree)?;
        let layout = Self::read(input, bases, output, true)?;
        let plan = layout.plan_tree(&expr, &layout.names(bindings)?)?;
        Ok((layout, plan))
    }

    fn plan_tree(&self, expr: &[Expr<'_>], names: &BTreeMap<String, usize>) -> Result<Plan> {
        let mut pending = vec![(expr.len() - 1, false)];
        let mut items = Vec::with_capacity(expr.len());
        let mut stack: Vec<Subtree> = Vec::new();
        let mut selected = Vec::new();
        let mut path_rows = 0;
        let mut opening_depth = 0;
        while let Some((id, exit)) = pending.pop() {
            let (item, tree) = match expr[id] {
                Expr::Branch(_) if exit => {
                    let right = stack.pop().unwrap();
                    let left = stack.pop().unwrap();
                    (Item::Branch, Subtree::branch(left, right)?)
                }
                Expr::Branch([left, right]) => {
                    pending.extend([(id, true), (right, false), (left, false)]);
                    continue;
                }
                Expr::Empty => (Item::Empty, Subtree::empty()),
                ref selector => {
                    let id = match selector {
                        Expr::Leaf(id) => *id,
                        Expr::Path(path) => self.locate(path)?,
                        Expr::Name(name) => *names
                            .get(*name)
                            .ok_or_else(|| eyre::eyre!("unknown recipe subtree @{name}"))?,
                        _ => unreachable!(),
                    };
                    let node = &self.nodes[id];
                    let path = self.opening(id)?;
                    path_rows += path.len() + 1;
                    ensure!(
                        path_rows <= MAX_PATH_ROWS,
                        "rearrangement exceeds the path table limit of {MAX_PATH_ROWS} rows"
                    );
                    opening_depth = opening_depth.max(path.len());
                    selected.push((node.leaf_end - node.tree.declarations, node.leaf_end));
                    (
                        Item::Open {
                            source: id,
                            root: node.tree.root,
                            path,
                        },
                        node.tree,
                    )
                }
            };
            items.push(item);
            stack.push(tree);
        }
        let source = self.nodes[self.root()].tree;
        let target = stack.pop().unwrap();
        let selected_subtrees = selected.len();
        // Each source occurrence is kept once if covered by any selected subtree.
        // Selecting overlaps or the same subtree repeatedly adds extra copies.
        selected.sort_unstable();
        let mut kept = 0;
        let mut end = 0;
        for (start, stop) in selected {
            kept += stop.saturating_sub(start.max(end));
            end = end.max(stop);
        }
        Ok(Plan {
            report: Report {
                before: self.before,
                input: source,
                output: target,
                selected_subtrees,
                selected: Vec::new(),
                removed: source.declarations - kept,
                duplicated: target.declarations - kept,
                rearrange_items: items.len(),
                path_rows,
                opening_depth,
                capacity_check: "item_and_path_limits",
                publishable: target.declarations != 0,
            },
            items,
        })
    }
}

#[derive(Serialize)]
pub struct Inspection<'a> {
    pub path: String,
    #[serde(flatten)]
    pub tree: Subtree,
    pub first_name: Option<&'a str>,
    pub last_name: Option<&'a str>,
}

pub enum Source<'a> {
    Tree(&'a str),
    Recipe(&'a Path),
    Prune(&'a [Selector]),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Recipe {
    version: u32,
    #[serde(default, deserialize_with = "read_bindings")]
    subtrees: BTreeMap<String, Binding>,
    tree: String,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Binding {
    Short(String),
    Path { path: String },
    Digest { digest: Hex },
}

fn read_bindings<'de, D: serde::Deserializer<'de>>(
    de: D,
) -> std::result::Result<BTreeMap<String, Binding>, D::Error> {
    use serde::de::{Error, MapAccess, Visitor};

    struct Bindings;

    impl<'de> Visitor<'de> for Bindings {
        type Value = BTreeMap<String, Binding>;

        fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.write_str("an object of uniquely named subtrees")
        }

        fn visit_map<A: MapAccess<'de>>(
            self,
            mut entries: A,
        ) -> std::result::Result<Self::Value, A::Error> {
            let mut bindings = BTreeMap::new();
            while let Some((name, binding)) = entries.next_entry::<String, Binding>()? {
                match bindings.entry(name) {
                    std::collections::btree_map::Entry::Vacant(slot) => {
                        slot.insert(binding);
                    }
                    std::collections::btree_map::Entry::Occupied(slot) => {
                        return Err(A::Error::custom(format!(
                            "duplicate subtree {:?}",
                            slot.key()
                        )));
                    }
                }
            }
            Ok(bindings)
        }
    }

    de.deserialize_map(Bindings)
}

/// Postorder items ready for the Rearrange witness. Source indices also identify
/// the subtrees to copy into the expanded output layout.
pub enum Item {
    Empty,
    Open {
        source: usize,
        root: Hex,
        path: Vec<Level>,
    },
    Branch,
}

pub struct Plan {
    pub report: Report,
    pub items: Vec<Item>,
}

#[derive(Serialize)]
pub struct Selection {
    pub name: String,
    pub address: Hex,
    pub root: Hex,
}

#[derive(Serialize)]
pub struct Report {
    pub before: Hex,
    pub input: Subtree,
    pub output: Subtree,
    pub selected_subtrees: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub selected: Vec<Selection>,
    pub removed: usize,
    pub duplicated: usize,
    pub rearrange_items: usize,
    pub path_rows: usize,
    pub opening_depth: usize,
    pub capacity_check: &'static str,
    /// Whether the wire format can represent this layout. Proving also checks the full trace.
    pub publishable: bool,
}
