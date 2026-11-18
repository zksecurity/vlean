use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Universe {
    Zero,
    Param(u64),
    Succ(usize),
    Max(usize, usize),
    Imax(usize, usize),
}

struct Normalized {
    nodes: Vec<(Universe, bool)>,
    index: FxHashMap<Universe, usize>,
    levels: FxHashMap<Id, usize>,
}

impl Normalized {
    fn insert(&mut self, node: Universe) -> usize {
        if let Some(&id) = self.index.get(&node) {
            return id;
        }
        let positive = match node {
            Universe::Zero | Universe::Param(_) => false,
            Universe::Succ(_) => true,
            Universe::Max(a, b) => self.nodes[a].1 || self.nodes[b].1,
            Universe::Imax(_, b) => self.nodes[b].1,
        };
        let id = self.nodes.len();
        self.nodes.push((node, positive));
        self.index.insert(node, id);
        id
    }

    fn offset(&self, mut id: usize) -> (usize, usize) {
        let mut depth = 0;
        while let Universe::Succ(inner) = self.nodes[id].0 {
            id = inner;
            depth += 1;
        }
        (id, depth)
    }

    fn max(&mut self, a: usize, b: usize) -> usize {
        if a == b || b == 0 || matches!(self.nodes[a].0, Universe::Max(x, y) if x == b || y == b) {
            return a;
        }
        if a == 0 || matches!(self.nodes[b].0, Universe::Max(x, y) if x == a || y == a) {
            return b;
        }
        let (base_a, depth_a) = self.offset(a);
        let (base_b, depth_b) = self.offset(b);
        if base_a == base_b {
            return if depth_a >= depth_b { a } else { b };
        }
        self.insert(Universe::Max(a, b))
    }

    fn level(&mut self, stores: &Stores<'_>, root: Id) -> Result<usize> {
        let mut pending = vec![(root, false)];
        while let Some((id, ready)) = pending.pop() {
            if self.levels.contains_key(&id) {
                continue;
            }
            let node = stores.levels.get(id)?.node.clone();
            if !ready {
                pending.push((id, true));
                match node {
                    LevelNode::Succ { level } => pending.push((level, false)),
                    LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                        pending.extend([(left, false), (right, false)]);
                    }
                    _ => (),
                }
                continue;
            }
            let out = match node {
                LevelNode::Zero => 0,
                LevelNode::Param { index } => self.insert(Universe::Param(index)),
                LevelNode::Succ { level } => self.insert(Universe::Succ(self.levels[&level])),
                LevelNode::Max { left, right } => self.max(self.levels[&left], self.levels[&right]),
                LevelNode::Imax { left, right } => {
                    let (a, b) = (self.levels[&left], self.levels[&right]);
                    if self.nodes[b].1 {
                        self.max(a, b)
                    } else if b == 0 || a == 0 || a == b || self.nodes[a].0 == Universe::Succ(0) {
                        b
                    } else {
                        self.insert(Universe::Imax(a, b))
                    }
                }
            };
            self.levels.insert(id, out);
        }
        Ok(self.levels[&root])
    }

    fn arrays(&mut self, stores: &Stores<'_>, mut a: Id, mut b: Id) -> Result<()> {
        loop {
            let left = &stores.level_arrays.get(a)?.node;
            let right = &stores.level_arrays.get(b)?.node;
            match (left, right) {
                (ArrayNode::Nil, ArrayNode::Nil) => return Ok(()),
                (
                    ArrayNode::Snoc {
                        prefix: x,
                        entry: l,
                    },
                    ArrayNode::Snoc {
                        prefix: y,
                        entry: r,
                    },
                ) => {
                    require(
                        self.level(stores, *l)? == self.level(stores, *r)?,
                        "nested specialization changed a constant universe",
                    )?;
                    (a, b) = (*x, *y);
                }
                _ => {
                    return Err(Error(
                        "nested specialization changed a universe array length".into(),
                    ))
                }
            }
        }
    }
}

pub(super) fn check(stores: &Stores<'_>, raw: Id, specialized: Id) -> Result<()> {
    let mut normalized = Normalized {
        nodes: vec![(Universe::Zero, false)],
        index: FxHashMap::from_iter([(Universe::Zero, 0)]),
        levels: FxHashMap::default(),
    };
    let mut seen = FxHashSet::default();
    let mut pending = vec![(raw, specialized)];
    while let Some((a, b)) = pending.pop() {
        if a == b || !seen.insert((a, b)) {
            continue;
        }
        use ExprNode::*;
        let left = &stores.expressions.get(a)?.node;
        let right = &stores.expressions.get(b)?.node;
        match (left, right) {
            (Sort { level: a }, Sort { level: b }) => {
                require(
                    normalized.level(stores, *a)? == normalized.level(stores, *b)?,
                    "nested specialization changed a sort universe",
                )?;
            }
            (Const { slot: a, levels: x }, Const { slot: b, levels: y }) if a == b => {
                normalized.arrays(stores, *x, *y)?;
            }
            (
                App {
                    function: a,
                    argument: b,
                },
                App {
                    function: x,
                    argument: y,
                },
            )
            | (Pi { domain: a, body: b }, Pi { domain: x, body: y })
            | (Lam { domain: a, body: b }, Lam { domain: x, body: y }) => {
                pending.extend([(*a, *x), (*b, *y)])
            }
            (
                Let {
                    ty: a,
                    value: b,
                    body: c,
                },
                Let {
                    ty: x,
                    value: y,
                    body: z,
                },
            ) => {
                pending.extend([(*a, *x), (*b, *y), (*c, *z)]);
            }
            (
                Proj {
                    structure: a,
                    index: i,
                    target: x,
                },
                Proj {
                    structure: b,
                    index: j,
                    target: y,
                },
            ) if a == b && i == j => {
                pending.push((*x, *y));
            }
            _ if left == right => (),
            _ => {
                return Err(Error(
                    "nested specialization changed the expression outside its universes".into(),
                ))
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_cert::{AxiomSet, Certificate, Expression, Level, LevelArray, Row, Slot, Store};

    fn store<T>(nodes: impl IntoIterator<Item = T>) -> Store<T> {
        Store {
            providers: 1,
            rows: nodes
                .into_iter()
                .enumerate()
                .map(|(seq, node)| Row {
                    seq: seq as u64,
                    tag: 0,
                    node,
                })
                .collect(),
        }
    }

    #[test]
    fn only_level_preserving_specializations_are_accepted() {
        let zero = 0;
        let one = 1;
        let u = 2;
        let v = 3;
        let max_ones = 4;
        let imax_one_u = 5;
        let max_uv = 6;
        let repeated_u = 7;
        let succ_u = 8;
        let nodes = [
            (LevelNode::Zero, 0),
            (LevelNode::Succ { level: zero }, 0),
            (LevelNode::Param { index: 0 }, 1),
            (LevelNode::Param { index: 1 }, 2),
            (
                LevelNode::Max {
                    left: one,
                    right: one,
                },
                0,
            ),
            (
                LevelNode::Imax {
                    left: one,
                    right: u,
                },
                1,
            ),
            (LevelNode::Max { left: u, right: v }, 2),
            (
                LevelNode::Max {
                    left: max_uv,
                    right: u,
                },
                2,
            ),
            (LevelNode::Succ { level: u }, 1),
        ];
        let slot = Slot {
            kind: SlotKind::Axiom,
            u: 0,
            ty: zero,
            value: None,
            name: [0; 8],
            ax: 0,
            role: SlotRole::Imported,
        };
        let levels = store(nodes.iter().cloned().map(|(node, lpb)| Level { node, lpb }));
        let expressions = store(
            nodes
                .iter()
                .enumerate()
                .map(|(seq, (_, lpb))| Expression {
                    node: ExprNode::Sort { level: seq as u64 },
                    lbr: 0,
                    fvb: 0,
                    lpb: *lpb,
                    ax: 0,
                })
                .chain((0..2).map(|slot| Expression {
                    node: ExprNode::Const { slot, levels: 0 },
                    lbr: 0,
                    fvb: 0,
                    lpb: 0,
                    ax: 0,
                })),
        );
        let cert = Certificate {
            version: vlean_cert::VERSION,
            slots: store([slot.clone(), slot]),
            stores: vlean_cert::Stores {
                expressions,
                levels,
                expression_arrays: store([]),
                level_arrays: store([LevelArray {
                    node: ArrayNode::Nil,
                    len: 0,
                    lpb: 0,
                }]),
                axiom_sets: vec![AxiomSet {
                    id: 0,
                    digest: hash::to_u32s(&hash::axiom_set(&[]).unwrap()),
                    addresses: Some(vec![]),
                }],
            },
            imports: vec![],
            exports: vec![],
            prims: [0; 8],
            rules: vec![],
        };
        let stores = Stores::new(&cert, 1 << 28).unwrap();
        for (raw, normalized) in [(max_ones, one), (imax_one_u, u), (repeated_u, max_uv)] {
            check(&stores, raw, normalized).unwrap();
        }
        for (raw, changed) in [(max_uv, u), (succ_u, u), (9, 10)] {
            assert!(check(&stores, raw, changed).is_err());
        }
    }
}
