//! Builds hash witnesses from the normalized certificate. The AIRs check all
//! Poseidon2 computations and bindings independently.

use eyre::{ensure, eyre, Result};
use rustc_hash::{FxHashMap, FxHashSet};
use vlean_cert::{ArrayNode, Certificate, ExprNode, Field, Id, LevelNode, SlotKind, SlotRole};
use vlean_hash::{self as hash, AddrInfo, Digest};

use crate::normalize::digest;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Node {
    Expr(Id),
    Level(Id),
    Levels(Id),
    Address(Id),
}

pub(crate) struct Hashes<'a> {
    pub cert: &'a Certificate,
    pub values: FxHashMap<Node, Digest>,
    pub chains: FxHashMap<Id, Digest>,
    pub declarations: FxHashMap<Id, AddrInfo>,
}

impl<'a> Hashes<'a> {
    pub fn build(cert: &'a Certificate) -> Result<Self> {
        let mut roots = Vec::new();
        let mut values = FxHashMap::default();
        for import in &cert.imports {
            let slot = &cert.slots.rows[import.slot as usize].node;
            ensure!(
                slot.role == SlotRole::Imported,
                "import row names a non-imported slot"
            );
            ensure!(
                values
                    .insert(Node::Address(import.slot), digest(import.address)?)
                    .is_none(),
                "duplicate import slot"
            );
            if import.bind_type {
                roots.push(Node::Expr(slot.ty));
            }
            if import.bind_value {
                roots
                    .push(Node::Expr(slot.value.ok_or_else(|| {
                        eyre!("import value binding lacks expression")
                    })?));
            }
        }
        for (id, row) in cert.slots.rows.iter().enumerate() {
            if row.node.role != SlotRole::Imported {
                roots.push(Node::Address(id as Id));
            } else {
                ensure!(
                    values.contains_key(&Node::Address(id as Id)),
                    "slot lacks import opening"
                );
            }
        }
        for rule in &cert.rules {
            let (key, node): (_, fn(Id) -> Node) = match rule.rule.as_str() {
                "digest" => ("e", Node::Expr),
                "ldigest" => ("l", Node::Level),
                "ladigest" => ("us", Node::Levels),
                _ => continue,
            };
            let Field::Integer(id) = rule.fields[key] else {
                unreachable!()
            };
            roots.push(node(id));
        }
        let mut hashes = Self {
            cert,
            values,
            chains: FxHashMap::default(),
            declarations: FxHashMap::default(),
        };
        for root in roots {
            hashes.compute(root)?;
        }
        Ok(hashes)
    }

    fn expr(&self, id: Id) -> &ExprNode {
        &self.cert.stores.expressions.rows[(id / 4) as usize]
            .node
            .node
    }
    fn level(&self, id: Id) -> &LevelNode {
        &self.cert.stores.levels.rows[id as usize].node.node
    }
    fn levels(&self, id: Id) -> &vlean_cert::LevelArray {
        &self.cert.stores.level_arrays.rows[id as usize].node
    }

    fn compute(&mut self, root: Node) -> Result<()> {
        let mut stack = vec![(root, false)];
        let mut active = FxHashSet::default();
        while let Some((node, expanded)) = stack.pop() {
            if expanded {
                let value = self.combine(node)?;
                self.values.insert(node, value);
                active.remove(&node);
            } else if !self.values.contains_key(&node) {
                ensure!(
                    active.insert(node),
                    "cyclic digest dependencies at {node:?}"
                );
                stack.push((node, true));
                stack.extend(self.children(node)?.into_iter().map(|child| (child, false)));
            }
        }
        Ok(())
    }

    fn children(&self, node: Node) -> Result<Vec<Node>> {
        Ok(match node {
            Node::Address(id) => {
                let slot = &self.cert.slots.rows[id as usize].node;
                let mut children = vec![Node::Expr(slot.ty)];
                if matches!(slot.kind, SlotKind::Definition | SlotKind::Opaque) {
                    children
                        .push(Node::Expr(slot.value.ok_or_else(|| {
                            eyre!("admitted definition or opaque lacks value")
                        })?));
                }
                children
            }
            Node::Expr(id) => match *self.expr(id) {
                ExprNode::Bvar { .. } => vec![],
                ExprNode::Fvar { .. } => {
                    return Err(eyre!("free variable has no expression digest"))
                }
                ExprNode::Sort { level } => vec![Node::Level(level)],
                ExprNode::Const { slot, levels } => vec![Node::Address(slot), Node::Levels(levels)],
                ExprNode::App { function, argument } => {
                    vec![Node::Expr(function), Node::Expr(argument)]
                }
                ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                    vec![Node::Expr(domain), Node::Expr(body)]
                }
                ExprNode::Let { ty, value, body } => {
                    vec![Node::Expr(ty), Node::Expr(value), Node::Expr(body)]
                }
            },
            Node::Level(id) => match *self.level(id) {
                LevelNode::Zero | LevelNode::Param { .. } => vec![],
                LevelNode::Succ { level } => vec![Node::Level(level)],
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                    vec![Node::Level(left), Node::Level(right)]
                }
            },
            Node::Levels(id) => match self.levels(id).node {
                ArrayNode::Nil => vec![],
                ArrayNode::Snoc { prefix, entry } => vec![Node::Levels(prefix), Node::Level(entry)],
            },
        })
    }

    fn combine(&mut self, node: Node) -> Result<Digest> {
        let e = |id| &self.values[&Node::Expr(id)];
        let l = |id| &self.values[&Node::Level(id)];
        Ok(match node {
            Node::Address(id) => {
                let slot = &self.cert.slots.rows[id as usize].node;
                let name = digest(slot.name)?;
                let ty = e(slot.ty);
                let val = || e(slot.value.expect("expanded admitted body"));
                let addr = match slot.kind {
                    SlotKind::Axiom => hash::axiom(slot.u, &name, ty)?,
                    SlotKind::Definition => hash::definition(slot.u, &name, ty, val())?,
                    SlotKind::Theorem => hash::theorem(slot.u, &name, ty)?,
                    SlotKind::Opaque => hash::opaque(slot.u, &name, ty, val())?,
                    _ => return Err(eyre!("admission of an import-only declaration")),
                };
                self.declarations.insert(id, addr);
                addr.address
            }
            Node::Expr(id) => match *self.expr(id) {
                ExprNode::Bvar { index } => hash::expr_bvar(index)?,
                ExprNode::Fvar { .. } => unreachable!(),
                ExprNode::Sort { level } => hash::expr_sort(l(level)),
                ExprNode::Const { slot, levels } => hash::expr_const(
                    &self.values[&Node::Address(slot)],
                    &self.values[&Node::Levels(levels)],
                ),
                ExprNode::App { function, argument } => hash::expr_app(e(function), e(argument)),
                ExprNode::Lam { domain, body } => hash::expr_lam(e(domain), e(body)),
                ExprNode::Pi { domain, body } => hash::expr_pi(e(domain), e(body)),
                ExprNode::Let { ty, value, body } => hash::expr_let(e(ty), e(value), e(body)),
            },
            Node::Level(id) => match *self.level(id) {
                LevelNode::Zero => hash::level_zero(),
                LevelNode::Param { index } => hash::level_param(index)?,
                LevelNode::Succ { level } => hash::level_succ(l(level)),
                LevelNode::Max { left, right } => hash::level_max(l(left), l(right)),
                LevelNode::Imax { left, right } => hash::level_imax(l(left), l(right)),
            },
            Node::Levels(id) => {
                let node = self.levels(id);
                let chain = match node.node {
                    ArrayNode::Nil => hash::ZERO,
                    ArrayNode::Snoc { prefix, entry } => {
                        let item = *l(entry);
                        if self.levels(prefix).len == 0 {
                            item
                        } else {
                            hash::compress(&self.chains[&prefix], &item)
                        }
                    }
                };
                let result = hash::hash_tagged(hash::tag::LEVEL_LIST, &[node.len], &[chain])?;
                self.chains.insert(id, chain);
                result
            }
        })
    }
}
