//! Builds hash witnesses from the normalized certificate. The AIRs check all
//! Poseidon2 computations and bindings independently.

use eyre::{ensure, eyre, Result};
use rustc_hash::{FxHashMap, FxHashSet};
use vlean_cert::{ArrayNode, Certificate, ExprNode, Field, Id, LevelNode, SlotKind, SlotRole};
use vlean_hash::{self as hash, AddrInfo, Digest};

use crate::normalize::digest;

mod direct;
pub(crate) use direct::DirectBlock;
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Node {
    Expr(Id),
    Level(Id),
    Levels(Id),
    Address(Id),
    BlockExpr(Id, Id),
}

pub(crate) struct Hashes<'a> {
    pub cert: &'a Certificate,
    pub values: FxHashMap<Node, Digest>,
    pub chains: FxHashMap<Id, Digest>,
    pub declarations: FxHashMap<Id, AddrInfo>,
    pub direct: Vec<DirectBlock>,
    pub block_indices: FxHashMap<(Id, Id), Option<u64>>,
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
        let mut empty_blocks = Vec::new();
        for rule in &cert.rules {
            let (key, node): (_, fn(Id) -> Node) = match rule.rule.as_str() {
                "digest" => ("e", Node::Expr),
                "ldigest" => ("l", Node::Level),
                "ladigest" => ("us", Node::Levels),
                "bldigest" => {
                    let (Field::Integer(block), Field::Integer(expr)) =
                        (&rule.fields["block"], &rule.fields["e"])
                    else {
                        unreachable!("normalized block digest fields");
                    };
                    roots.push(Node::BlockExpr(*block, *expr));
                    continue;
                }
                "adm-empty" => {
                    let member = |name: &str| match rule.fields[name] {
                        Field::Integer(id) => id,
                        _ => unreachable!("normalized slot field"),
                    };
                    empty_blocks.push((member("c"), member("r")));
                    continue;
                }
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
            direct: Vec::new(),
            block_indices: FxHashMap::default(),
        };
        for &(c, r) in &empty_blocks {
            let slot = &cert.slots.rows[c as usize].node;
            let ty = Node::Expr(slot.ty);
            hashes.compute(ty)?;
            let [ind, rec] =
                hash::empty_inductive_addresses(slot.u, digest(slot.name)?, hashes.values[&ty])?;
            for (id, address) in [(c, ind), (r, rec)] {
                ensure!(
                    hashes.values.insert(Node::Address(id), address).is_none(),
                    "duplicate constructor-free member slot"
                );
            }
        }
        for (c, r) in empty_blocks {
            let ind_slot = &cert.slots.rows[c as usize].node;
            let rec_slot = &cert.slots.rows[r as usize].node;
            let ind_ty = Node::Expr(ind_slot.ty);
            let rec_ty = Node::Expr(rec_slot.ty);
            hashes.compute(rec_ty)?;
            let ind = hash::inductive_info(ind_slot.u, 0, 0, 0, false, &hashes.values[&ind_ty])?;
            let rec = hash::recursor_info(&hash::RecursorInfo {
                u: rec_slot.u,
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                k: false,
                ty: hashes.values[&rec_ty],
                rules: vec![],
            })?;
            for (id, info) in [(c, ind), (r, rec)] {
                hashes.declarations.insert(
                    id,
                    AddrInfo {
                        address: hashes.values[&Node::Address(id)],
                        info,
                    },
                );
            }
        }
        let mut direct_rows: Vec<_> = cert
            .rules
            .iter()
            .enumerate()
            .filter(|(_, row)| {
                matches!(
                    row.rule.as_str(),
                    "adm-direct" | "adm-direct-prop" | "adm-family"
                )
            })
            .collect();
        direct_rows.sort_unstable_by_key(|(index, row)| (row.rank, *index));
        let mut blocks = Vec::with_capacity(direct_rows.len());
        let mut field_ranks = FxHashMap::default();
        for row in cert.rules.iter().filter(|row| row.rule == "ctor-field") {
            let id = |key| match row.fields[key] {
                Field::Integer(id) => id,
                _ => unreachable!("normalized field evidence"),
            };
            let rank = row.rank.expect("ranked field evidence");
            field_ranks
                .entry((id("c"), id("k"), id("A")))
                .and_modify(|previous: &mut u64| *previous = (*previous).min(rank))
                .or_insert(rank);
        }
        for (index, row) in direct_rows {
            if row.rule == "adm-family" {
                hashes.family_block(row)?;
            } else {
                let block = DirectBlock::open(&mut hashes, row, &field_ranks)?;
                blocks.push((index, block));
            }
        }
        blocks.sort_unstable_by_key(|(index, _)| *index);
        hashes.direct = blocks.into_iter().map(|(_, block)| block).collect();
        for (id, row) in cert.slots.rows.iter().enumerate() {
            if row.node.role != SlotRole::Imported {
                roots.push(Node::Address(id as Id));
            } else {
                ensure!(
                    hashes.values.contains_key(&Node::Address(id as Id)),
                    "slot lacks import opening"
                );
            }
        }
        for root in roots {
            hashes.compute(root)?;
        }
        Ok(hashes)
    }

    fn family_block(&mut self, row: &vlean_cert::RuleInstance) -> Result<()> {
        let field = |name: &str| match row.fields[name] {
            Field::Integer(id) => id,
            _ => unreachable!("normalized family field"),
        };
        let (c, k, r, block) = (field("c"), field("k"), field("r"), field("block"));
        let slot = |id: Id| self.cert.slots.rows[id as usize].node.clone();
        let (ind, ctor, rec) = (slot(c), slot(k), slot(r));
        self.compute(Node::BlockExpr(block, ind.ty))?;
        self.compute(Node::BlockExpr(block, ctor.ty))?;
        let ty = self.values[&Node::BlockExpr(block, ind.ty)];
        let ctor_ty = self.values[&Node::BlockExpr(block, ctor.ty)];
        let array_len = |key| {
            self.cert.stores.expression_arrays.rows[field(key) as usize]
                .node
                .len
        };
        let (params, indices, fields) = (
            array_len("params"),
            array_len("indices"),
            array_len("fields"),
        );
        let root = hash::block_address(
            ind.u,
            params,
            &[hash::IndSpec {
                name: digest(ind.name)?,
                ty,
                ctors: vec![(digest(ctor.name)?, ctor_ty)],
            }],
        )?;
        for (id, role) in [(c, 0), (k, 1), (r, 2)] {
            let address = hash::member_address(&root, role, 0, 0)?;
            ensure!(
                self.values.insert(Node::Address(id), address).is_none(),
                "duplicate inductive member slot"
            );
        }
        for expr in [ind.ty, ctor.ty, rec.ty, field("rhs")] {
            self.compute(Node::Expr(expr))?;
        }
        let expr = |id| self.values[&Node::Expr(id)];
        let is_rec = array_len("hyps") > 0;
        let ind_info = hash::inductive_info(ind.u, params, indices, 1, is_rec, &expr(ind.ty))?;
        let ctor_info = hash::constructor_info(ctor.u, params, fields, &expr(ctor.ty))?;
        let rec_info = hash::recursor_info(&hash::RecursorInfo {
            u: rec.u,
            num_params: params,
            num_indices: indices,
            num_motives: 1,
            num_minors: 1,
            k: field("has_k") == 1,
            ty: expr(rec.ty),
            rules: vec![hash::RecRule {
                ctor: self.values[&Node::Address(k)],
                nfields: fields,
                rhs: expr(field("rhs")),
            }],
        })?;
        for (id, info) in [(c, ind_info), (k, ctor_info), (r, rec_info)] {
            self.declarations.insert(
                id,
                AddrInfo {
                    address: self.values[&Node::Address(id)],
                    info,
                },
            );
        }
        Ok(())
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

    fn children(&mut self, node: Node) -> Result<Vec<Node>> {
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
            Node::BlockExpr(block, expr) => match *self.expr(expr) {
                ExprNode::Const { slot, levels } => {
                    let index = self.block_index(block, slot)?;
                    vec![if index.is_some() {
                        Node::Levels(levels)
                    } else {
                        Node::Expr(expr)
                    }]
                }
                ExprNode::App { function, argument } => vec![
                    Node::BlockExpr(block, function),
                    Node::BlockExpr(block, argument),
                ],
                ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                    vec![Node::BlockExpr(block, domain), Node::BlockExpr(block, body)]
                }
                ExprNode::Let { ty, value, body } => vec![
                    Node::BlockExpr(block, ty),
                    Node::BlockExpr(block, value),
                    Node::BlockExpr(block, body),
                ],
                _ => vec![Node::Expr(expr)],
            },
        })
    }

    fn block_index(&mut self, mut block: Id, slot: Id) -> Result<Option<u64>> {
        let mut pending = Vec::new();
        let mut index = loop {
            if let Some(&index) = self.block_indices.get(&(block, slot)) {
                break index;
            }
            let array = &self.cert.stores.expression_arrays.rows[block as usize].node;
            let ArrayNode::Snoc { prefix, entry } = array.node else {
                self.block_indices.insert((block, slot), None);
                break None;
            };
            ensure!(prefix < block, "non-earlier block type array prefix");
            let found =
                matches!(*self.expr(entry), ExprNode::Const { slot: member, .. } if member == slot);
            pending.push((block, found, array.len.saturating_sub(1)));
            block = prefix;
        };
        for (cell, found, offset) in pending.into_iter().rev() {
            index = index.or(found.then_some(offset));
            self.block_indices.insert((cell, slot), index);
        }
        Ok(index)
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
                    _ => return Err(eyre!("missing inductive admission for slot {id}")),
                };
                self.declarations.insert(id, addr);
                addr.address
            }
            Node::BlockExpr(block, id) => {
                let digest = |e| &self.values[&Node::BlockExpr(block, e)];
                match *self.expr(id) {
                    ExprNode::Const { slot, levels } => {
                        if let Some(index) = self.block_indices[&(block, slot)] {
                            hash::expr_self(index, &self.values[&Node::Levels(levels)])?
                        } else {
                            *e(id)
                        }
                    }
                    ExprNode::App { function, argument } => {
                        hash::expr_app(digest(function), digest(argument))
                    }
                    ExprNode::Lam { domain, body } => hash::expr_lam(digest(domain), digest(body)),
                    ExprNode::Pi { domain, body } => hash::expr_pi(digest(domain), digest(body)),
                    ExprNode::Let { ty, value, body } => {
                        hash::expr_let(digest(ty), digest(value), digest(body))
                    }
                    _ => *e(id),
                }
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
