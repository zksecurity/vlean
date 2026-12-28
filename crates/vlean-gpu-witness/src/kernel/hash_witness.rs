//! The AIRs check all Poseidon2 computations and bindings independently of these witnesses.

use eyre::{ensure, eyre, Result};
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use vlean_cert::{
    inductive::{interfaces, Families},
    ArrayNode, Certificate, ExprNode, Field, Id, LevelNode, RuleInstance, SlotKind, SlotRole,
};
use vlean_hash::{self as hash, AddrInfo, Digest};

use super::{interface_stores, normalize::digest, RULE_CHUNK};

mod direct;
pub use direct::DirectBlock;
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Node {
    Expr(Id),
    Open(Id),
    Level(Id),
    Levels(Id),
    Address(Id),
    BlockExpr(Id, Id),
}

pub struct Hashes<'a> {
    pub cert: &'a Certificate,
    pub values: FxHashMap<Node, Digest>,
    pub slot_bounds: FxHashMap<Id, u64>,
    pub chains: FxHashMap<(Id, u64), (Digest, Digest)>,
    pub declarations: FxHashMap<Id, AddrInfo>,
    pub direct: Vec<DirectBlock>,
    pub families: FxHashMap<(Id, u64), FamilyBlock>,
    pub interfaces: std::collections::BTreeMap<u64, interfaces::Group>,
    pub block_indices: FxHashMap<(Id, Id), Option<u64>>,
    /// The rules that [`is_read`] selects, with their positions, in certificate order.
    rules: Vec<(usize, &'a RuleInstance)>,
}

/// Fewest nodes hashed by one task.
const PARALLEL_NODES: usize = 64;

/// The digest of a node, and what else its computation determines.
struct Combined {
    digest: Digest,
    /// Of an address.
    declaration: Option<AddrInfo>,
    /// Of a level list.
    chains: Vec<LevelChain>,
}

/// An entry of [`Hashes::chains`].
type LevelChain = ((Id, u64), (Digest, Digest));

impl From<Digest> for Combined {
    fn from(digest: Digest) -> Self {
        Self {
            digest,
            declaration: None,
            chains: vec![],
        }
    }
}

/// Whether [`Hashes`] reads the rows of a rule, apart from the family members.
fn is_read(rule: &str) -> bool {
    matches!(
        rule,
        "digest"
            | "ldigest"
            | "ladigest"
            | "bldigest"
            | "adm-empty"
            | "adm-direct"
            | "adm-direct-prop"
            | "adm-family-block"
            | "ctor-field"
    ) || rule.starts_with("np-seal-")
        || rule.starts_with("red-iota")
}

pub struct FamilyBlock {
    pub root: Digest,
    pub group: Vec<GroupState>,
    pub members: Vec<Vec<FamilyState>>,
}

#[derive(Clone, Copy)]
pub struct GroupState {
    pub spec: Digest,
    pub recursive: bool,
    pub erasable: bool,
}

#[derive(Clone, Copy)]
pub struct FamilyState {
    pub spec: Digest,
    pub rules: Digest,
    pub flags: [bool; 3],
}

fn rule_id(row: &RuleInstance, key: &str) -> Id {
    match row.fields[key] {
        Field::Integer(id) => id,
        _ => unreachable!("normalized family field"),
    }
}

/// A published nested member: slot, block root, role, `i`, `j`, and its publication row.
type NestedMember<'a> = (Id, Digest, u64, u64, u64, &'a RuleInstance);

impl<'a> Hashes<'a> {
    pub fn build(cert: &'a Certificate) -> Result<Self> {
        let select = || -> Vec<_> {
            let rules = cert.rules.par_iter().with_min_len(RULE_CHUNK).enumerate();
            rules.filter(|(_, row)| is_read(&row.rule)).collect()
        };
        let (interfaces, (rules, families)) = join(
            || {
                let read = interface_stores::for_groups(cert);
                interfaces::groups(cert, &interfaces::Stores::new(&read)?)
            },
            || join(select, || Families::new(&cert.rules)),
        );
        let mut roots = Vec::new();
        roots.extend(
            cert.stores
                .expressions
                .rows
                .iter()
                .filter(|row| matches!(row.node.node, ExprNode::Nat { .. } | ExprNode::Str { .. }))
                .map(|row| Node::Expr(row.id(4).expect("normalized expression id"))),
        );
        let mut values = FxHashMap::default();
        for import in cert.declaration_imports() {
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
        for &(_, rule) in &rules {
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
                    empty_blocks.push((
                        member("c"),
                        member("r"),
                        rule.rank.expect("admission rank"),
                    ));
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
            slot_bounds: FxHashMap::default(),
            values,
            chains: FxHashMap::default(),
            declarations: FxHashMap::default(),
            direct: Vec::new(),
            families: FxHashMap::default(),
            block_indices: FxHashMap::default(),
            interfaces: interfaces?,
            rules,
        };
        for &(c, r, rank) in &empty_blocks {
            let slot = &cert.slots.rows[c as usize].node;
            let ty = Node::Expr(slot.ty);
            hashes.compute(ty)?;
            let structure = hash::block_address(
                slot.u,
                0,
                &[hash::IndSpec {
                    name: digest(slot.name)?,
                    ty: hashes.values[&ty],
                    ctors: vec![],
                }],
            )?;
            let root = hashes.bound_root(rank, structure);
            let ind = hash::member_address(&root, 0, 0, 0)?;
            let rec = hash::member_address(&root, 2, 0, 0)?;
            for (id, address) in [(c, ind), (r, rec)] {
                ensure!(
                    hashes.values.insert(Node::Address(id), address).is_none(),
                    "duplicate constructor-free member slot"
                );
            }
        }
        for (c, r, _) in empty_blocks {
            let ind_slot = &cert.slots.rows[c as usize].node;
            let rec_slot = &cert.slots.rows[r as usize].node;
            let ind_ty = Node::Expr(ind_slot.ty);
            let rec_ty = Node::Expr(rec_slot.ty);
            hashes.compute(rec_ty)?;
            let ind = hash::inductive_info(
                &digest(ind_slot.name)?,
                ind_slot.u,
                0,
                0,
                0,
                false,
                &hashes.values[&ind_ty],
            )?;
            let rec = hash::recursor_info(&hash::RecursorInfo {
                name: digest(rec_slot.name)?,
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
        // A nested member's address is a claim of its publication row, checked by the AIR against
        // the root that the seal authenticates. Seed them before any digest that may mention them.
        hashes.seed_nested()?;
        for &(_, row) in &hashes.rules {
            match row.rule.as_str() {
                // The nested specification fold reads each member type's block-relative digest
                // and axiom set (`np-seal-spec-ctor-*`, `docs/nested-public/seal.md`).
                "np-seal-spec-ctor-nil" | "np-seal-spec-ctor-step" => {
                    let key = if row.rule == "np-seal-spec-ctor-nil" {
                        "slot"
                    } else {
                        "ctor"
                    };
                    let member = &cert.slots.rows[rule_id(row, key) as usize].node;
                    roots.push(Node::BlockExpr(rule_id(row, "block"), member.ty));
                }
                name if name.starts_with("red-iota") => roots.push(Node::Expr(rule_id(row, "rhs"))),
                _ => (),
            }
        }
        let mut direct_rows: Vec<_> = hashes
            .rules
            .iter()
            .copied()
            .filter(|(_, row)| {
                matches!(
                    row.rule.as_str(),
                    "adm-direct" | "adm-direct-prop" | "adm-family-block"
                )
            })
            .collect();
        direct_rows.sort_unstable_by_key(|(index, row)| (row.rank, *index));
        let mut blocks = Vec::with_capacity(direct_rows.len());
        let mut field_ranks = FxHashMap::default();
        let rows = hashes.rules.iter().map(|(_, row)| row);
        for row in rows.filter(|row| row.rule == "ctor-field") {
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
        let families = families?;
        for (index, row) in direct_rows {
            if row.rule == "adm-family-block" {
                hashes.family_block(row, &families)?;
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
        if let Some(boundary) = &cert.boundary {
            let inputs = boundary.imports.iter().filter_map(|item| match item {
                vlean_cert::ImportEntry::Judgment { opening, .. } => Some(opening),
                _ => None,
            });
            let outputs = boundary.exports.iter().filter_map(|item| match item {
                vlean_cert::ExportEntry::Judgment { opening, .. } => Some(opening),
                _ => None,
            });
            for j in inputs.chain(outputs) {
                let node = if j.kind == vlean_cert::JudgmentKind::LvlLeq {
                    Node::Level
                } else {
                    Node::Open
                };
                roots.extend([node(j.left), node(j.right)]);
            }
        }
        hashes.compute_all(roots)?;
        hashes.nested_infos()?;
        Ok(hashes)
    }

    /// The members the nested public publication rows publish (`docs/nested-public/seal.md`):
    /// `c` and `rec_slot` for `np-seal-publish-type`, `rec_slot` for `-aux`, `ctor` for `-ctor`,
    /// each under the row's block `root`.
    fn nested_members(&self) -> Result<Vec<NestedMember<'a>>> {
        let mut members = Vec::new();
        for &(_, row) in &self.rules {
            let slots: &[(&str, u64)] = match row.rule.as_str() {
                "np-seal-publish-type" => &[
                    ("c", hash::role::INDUCTIVE),
                    ("rec_slot", hash::role::RECURSOR),
                ],
                "np-seal-publish-aux" => &[("rec_slot", hash::role::RECURSOR)],
                "np-seal-publish-ctor" => &[("ctor", hash::role::CONSTRUCTOR)],
                _ => continue,
            };
            let Field::Digest(root) = row.fields["root"] else {
                unreachable!("normalized nested root")
            };
            let root = digest(root)?;
            for &(key, role) in slots {
                let j = if role == hash::role::CONSTRUCTOR {
                    rule_id(row, "j")
                } else {
                    0
                };
                members.push((rule_id(row, key), root, role, rule_id(row, "i"), j, row));
            }
        }
        Ok(members)
    }

    fn seed_nested(&mut self) -> Result<()> {
        for (id, root, role, i, j, row) in self.nested_members()? {
            let bound = self.bound_root(row.rank.expect("nested rank"), root);
            let address = hash::member_address(&bound, role, i, j)?;
            ensure!(
                self.values.insert(Node::Address(id), address).is_none(),
                "duplicate nested member slot"
            );
        }
        Ok(())
    }

    /// Member infos for the export rows; the publication AIRs recompute them.
    fn nested_infos(&mut self) -> Result<()> {
        let rules: Vec<_> = self
            .rules
            .iter()
            .map(|(_, row)| row)
            .filter(|row| {
                matches!(
                    row.rule.as_str(),
                    "np-seal-publish-ctor" | "np-seal-publish-rule"
                )
            })
            .map(|row| Node::Expr(rule_id(row, "rhs")))
            .collect();
        self.compute_all(rules)?;
        for (id, _, role, _, _, row) in self.nested_members()? {
            let n = |key| rule_id(row, key);
            let slot = self.cert.slots.rows[id as usize].node.clone();
            self.compute(Node::Expr(slot.ty))?;
            let ty = self.values[&Node::Expr(slot.ty)];
            let info = match role {
                hash::role::INDUCTIVE => hash::inductive_info(
                    &digest(slot.name)?,
                    n("nu"),
                    n("np"),
                    n("rec_nidx"),
                    n("rec_nrules"),
                    n("recursive") == 1,
                    &ty,
                )?,
                hash::role::CONSTRUCTOR => hash::constructor_info(
                    &digest(slot.name)?,
                    n("nu"),
                    n("np"),
                    n("nfields"),
                    &ty,
                )?,
                _ => {
                    let Field::Digest(rules) = row.fields["rules"] else {
                        unreachable!("normalized recursor rule chain")
                    };
                    digest(rules)?
                }
            };
            let address = self.values[&Node::Address(id)];
            self.declarations.insert(id, AddrInfo { address, info });
        }
        Ok(())
    }

    fn bound_root(&self, rank: u64, structure: Digest) -> Digest {
        self.interfaces
            .get(&rank)
            .and_then(interfaces::Group::opened_commitment)
            .map_or(structure, |commitment| {
                hash::inductive::bind_block(structure, commitment)
            })
    }

    fn family_block(&mut self, header: &RuleInstance, families: &Families<'_>) -> Result<()> {
        let n = |key| rule_id(header, key);
        let block = n("block");
        let rank = header.rank.expect("normalized block rank");
        let members = families.members(block, rank);
        let slot = |id: Id| self.cert.slots.rows[id as usize].node.clone();
        let array_len = |id: Id| {
            self.cert.stores.expression_arrays.rows[id as usize]
                .node
                .len
        };
        let (params, minors, count) = (
            array_len(n("params")),
            array_len(n("minors")),
            array_len(block),
        );
        ensure!(
            count > 0 && members.len() as u64 == count,
            "incomplete inductive block"
        );
        let mut specs = Vec::with_capacity(members.len());
        for (i, member) in members.iter().enumerate() {
            let field = |name| rule_id(member, name);
            ensure!(
                field("i") == i as u64,
                "missing or duplicate inductive position"
            );
            let ind = slot(field("c"));
            self.compute(Node::BlockExpr(block, ind.ty))?;
            let ty = self.values[&Node::BlockExpr(block, ind.ty)];
            let rows = families.constructors(block, rank, i as u64);
            ensure!(
                rows.len() as u64 == array_len(field("ctors")),
                "incomplete inductive constructor array"
            );
            let mut ctors = Vec::with_capacity(rows.len());
            for (j, row) in rows.iter().enumerate() {
                ensure!(
                    rule_id(row, "j") == j as u64,
                    "missing or duplicate constructor position"
                );
                let ctor = slot(rule_id(row, "k"));
                self.compute(Node::BlockExpr(block, ctor.ty))?;
                ctors.push((
                    digest(ctor.name)?,
                    self.values[&Node::BlockExpr(block, ctor.ty)],
                ));
            }
            specs.push(hash::IndSpec {
                name: digest(ind.name)?,
                ty,
                ctors,
            });
        }
        let u = self.cert.stores.level_arrays.rows[n("shifted") as usize]
            .node
            .len;
        let root = hash::block_address(u, params, &specs)?;
        let bound = self.bound_root(rank, root);
        for (i, member) in members.iter().enumerate() {
            for (id, role, j) in [(rule_id(member, "c"), 0, 0), (rule_id(member, "r"), 2, 0)]
                .into_iter()
                .chain(
                    families
                        .constructors(block, rank, i as u64)
                        .iter()
                        .enumerate()
                        .map(|(j, row)| (rule_id(row, "k"), 1, j as u64)),
                )
            {
                let address = hash::member_address(&bound, role, i as u64, j)?;
                ensure!(
                    self.values.insert(Node::Address(id), address).is_none(),
                    "duplicate inductive member slot"
                );
            }
        }

        let mut state = GroupState {
            spec: hash::hash_tagged(hash::tag::ADDR_BLOCK, &[u, params, count], &[])?,
            recursive: false,
            erasable: true,
        };
        let mut group = vec![state];
        let mut member_states = Vec::with_capacity(members.len());
        let mut rules = Vec::with_capacity(members.len());
        for (i, (member, spec)) in members.iter().zip(specs).enumerate() {
            let rec = slot(rule_id(member, "r"));
            self.compute(Node::Expr(rec.ty))?;
            let nctors = spec.ctors.len() as u64;
            let nidx = array_len(rule_id(member, "indices"));
            let mut chain = FamilyState {
                spec: hash::hash_tagged(hash::tag::IND_SPEC, &[nctors], &[spec.name, spec.ty])?,
                rules: hash::hash_tagged(
                    hash::tag::INFO_REC,
                    &[
                        rec.u,
                        params,
                        nidx,
                        count,
                        minors,
                        rule_id(member, "has_k"),
                        nctors,
                    ],
                    &[digest(rec.name)?, self.values[&Node::Expr(rec.ty)]],
                )?,
                flags: [false, true, true],
            };
            let mut states = vec![chain];
            let rows = families.constructors(block, rank, i as u64);
            let mut rec_rules = Vec::with_capacity(rows.len());
            let spec_hash = hash::ind_spec(&spec)?;
            for (ctor, (name, relative)) in rows.iter().zip(spec.ctors) {
                let id = rule_id(ctor, "k");
                let ctor_slot = slot(id);
                let rhs = rule_id(ctor, "rhs");
                self.compute(Node::Expr(ctor_slot.ty))?;
                self.compute(Node::Expr(rhs))?;
                let fields = array_len(rule_id(ctor, "fields"));
                let address = self.values[&Node::Address(id)];
                let rule = hash::RecRule {
                    ctor: address,
                    nfields: fields,
                    rhs: self.values[&Node::Expr(rhs)],
                };
                chain.spec = hash::compress(&hash::compress(&chain.spec, &name), &relative);
                chain.rules = hash::compress(&chain.rules, &hash::rec_rule(&rule)?);
                chain.flags[0] |= rule_id(ctor, "is_rec") == 1;
                chain.flags[1] &= rule_id(ctor, "erasable") == 1;
                chain.flags[2] &= fields == 0;
                states.push(chain);
                rec_rules.push(rule);
                let info = hash::constructor_info(
                    &digest(ctor_slot.name)?,
                    ctor_slot.u,
                    params,
                    fields,
                    &self.values[&Node::Expr(ctor_slot.ty)],
                )?;
                self.declarations.insert(id, AddrInfo { address, info });
            }
            state.spec = hash::compress(&state.spec, &spec_hash);
            state.recursive |= chain.flags[0];
            state.erasable &= chain.flags[1];
            group.push(state);
            member_states.push(states);
            rules.push(rec_rules);
        }
        for (member, rules) in members.iter().zip(rules) {
            let field = |key| rule_id(member, key);
            let (c, r) = (field("c"), field("r"));
            let (ind, rec) = (slot(c), slot(r));
            let nidx = array_len(field("indices"));
            self.compute(Node::Expr(ind.ty))?;
            let ind_info = hash::inductive_info(
                &digest(ind.name)?,
                ind.u,
                params,
                nidx,
                rules.len() as u64,
                state.recursive,
                &self.values[&Node::Expr(ind.ty)],
            )?;
            let rec_info = hash::recursor_info(&hash::RecursorInfo {
                name: digest(rec.name)?,
                u: rec.u,
                num_params: params,
                num_indices: nidx,
                num_motives: count,
                num_minors: minors,
                k: field("has_k") == 1,
                ty: self.values[&Node::Expr(rec.ty)],
                rules,
            })?;
            for (id, info) in [(c, ind_info), (r, rec_info)] {
                self.declarations.insert(
                    id,
                    AddrInfo {
                        address: self.values[&Node::Address(id)],
                        info,
                    },
                );
            }
        }
        self.families.insert(
            (block, rank),
            FamilyBlock {
                root,
                group,
                members: member_states,
            },
        );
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

    /// Collect the snoc path to the list's nil row, retaining store ids for lookup rows.
    fn level_path(&self, mut id: Id) -> Result<(Id, Vec<(Id, Id)>)> {
        let mut path = Vec::new();
        let mut seen = FxHashSet::default();
        while let ArrayNode::Snoc { prefix, entry } = self.levels(id).node {
            ensure!(seen.insert(id), "cyclic level list");
            path.push((id, entry));
            id = prefix;
        }
        path.reverse();
        Ok((id, path))
    }

    fn compute(&mut self, root: Node) -> Result<()> {
        self.compute_all(vec![root])
    }

    /// Hash everything that `roots` depend on. The rows of the witness follow the order in which
    /// `values` and `chains` are filled, so that order is the one of a depth-first traversal.
    fn compute_all(&mut self, roots: Vec<Node>) -> Result<()> {
        // First give every new node its place in `values`, after its children.
        let mut heights = FxHashMap::default();
        // By height above the known nodes, with positions in the traversal.
        let mut levels: Vec<Vec<(usize, Node)>> = Vec::new();
        let mut stack = Vec::new();
        // The nodes on the path from the root, with the height known so far.
        let mut path: Vec<(Node, usize)> = Vec::new();
        let mut active = FxHashSet::default();
        for root in roots {
            stack.push((root, false));
            while let Some((node, expanded)) = stack.pop() {
                let height = if expanded {
                    let (_, height) = path.pop().expect("an expanded node is on the path");
                    active.remove(&node);
                    self.values.insert(node, hash::ZERO);
                    if levels.len() == height {
                        levels.push(vec![]);
                    }
                    levels[height].push((heights.len(), node));
                    heights.insert(node, height + 1);
                    if let Node::Open(id) = node {
                        let bound = self.slot_bound(node)?;
                        self.slot_bounds.insert(id, bound);
                    }
                    height + 1
                } else if self.values.contains_key(&node) {
                    heights.get(&node).copied().unwrap_or(0)
                } else {
                    ensure!(
                        active.insert(node),
                        "cyclic digest dependencies at {node:?}"
                    );
                    stack.push((node, true));
                    path.push((node, 0));
                    stack.extend(self.children(node)?.into_iter().map(|child| (child, false)));
                    continue;
                };
                if let Some((_, parent)) = path.last_mut() {
                    *parent = height.max(*parent);
                }
            }
        }
        // A node only reads digests of lower levels.
        let mut others = Vec::new();
        for level in levels {
            let combine = |&(_, node): &(usize, Node)| self.combine(node);
            // Most calls add a few nodes, which cost less than waking the pool.
            let combined: Vec<_> = if level.len() < 2 * PARALLEL_NODES {
                level.iter().map(combine).collect()
            } else {
                let level = level.par_iter().with_min_len(PARALLEL_NODES);
                level.map(combine).collect()
            };
            for ((position, node), combined) in level.into_iter().zip(combined) {
                let combined = combined?;
                self.values.insert(node, combined.digest);
                if matches!(node, Node::Address(_) | Node::Levels(_)) {
                    others.push((position, node, combined));
                }
            }
        }
        others.sort_unstable_by_key(|(position, ..)| *position);
        for (_, node, combined) in others {
            if let (Node::Address(id), Some(info)) = (node, combined.declaration) {
                self.declarations.insert(id, info);
            }
            // Not `extend`, whose reservation can change the order of the map.
            for (key, chain) in combined.chains {
                self.chains.insert(key, chain);
            }
        }
        Ok(())
    }

    /// The largest admission rank of a slot that an open expression mentions.
    fn slot_bound(&mut self, node: Node) -> Result<u64> {
        let children = self.children(node)?;
        let bounds = children.iter().filter_map(|child| match *child {
            Node::Open(child) => Some(self.slot_bounds[&child]),
            Node::Address(slot) => {
                let role = &self.cert.slots.rows[slot as usize].node.role;
                Some(role.admission_rank().unwrap_or(0))
            }
            _ => None,
        });
        Ok(bounds.max().unwrap_or(0))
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
            Node::Expr(id) | Node::Open(id) => {
                let open = matches!(node, Node::Open(_));
                let e = if open { Node::Open } else { Node::Expr };
                match *self.expr(id) {
                    ExprNode::Sort { .. }
                    | ExprNode::Nat { .. }
                    | ExprNode::Str { .. }
                    | ExprNode::Bvar { .. }
                        if open =>
                    {
                        vec![Node::Expr(id)]
                    }
                    ExprNode::Fvar { ty, .. } if open => vec![e(ty)],
                    ExprNode::Bvar { .. } => vec![],
                    ExprNode::Fvar { .. } => {
                        return Err(eyre!("free variable has no expression digest"))
                    }
                    ExprNode::Sort { level } => vec![Node::Level(level)],
                    ExprNode::Const { slot, levels } => {
                        vec![Node::Address(slot), Node::Levels(levels)]
                    }
                    ExprNode::App { function, argument } => {
                        vec![e(function), e(argument)]
                    }
                    ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                        vec![e(domain), e(body)]
                    }
                    ExprNode::Let { ty, value, body } => {
                        vec![e(ty), e(value), e(body)]
                    }
                    ExprNode::Proj {
                        structure, target, ..
                    } => {
                        vec![Node::Address(structure), e(target)]
                    }
                    ExprNode::Nat { .. } | ExprNode::Str { .. } => vec![],
                }
            }
            Node::Level(id) => match *self.level(id) {
                LevelNode::Zero | LevelNode::Param { .. } => vec![],
                LevelNode::Succ { level } => vec![Node::Level(level)],
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                    vec![Node::Level(left), Node::Level(right)]
                }
            },
            Node::Levels(id) => self
                .level_path(id)?
                .1
                .into_iter()
                .map(|(_, entry)| Node::Level(entry))
                .collect(),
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
                ExprNode::Proj {
                    structure, target, ..
                } => {
                    ensure!(
                        self.block_index(block, structure)?.is_none(),
                        "projection names a type in its own block"
                    );
                    vec![Node::Address(structure), Node::BlockExpr(block, target)]
                }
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

    fn combine(&self, node: Node) -> Result<Combined> {
        let e = |id| &self.values[&Node::Expr(id)];
        let l = |id| &self.values[&Node::Level(id)];
        let digest = match node {
            Node::Address(id) => {
                let slot = &self.cert.slots.rows[id as usize].node;
                let name = digest(slot.name)?;
                let ty = e(slot.ty);
                let val = || e(slot.value.expect("expanded admitted body"));
                let addr = match slot.kind {
                    ref kind if kind.quotient_index().is_some() => {
                        hash::quotient::package().members[kind.quotient_index().unwrap()].hashes
                    }
                    SlotKind::Axiom => hash::axiom(slot.u, &name, ty)?,
                    SlotKind::Definition => hash::definition(slot.u, &name, ty, val())?,
                    SlotKind::Theorem => hash::theorem(slot.u, &name, ty)?,
                    SlotKind::Opaque => hash::opaque(slot.u, &name, ty, val())?,
                    _ => return Err(eyre!("missing inductive admission for slot {id}")),
                };
                return Ok(Combined {
                    declaration: Some(addr),
                    ..addr.address.into()
                });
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
                    ExprNode::Proj {
                        structure,
                        index,
                        target,
                    } => hash::expr_proj(
                        &self.values[&Node::Address(structure)],
                        index,
                        digest(target),
                    )?,
                    _ => *e(id),
                }
            }
            Node::Expr(id) | Node::Open(id) => {
                let open = matches!(node, Node::Open(_));
                let e = |id| &self.values[&if open { Node::Open(id) } else { Node::Expr(id) }];
                let l = |id| &self.values[&Node::Level(id)];
                match *self.expr(id) {
                    ExprNode::Fvar { level, ty } if open => hash::expr_fvar(level, e(ty))?,
                    ExprNode::Bvar { index } => hash::expr_bvar(index)?,
                    ExprNode::Fvar { .. } => unreachable!(),
                    ExprNode::Sort { level } => hash::expr_sort(l(level)),
                    ExprNode::Const { slot, levels } => hash::expr_const(
                        &self.values[&Node::Address(slot)],
                        &self.values[&Node::Levels(levels)],
                    ),
                    ExprNode::App { function, argument } => {
                        hash::expr_app(e(function), e(argument))
                    }
                    ExprNode::Lam { domain, body } => hash::expr_lam(e(domain), e(body)),
                    ExprNode::Pi { domain, body } => hash::expr_pi(e(domain), e(body)),
                    ExprNode::Let { ty, value, body } => hash::expr_let(e(ty), e(value), e(body)),
                    ExprNode::Proj {
                        structure,
                        index,
                        target,
                    } => {
                        hash::expr_proj(&self.values[&Node::Address(structure)], index, e(target))?
                    }
                    ExprNode::Nat { ref digits } => {
                        ensure!(
                            digits.last() != Some(&0)
                                && digits.iter().all(|&d| d < 1 << hash::NAT_BASE_BITS),
                            "natural literal digits are not canonical"
                        );
                        hash::expr_nat_digits(digits)?
                    }
                    ExprNode::Str { ref value } => hash::expr_str(value)?,
                }
            }
            Node::Level(id) => match *self.level(id) {
                LevelNode::Zero => hash::level_zero(),
                LevelNode::Param { index } => hash::level_param(index)?,
                LevelNode::Succ { level } => hash::level_succ(l(level)),
                LevelNode::Max { left, right } => hash::level_max(l(left), l(right)),
                LevelNode::Imax { left, right } => hash::level_imax(l(left), l(right)),
            },
            Node::Levels(id) => {
                let (nil, path) = self.level_path(id)?;
                let total = self.levels(id).len;
                let mut state = hash::hash_tagged(hash::tag::LEVEL_LIST, &[total], &[])?;
                let mut chains = vec![((nil, total), (hash::ZERO, state))];
                for (prefix, item) in path {
                    let next = hash::compress(&state, &self.values[&Node::Level(item)]);
                    chains.push(((prefix, total), (state, next)));
                    state = next;
                }
                return Ok(Combined {
                    chains,
                    ..state.into()
                });
            }
        };
        Ok(digest.into())
    }
}
