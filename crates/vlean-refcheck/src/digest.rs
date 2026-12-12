use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use vlean_cert::inductive::interfaces::{Group, Input, Opening, Stores as InterfaceStores};
use vlean_cert::{ArrayNode, ExprNode, Id, LevelNode, RuleInstance, SlotKind};
use vlean_hash as hash;

use crate::{canonical, require, Error, Result, Stores};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Node {
    Address(Id),
    Expr(Id),
    OpenExpr(Id),
    Level(Id),
    Levels(Id),
}

pub(crate) struct Digests<'a> {
    imported: &'a FxHashMap<Id, hash::Digest>,
    interfaces: &'a BTreeMap<u64, Group>,
    empty_members: FxHashMap<Id, hash::Digest>,
    constructed_members: FxHashMap<Id, hash::AddrInfo>,
    pub direct_blocks: FxHashMap<Id, crate::direct::Block>,
    values: FxHashMap<Node, hash::Digest>,
    block_values: FxHashMap<(Id, Id), hash::Digest>,
}

impl<'a> Digests<'a> {
    /// Seed the addresses of the members a nested public publication row publishes
    /// (`docs/nested-public/seal.md`): `c` and `rec_slot` at `(i, 0)` for `np-seal-publish-type`,
    /// `rec_slot` for `-aux`, `ctor` at `(i, j)` for `-ctor`, each `member_address` under the
    /// block root `root` bound to the slot's admission rank. The address is the row's claim: its
    /// replay reads `NpBlockRoot` at that root, which the specification fold authenticates, and
    /// the circuit checks the slot's address column against the same root. Run before any digest
    /// that may mention a nested member.
    pub fn seed_nested_publication(
        &mut self,
        stores: &Stores<'_>,
        row: &RuleInstance,
    ) -> Result<()> {
        let n = |key| crate::number(&row.fields, key);
        let members: &[(&str, u64)] = match row.rule.as_str() {
            "np-seal-publish-type" => &[
                ("c", hash::role::INDUCTIVE),
                ("rec_slot", hash::role::RECURSOR),
            ],
            "np-seal-publish-aux" => &[("rec_slot", hash::role::RECURSOR)],
            "np-seal-publish-ctor" => &[("ctor", hash::role::CONSTRUCTOR)],
            _ => return Ok(()),
        };
        let root = crate::digest_field(&row.fields, "root")?;
        for &(key, role) in members {
            let j = if role == hash::role::CONSTRUCTOR {
                n("j")
            } else {
                0
            };
            self.seed_nested_member(stores, n(key), &root, role, n("i"), j)?;
        }
        Ok(())
    }

    fn seed_nested_member(
        &mut self,
        stores: &Stores<'_>,
        id: Id,
        root: &hash::Digest,
        role: u64,
        i: u64,
        j: u64,
    ) -> Result<()> {
        let slot = stores.slots.get(id)?;
        let kind = match role {
            hash::role::INDUCTIVE => SlotKind::Inductive,
            hash::role::CONSTRUCTOR => SlotKind::Constructor,
            hash::role::RECURSOR => SlotKind::Recursor,
            _ => unreachable!(),
        };
        let rank = slot.role.admission_rank();
        require(
            slot.kind == kind && rank.is_some() && !self.imported.contains_key(&id),
            "nested block contains a slot of the wrong kind or role",
        )?;
        let root = self.bound_root(rank.expect("checked admission rank"), *root);
        let address = hash::member_address(&root, role, i, j)?;
        require(
            self.values.insert(Node::Address(id), address).is_none(),
            "duplicate nested member slot",
        )
    }

    /// Record the information digest of a nested member whose address was seeded, once its
    /// publication row has checked it; exports and interfaces read it through `declaration`.
    // Called by the seal family's publication replay.
    #[allow(dead_code)]
    pub fn finish_nested_member(
        &mut self,
        stores: &Stores<'_>,
        id: Id,
        info: hash::Digest,
    ) -> Result<()> {
        let address = self.address(stores, id)?;
        require(
            self.constructed_members
                .insert(id, hash::AddrInfo { address, info })
                .is_none(),
            "duplicate nested member information",
        )
    }

    pub fn new(
        imported: &'a FxHashMap<Id, hash::Digest>,
        interfaces: &'a BTreeMap<u64, Group>,
    ) -> Self {
        Self {
            imported,
            interfaces,
            empty_members: FxHashMap::default(),
            constructed_members: FxHashMap::default(),
            direct_blocks: FxHashMap::default(),
            values: FxHashMap::default(),
            block_values: FxHashMap::default(),
        }
    }

    pub fn bound_root(&self, rank: u64, structure: hash::Digest) -> hash::Digest {
        self.interfaces
            .get(&rank)
            .and_then(Group::opened_commitment)
            .map_or(structure, |commitment| {
                hash::inductive::bind_block(structure, commitment)
            })
    }

    pub fn check_interfaces(
        &mut self,
        interface_stores: &InterfaceStores<'_>,
        stores: &Stores<'_>,
    ) -> Result<()> {
        for group in self.interfaces.values() {
            require(
                !group.malformed,
                "duplicate or misplaced inductive interface data",
            )?;
            let commitment = group
                .opened_commitment()
                .ok_or_else(|| Error("missing inductive interface commitment or members".into()))?;
            require(
                self.interface_root(interface_stores, stores, group)? == commitment,
                "inductive interface commitment does not match the published members",
            )?;
        }
        Ok(())
    }

    /// The interface commitment of `group`'s published members. A member's own block is read by
    /// position, so this needs no member address of the group itself.
    pub fn interface_root(
        &mut self,
        interface_stores: &InterfaceStores<'_>,
        stores: &Stores<'_>,
        group: &Group,
    ) -> Result<hash::Digest> {
        let mut opening = Opening {
            expressions: BTreeMap::new(),
            stores: interface_stores,
            group,
        };
        let mut input = |input| match input {
            Input::Expr(id) => self.expr(stores, id),
            Input::Levels(id) => self.levels(stores, id),
            Input::Address(id) => self.address(stores, id),
        };
        let mut items = Vec::new();
        for (&member, item) in &group.members {
            let mut info = opening.seed(member.role, item, &mut input)?;
            for rule in item.rules.values() {
                info = hash::compress(&info, &opening.rule(*rule, &mut input)?);
            }
            items.push(member.interface(info)?);
        }
        Ok(hash::inductive::interface_root(&items)?)
    }

    pub fn expr(&mut self, stores: &Stores<'_>, id: Id) -> Result<hash::Digest> {
        self.compute(stores, Node::Expr(id))
    }

    /// Authenticate the entire opening per occurrence, including types below free variables.
    /// A prior digest cache hit does not establish availability at this rank.
    pub fn judgment_operand(
        &mut self,
        stores: &Stores<'_>,
        id: Id,
        rank: u64,
        facts: &crate::ranked::Facts,
    ) -> Result<hash::Digest> {
        require(
            stores.expressions.get(id)?.lbr == 0,
            "judgment expression has loose bound variables",
        )?;
        let mut stack = vec![(Node::OpenExpr(id), false)];
        let mut seen = FxHashSet::default();
        while let Some((node, _)) = stack.pop() {
            if !seen.insert(node) {
                continue;
            }
            match node {
                Node::Address(slot) => {
                    let available = match stores.slots.get(slot)?.role {
                        vlean_cert::SlotRole::Imported => self.imported.contains_key(&slot),
                        vlean_cert::SlotRole::Admitted { rank: q } => {
                            q < rank && facts.admitted(slot, q)
                        }
                        vlean_cert::SlotRole::Private { .. } => false,
                    };
                    require(
                        available,
                        "judgment operand slot lacks a prior public declaration",
                    )?;
                }
                Node::OpenExpr(_) => self.push_children(stores, node, &mut stack)?,
                _ => (),
            }
        }
        self.compute(stores, Node::OpenExpr(id))
    }

    pub fn address(&mut self, stores: &Stores<'_>, id: Id) -> Result<hash::Digest> {
        self.compute(stores, Node::Address(id))
    }

    pub fn level(&mut self, stores: &Stores<'_>, id: Id) -> Result<hash::Digest> {
        self.compute(stores, Node::Level(id))
    }

    pub fn levels(&mut self, stores: &Stores<'_>, id: Id) -> Result<hash::Digest> {
        self.compute(stores, Node::Levels(id))
    }

    pub fn block_expr(&mut self, stores: &Stores<'_>, block: Id, root: Id) -> Result<hash::Digest> {
        if let Some(&digest) = self.block_values.get(&(block, root)) {
            return Ok(digest);
        }
        let mut array = block;
        let mut indices = FxHashMap::default();
        while let ArrayNode::Snoc { prefix, entry } = stores.expression_arrays.get(array)?.node {
            if let ExprNode::Const { slot, .. } = stores.expressions.get(entry)?.node {
                indices.insert(slot, stores.expression_arrays.get(prefix)?.len);
            }
            array = prefix;
        }
        let mut pending = vec![(root, false)];
        while let Some((id, expanded)) = pending.pop() {
            if self.block_values.contains_key(&(block, id)) {
                continue;
            }
            let node = &stores.expressions.get(id)?.node;
            if !expanded {
                let children = match *node {
                    ExprNode::App { function, argument } => vec![function, argument],
                    ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                        vec![domain, body]
                    }
                    ExprNode::Let { ty, value, body } => vec![ty, value, body],
                    ExprNode::Proj { target, .. } => vec![target],
                    _ => vec![],
                };
                pending.push((id, true));
                pending.extend(children.into_iter().map(|child| (child, false)));
                continue;
            }
            let digest = |child| &self.block_values[&(block, child)];
            let value = match *node {
                ExprNode::Const { slot, levels } if indices.contains_key(&slot) => {
                    hash::expr_self(indices[&slot], &self.levels(stores, levels)?)?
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
                } => {
                    require(
                        !indices.contains_key(&structure),
                        "projection names a type in its own block",
                    )?;
                    let target = *digest(target);
                    hash::expr_proj(&self.address(stores, structure)?, index, &target)?
                }
                _ => self.expr(stores, id)?,
            };
            self.block_values.insert((block, id), value);
        }
        Ok(self.block_values[&(block, root)])
    }

    pub fn declaration(&mut self, stores: &Stores<'_>, id: Id) -> Result<hash::AddrInfo> {
        if let Some(&info) = self.constructed_members.get(&id) {
            return Ok(info);
        }
        let slot = stores.slots.get(id)?;
        let ty = self.expr(stores, slot.ty)?;
        if let Some(&address) = self.empty_members.get(&id) {
            let info = match slot.kind {
                SlotKind::Inductive => {
                    hash::inductive_info(&canonical(slot.name)?, slot.u, 0, 0, 0, false, &ty)?
                }
                SlotKind::Recursor => hash::recursor_info(&hash::RecursorInfo {
                    name: canonical(slot.name)?,
                    u: slot.u,
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 1,
                    num_minors: 0,
                    k: false,
                    ty,
                    rules: vec![],
                })?,
                _ => return Err(Error("incorrect constructor-free member kind".into())),
            };
            return Ok(hash::AddrInfo { address, info });
        }
        let value = if matches!(slot.kind, SlotKind::Definition | SlotKind::Opaque) {
            Some(self.expr(stores, slot.value.expect("checked admitted value"))?)
        } else {
            None
        };
        declaration_hash(&slot.kind, slot.u, canonical(slot.name)?, ty, value)
    }

    /// Addresses depend only on the closed sort and the inductive name. Index
    /// them before hashing recursor types, which refer to the inductive slot.
    /// The ranked replay below must still validate every admission row.
    pub fn empty_block(&mut self, stores: &Stores<'_>, c: Id, r: Id) -> Result<()> {
        let slot = stores.slots.get(c)?;
        require(
            matches!(stores.expressions.get(slot.ty)?.node, ExprNode::Sort { .. }),
            "constructor-free inductive type must be a sort",
        )?;
        let ty = self.expr(stores, slot.ty)?;
        let structure = hash::block_address(
            slot.u,
            0,
            &[hash::IndSpec {
                name: canonical(slot.name)?,
                ty,
                ctors: vec![],
            }],
        )?;
        let bound = self.bound_root(slot.role.admission_rank().unwrap_or(0), structure);
        let ind = hash::member_address(&bound, hash::role::INDUCTIVE, 0, 0)?;
        let rec = hash::member_address(&bound, hash::role::RECURSOR, 0, 0)?;
        for (id, addr) in [(c, ind), (r, rec)] {
            require(
                !self.imported.contains_key(&id)
                    && !self.constructed_members.contains_key(&id)
                    && self.empty_members.insert(id, addr).is_none(),
                "duplicate constructor-free member slot",
            )?;
            self.values.insert(Node::Address(id), addr);
        }
        Ok(())
    }

    pub fn family_block(
        &mut self,
        stores: &Stores<'_>,
        header: &RuleInstance,
        families: &vlean_cert::inductive::Families<'_>,
    ) -> Result<()> {
        let n = |key| crate::number(&header.fields, key);
        let block = n("block");
        let rank = header.rank.expect("validated block rank");
        let members = families.members(block, rank);
        let len = |id| Ok::<_, Error>(stores.expression_arrays.get(id)?.len);
        let member_count = len(block)?;
        require(
            member_count > 0 && members.len() as u64 == member_count,
            "incomplete inductive block",
        )?;
        let (params, minors) = (len(n("params"))?, len(n("minors"))?);
        let mut specs = Vec::with_capacity(members.len());
        let mut recursive = false;
        for (i, member) in members.iter().enumerate() {
            let field = |key| crate::number(&member.fields, key);
            require(
                field("i") == i as u64,
                "missing or duplicate inductive position",
            )?;
            let ind = stores.slots.get(field("c"))?;
            let rows = families.constructors(block, rank, i as u64);
            require(
                rows.len() as u64 == len(field("ctors"))?,
                "incomplete inductive constructor array",
            )?;
            let mut ctors = Vec::with_capacity(rows.len());
            for (j, ctor) in rows.iter().enumerate() {
                let ctor_field = |key| crate::number(&ctor.fields, key);
                require(
                    ctor_field("j") == j as u64,
                    "missing or duplicate constructor position",
                )?;
                let slot = stores.slots.get(ctor_field("k"))?;
                recursive |= ctor_field("is_rec") == 1;
                ctors.push((
                    canonical(slot.name)?,
                    self.block_expr(stores, block, slot.ty)?,
                ));
            }
            specs.push(hash::IndSpec {
                name: canonical(ind.name)?,
                ty: self.block_expr(stores, block, ind.ty)?,
                ctors,
            });
        }
        let u = stores.level_arrays.get(n("shifted"))?.len;
        let structure = hash::block_address(u, params, &specs)?;
        let root = self.bound_root(rank, structure);
        // Seed every member address before hashing any computation rule.
        for (i, member) in members.iter().enumerate() {
            let field = |key| crate::number(&member.fields, key);
            for (id, role, j) in [(field("c"), 0, 0), (field("r"), 2, 0)].into_iter().chain(
                families
                    .constructors(block, rank, i as u64)
                    .iter()
                    .enumerate()
                    .map(|(j, row)| (crate::number(&row.fields, "k"), 1, j as u64)),
            ) {
                let address = hash::member_address(&root, role, i as u64, j)?;
                require(
                    !self.imported.contains_key(&id)
                        && self.values.insert(Node::Address(id), address).is_none(),
                    "duplicate inductive member slot",
                )?;
            }
        }
        for (i, member) in members.iter().enumerate() {
            let field = |key| crate::number(&member.fields, key);
            let (c, r) = (field("c"), field("r"));
            let (ind, rec) = (stores.slots.get(c)?, stores.slots.get(r)?);
            let indices = len(field("indices"))?;
            let rows = families.constructors(block, rank, i as u64);
            let count = rows.len() as u64;
            let mut rules = Vec::with_capacity(rows.len());
            for row in rows {
                let field = |key| crate::number(&row.fields, key);
                let id = field("k");
                let ctor = stores.slots.get(id)?;
                let address = self.values[&Node::Address(id)];
                let fields = len(field("fields"))?;
                let rhs = self.expr(stores, field("rhs"))?;
                rules.push(hash::RecRule {
                    ctor: address,
                    nfields: fields,
                    rhs,
                });
                let ty = self.expr(stores, ctor.ty)?;
                let info =
                    hash::constructor_info(&canonical(ctor.name)?, ctor.u, params, fields, &ty)?;
                self.constructed_members
                    .insert(id, hash::AddrInfo { address, info });
            }
            let ind_ty = self.expr(stores, ind.ty)?;
            let rec_ty = self.expr(stores, rec.ty)?;
            let ind_info = hash::inductive_info(
                &canonical(ind.name)?,
                ind.u,
                params,
                indices,
                count,
                recursive,
                &ind_ty,
            )?;
            let rec_info = hash::recursor_info(&hash::RecursorInfo {
                name: canonical(rec.name)?,
                u: rec.u,
                num_params: params,
                num_indices: indices,
                num_motives: member_count,
                num_minors: minors,
                k: field("has_k") == 1,
                ty: rec_ty,
                rules,
            })?;
            for (id, info) in [(c, ind_info), (r, rec_info)] {
                self.constructed_members.insert(
                    id,
                    hash::AddrInfo {
                        address: self.values[&Node::Address(id)],
                        info,
                    },
                );
            }
        }
        Ok(())
    }

    pub fn direct_block(&mut self, stores: &Stores<'_>, row: &RuleInstance) -> Result<()> {
        let block = crate::direct::Block::read(stores, row)?;
        let ind = stores.slots.get(block.inductive)?;
        let ind_ty = self.expr(stores, ind.ty)?;
        let self_digest = hash::expr_self(0, &self.levels(stores, block.levels)?)?;
        let unary_digest = hash::expr_pi(&self_digest, &self_digest);
        let mut specs = Vec::with_capacity(block.constructors.len());
        for ctor in &block.constructors {
            let name = canonical(stores.slots.get(ctor.slot)?.name)?;
            let ty = if let Some(field) = ctor.field {
                hash::expr_pi(&self.expr(stores, field)?, &self_digest)
            } else if ctor.recursive {
                unary_digest
            } else {
                self_digest
            };
            specs.push((name, ty));
        }
        let root = hash::block_address(
            ind.u,
            0,
            &[hash::IndSpec {
                name: canonical(ind.name)?,
                ty: ind_ty,
                ctors: specs,
            }],
        )?;
        let root = self.bound_root(row.rank.expect("direct admission rank"), root);
        for (id, role, index) in block.address_roles() {
            require(
                !self.imported.contains_key(&id)
                    && self
                        .values
                        .insert(
                            Node::Address(id),
                            hash::member_address(&root, role, 0, index)?,
                        )
                        .is_none(),
                "duplicate inductive member slot",
            )?;
        }
        let count = block.constructors.len() as u64;
        let ind_info = hash::inductive_info(
            &canonical(ind.name)?,
            ind.u,
            0,
            0,
            count,
            block.constructors.iter().any(|ctor| ctor.recursive),
            &ind_ty,
        )?;
        let mut rules = Vec::with_capacity(block.constructors.len());
        for ctor in &block.constructors {
            let slot = stores.slots.get(ctor.slot)?;
            let ty = self.expr(stores, slot.ty)?;
            let nfields = u64::from(ctor.recursive || ctor.field.is_some());
            let info = hash::constructor_info(&canonical(slot.name)?, slot.u, 0, nfields, &ty)?;
            let address = self.values[&Node::Address(ctor.slot)];
            self.constructed_members
                .insert(ctor.slot, hash::AddrInfo { address, info });
            rules.push(hash::RecRule {
                ctor: address,
                nfields,
                rhs: self.expr(stores, ctor.rhs)?,
            });
        }
        let rec = stores.slots.get(block.recursor)?;
        let rec_info = hash::recursor_info(&hash::RecursorInfo {
            name: canonical(rec.name)?,
            u: rec.u,
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: count,
            k: block.k(),
            ty: self.expr(stores, rec.ty)?,
            rules,
        })?;
        for (id, info) in [(block.inductive, ind_info), (block.recursor, rec_info)] {
            self.constructed_members.insert(
                id,
                hash::AddrInfo {
                    address: self.values[&Node::Address(id)],
                    info,
                },
            );
        }
        self.direct_blocks.insert(block.inductive, block);
        Ok(())
    }

    fn compute(&mut self, stores: &Stores<'_>, root: Node) -> Result<hash::Digest> {
        // Same-store edges decrease by id. Slot/expression edges may cross stores,
        // so track the active path as well. The stack is independent of term depth.
        let mut pending = vec![(root, false)];
        let mut active = FxHashSet::default();
        while let Some((node, expanded)) = pending.pop() {
            if expanded {
                let value = self.combine(stores, node)?;
                self.values.insert(node, value);
                active.remove(&node);
                continue;
            }
            if self.values.contains_key(&node) {
                continue;
            }
            require(active.insert(node), "cyclic declaration digest dependency")?;
            pending.push((node, true));
            self.push_children(stores, node, &mut pending)?;
        }
        Ok(self.values[&root])
    }

    fn push_children(
        &self,
        stores: &Stores<'_>,
        node: Node,
        pending: &mut Vec<(Node, bool)>,
    ) -> Result<()> {
        use Node::*;
        let mut push = |child| pending.push((child, false));
        let child_expr = if matches!(node, OpenExpr(_)) {
            OpenExpr
        } else {
            Expr
        };
        match node {
            Address(id) => {
                if !self.imported.contains_key(&id) {
                    let slot = stores.slots.get(id)?;
                    push(Expr(slot.ty));
                    if matches!(slot.kind, SlotKind::Definition | SlotKind::Opaque) {
                        push(Expr(slot.value.expect("checked admitted value")));
                    }
                }
            }
            Expr(id) | OpenExpr(id) => match stores.expressions.get(id)?.node {
                ExprNode::Bvar { .. } => (),
                ExprNode::Fvar { ty, .. } if matches!(node, OpenExpr(_)) => push(OpenExpr(ty)),
                ExprNode::Fvar { .. } => return Err(Error("cannot digest a free variable".into())),
                ExprNode::Sort { level } => push(Level(level)),
                ExprNode::Const { slot, levels } => {
                    push(Address(slot));
                    push(Levels(levels));
                }
                ExprNode::App { function, argument } => {
                    push(child_expr(function));
                    push(child_expr(argument));
                }
                ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                    push(child_expr(domain));
                    push(child_expr(body));
                }
                ExprNode::Let { ty, value, body } => {
                    push(child_expr(ty));
                    push(child_expr(value));
                    push(child_expr(body));
                }
                ExprNode::Proj {
                    structure, target, ..
                } => {
                    push(Address(structure));
                    push(child_expr(target));
                }
                ExprNode::Nat { .. } | ExprNode::Str { .. } => (),
            },
            Level(id) => match stores.levels.get(id)?.node {
                LevelNode::Zero | LevelNode::Param { .. } => (),
                LevelNode::Succ { level } => push(Level(level)),
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                    push(Level(left));
                    push(Level(right));
                }
            },
            Levels(mut id) => {
                while let ArrayNode::Snoc { prefix, entry } = stores.level_arrays.get(id)?.node {
                    push(Level(entry));
                    id = prefix;
                }
            }
        }
        Ok(())
    }

    fn combine(&self, stores: &Stores<'_>, node: Node) -> Result<hash::Digest> {
        use Node::*;
        let addr = |id| &self.values[&Address(id)];
        let child_expr = if matches!(node, OpenExpr(_)) {
            OpenExpr
        } else {
            Expr
        };
        let expr = |id| &self.values[&child_expr(id)];
        let level = |id| &self.values[&Level(id)];
        let levels = |id| &self.values[&Levels(id)];
        Ok(match node {
            Address(id) => {
                if let Some(&address) = self.imported.get(&id) {
                    address
                } else {
                    let slot = stores.slots.get(id)?;
                    let value = if matches!(slot.kind, SlotKind::Definition | SlotKind::Opaque) {
                        slot.value.map(|id| *expr(id))
                    } else {
                        None
                    };
                    declaration_hash(
                        &slot.kind,
                        slot.u,
                        canonical(slot.name)?,
                        *expr(slot.ty),
                        value,
                    )?
                    .address
                }
            }
            Expr(id) | OpenExpr(id) => match stores.expressions.get(id)?.node {
                ExprNode::Bvar { index } => hash::expr_bvar(index)?,
                ExprNode::Fvar { level, ty } if matches!(node, OpenExpr(_)) => {
                    hash::expr_fvar(level, expr(ty))?
                }
                ExprNode::Fvar { .. } => unreachable!("rejected when finding digest dependencies"),
                ExprNode::Sort { level: id } => hash::expr_sort(level(id)),
                ExprNode::Const { slot, levels: id } => hash::expr_const(addr(slot), levels(id)),
                ExprNode::App { function, argument } => {
                    hash::expr_app(expr(function), expr(argument))
                }
                ExprNode::Lam { domain, body } => hash::expr_lam(expr(domain), expr(body)),
                ExprNode::Pi { domain, body } => hash::expr_pi(expr(domain), expr(body)),
                ExprNode::Let { ty, value, body } => {
                    hash::expr_let(expr(ty), expr(value), expr(body))
                }
                ExprNode::Proj {
                    structure,
                    index,
                    target,
                } => hash::expr_proj(addr(structure), index, expr(target))?,
                ExprNode::Nat { ref digits } => hash::expr_nat_digits(digits)?,
                ExprNode::Str { ref value } => hash::expr_str(value)?,
            },
            Level(id) => match stores.levels.get(id)?.node {
                LevelNode::Zero => hash::level_zero(),
                LevelNode::Param { index } => hash::level_param(index)?,
                LevelNode::Succ { level: id } => hash::level_succ(level(id)),
                LevelNode::Max { left, right } => hash::level_max(level(left), level(right)),
                LevelNode::Imax { left, right } => hash::level_imax(level(left), level(right)),
            },
            Levels(mut id) => {
                let mut values = Vec::new();
                while let ArrayNode::Snoc { prefix, entry } = stores.level_arrays.get(id)?.node {
                    values.push(*level(entry));
                    id = prefix;
                }
                values.reverse();
                hash::level_list(&values)?
            }
        })
    }
}

pub(crate) fn declaration_hash(
    kind: &SlotKind,
    u: u64,
    name: hash::Digest,
    ty: hash::Digest,
    value: Option<hash::Digest>,
) -> Result<hash::AddrInfo> {
    Ok(match kind {
        kind if kind.quotient_index().is_some() => {
            hash::quotient::package().members[kind.quotient_index().unwrap()].hashes
        }
        SlotKind::Axiom => hash::axiom(u, &name, &ty)?,
        SlotKind::Theorem => hash::theorem(u, &name, &ty)?,
        SlotKind::Definition => {
            hash::definition(u, &name, &ty, &value.expect("definition opening"))?
        }
        SlotKind::Opaque => hash::opaque(u, &name, &ty, &value.expect("opaque opening"))?,
        _ => {
            return Err(Error(
                "import-only slot has no base declaration hash".into(),
            ))
        }
    })
}
