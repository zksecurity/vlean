use rustc_hash::FxHashMap;
use vlean_cert::{
    ArrayNode, AxiomSet, Certificate, ExprNode, Expression, ExpressionArray, Id, Level, LevelArray,
    LevelNode, Slot, SlotKind, Store,
};
use vlean_hash as hash;

use crate::{canonical, natural, require, Error, Result};

pub(crate) struct Table<'a, T> {
    name: &'static str,
    rows: FxHashMap<Id, &'a T>,
}

impl<'a, T> Table<'a, T> {
    fn new(name: &'static str, store: &'a Store<T>) -> Result<Self> {
        require(store.providers > 0, "zero store provider count")?;
        let mut last = FxHashMap::default();
        let mut rows = FxHashMap::default();
        for row in &store.rows {
            let id = row
                .id(store.providers)
                .ok_or_else(|| Error(format!("invalid {name} row identifier")))?;
            natural(id)?;
            if last
                .insert(row.tag, row.seq)
                .is_some_and(|seq| seq >= row.seq)
            {
                return Err(Error(format!(
                    "{name} sequence does not increase within provider"
                )));
            }
            rows.insert(id, &row.node);
        }
        Ok(Self { name, rows })
    }

    pub fn get(&self, id: Id) -> Result<&'a T> {
        self.rows
            .get(&id)
            .copied()
            .ok_or_else(|| Error(format!("missing {} {id}", self.name)))
    }

    fn child(&self, parent: Id, child: Id) -> Result<&'a T> {
        if child >= parent {
            return Err(Error(format!(
                "{} {parent} references non-earlier child {child}",
                self.name
            )));
        }
        self.get(child)
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id, &'a T)> + '_ {
        self.rows.iter().map(|(&id, &node)| (id, node))
    }
}

pub(crate) struct Stores<'a> {
    pub expressions: Table<'a, Expression>,
    pub levels: Table<'a, Level>,
    pub expression_arrays: Table<'a, ExpressionArray>,
    pub level_arrays: Table<'a, LevelArray>,
    pub slots: Table<'a, Slot>,
    pub axioms: Table<'a, AxiomSet>,
    private_exprs: FxHashMap<Id, bool>,
    level_flags: FxHashMap<Id, (bool, bool)>,
    empty_axioms: hash::Digest,
    unions: FxHashMap<Vec<Id>, hash::Digest>,
}

impl<'a> Stores<'a> {
    pub fn new(cert: &'a Certificate, rank_limit: u64) -> Result<Self> {
        let mut axioms = Table {
            name: "axiom set",
            rows: FxHashMap::default(),
        };
        for set in &cert.stores.axiom_sets {
            natural(set.id)?;
            require(
                axioms.rows.insert(set.id, set).is_none(),
                "duplicate axiom set identifier",
            )?;
            let digest = canonical(set.digest)?;
            if let Some(addresses) = &set.addresses {
                require(
                    addresses.windows(2).all(|pair| pair[0] < pair[1]),
                    "axiom set is not strictly sorted",
                )?;
                let addresses = addresses
                    .iter()
                    .copied()
                    .map(canonical)
                    .collect::<Result<Vec<_>>>()?;
                require(
                    digest == hash::axiom_set(&addresses)?,
                    "axiom set digest mismatch",
                )?;
            }
        }
        let mut stores = Self {
            expressions: Table::new("expression", &cert.stores.expressions)?,
            levels: Table::new("level", &cert.stores.levels)?,
            expression_arrays: Table::new("expression array", &cert.stores.expression_arrays)?,
            level_arrays: Table::new("level array", &cert.stores.level_arrays)?,
            slots: Table::new("slot", &cert.slots)?,
            axioms,
            private_exprs: FxHashMap::default(),
            level_flags: FxHashMap::default(),
            empty_axioms: hash::axiom_set(&[])?,
            unions: FxHashMap::default(),
        };
        stores.validate(rank_limit)?;
        Ok(stores)
    }

    pub fn level_flags(&self, id: Id) -> Result<(bool, bool)> {
        self.level_flags
            .get(&id)
            .copied()
            .ok_or_else(|| Error(format!("missing level {id}")))
    }

    pub fn declaration_expr(&self, id: Id, universes: u64) -> Result<()> {
        let expr = self.expressions.get(id)?;
        require(
            expr.lbr == 0 && expr.fvb == 0 && expr.lpb <= universes,
            "declaration expression is open or uses undeclared universe parameters",
        )
    }

    pub fn axiom_union(&mut self, ids: &[Id], added: Option<hash::Digest>) -> Result<hash::Digest> {
        let mut active = Vec::new();
        for &id in ids {
            let set = self.axioms.get(id)?;
            if set.digest != hash::to_u32s(&self.empty_axioms) {
                active.push((set.digest, id));
            }
        }
        active.sort_unstable();
        let mut ids = Vec::new();
        let mut previous = None;
        for (digest, id) in active {
            // Prefer an available opening when equivalent axiom sets use multiple ids.
            if previous == Some(digest) {
                if self.axioms.get(id)?.addresses.is_some() {
                    *ids.last_mut().expect("previous set") = id;
                }
            } else {
                ids.push(id);
                previous = Some(digest);
            }
        }
        if added.is_none() {
            match ids.as_slice() {
                [] => return Ok(self.empty_axioms),
                [id] => return canonical(self.axioms.get(*id)?.digest),
                _ => (),
            }
            if let Some(&digest) = self.unions.get(&ids) {
                return Ok(digest);
            }
        }
        let mut addresses = Vec::new();
        for &id in &ids {
            let set = self.axioms.get(id)?;
            let opening = set
                .addresses
                .as_ref()
                .ok_or_else(|| Error(format!("axiom set {id} must be opened for union")))?;
            addresses.extend(opening.iter().copied().map(hash::from_u32s));
        }
        addresses.extend(added);
        let digest = hash::axiom_set(&addresses)?;
        if added.is_none() {
            self.unions.insert(ids, digest);
        }
        Ok(digest)
    }

    fn validate(&mut self, rank_limit: u64) -> Result<()> {
        let mut levels: Vec<_> = self.levels.iter().collect();
        levels.sort_unstable_by_key(|(id, _)| *id);
        for (id, level) in levels {
            let lpb = match level.node {
                LevelNode::Zero => 0,
                LevelNode::Param { index } => natural(index)? + 1,
                LevelNode::Succ { level } => self.levels.child(id, level)?.lpb,
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => self
                    .levels
                    .child(id, left)?
                    .lpb
                    .max(self.levels.child(id, right)?.lpb),
            };
            let flags = match level.node {
                LevelNode::Zero => (true, false),
                LevelNode::Param { .. } => (false, false),
                LevelNode::Succ { .. } => (false, true),
                LevelNode::Max { left, right } => {
                    let (lz, lp) = self.level_flags(left)?;
                    let (rz, rp) = self.level_flags(right)?;
                    (lz && rz, lp || rp)
                }
                LevelNode::Imax { right, .. } => self.level_flags(right)?,
            };
            self.level_flags.insert(id, flags);
            natural(level.lpb)?;
            require(level.lpb == lpb, "level lpb mismatch")?;
        }
        for (id, array) in self.level_arrays.iter() {
            let (len, lpb) = match array.node {
                ArrayNode::Nil => (0, 0),
                ArrayNode::Snoc { prefix, entry } => {
                    let prefix = self.level_arrays.child(id, prefix)?;
                    (
                        natural(prefix.len)? + 1,
                        prefix.lpb.max(self.levels.get(entry)?.lpb),
                    )
                }
            };
            natural(array.len)?;
            require(
                (array.len, array.lpb) == (len, lpb),
                "level array attributes mismatch",
            )?;
        }
        for (id, slot) in self.slots.iter() {
            natural(slot.u)?;
            let _ = canonical(slot.name)?;
            self.axioms.get(slot.ax)?;
            self.declaration_expr(slot.ty, slot.u)?;
            if let Some(value) = slot.value {
                self.declaration_expr(value, slot.u)?;
                require(
                    matches!(
                        slot.kind,
                        SlotKind::Definition | SlotKind::Theorem | SlotKind::Opaque
                    ),
                    "slot kind has no value",
                )?;
            }
            require(
                !slot.role.is_private()
                    || matches!(
                        slot.kind,
                        SlotKind::Inductive | SlotKind::Constructor | SlotKind::Recursor
                    ),
                "private slot must be an inductive member",
            )?;
            if let Some(rank) = slot.role.admission_rank() {
                if rank == 0 || rank >= rank_limit {
                    return Err(Error(format!("slot {id} admission rank out of range")));
                }
                match slot.kind {
                    SlotKind::Axiom
                    | SlotKind::Inductive
                    | SlotKind::Constructor
                    | SlotKind::Recursor
                    | SlotKind::Quot
                    | SlotKind::QuotMk
                    | SlotKind::QuotLift
                    | SlotKind::QuotInd => (),
                    SlotKind::Definition | SlotKind::Theorem | SlotKind::Opaque => {
                        require(slot.value.is_some(), "admitted slot needs a value")?
                    }
                }
            }
        }
        // The union cache is disjoint from the expression table.
        let mut expressions: Vec<_> = self.expressions.iter().collect();
        expressions.sort_unstable_by_key(|&(id, _)| id);
        for (id, expression) in expressions {
            self.validate_expression(id, expression)
                .map_err(|error| Error(format!("expression {id}: {error}")))?;
            let private = expression.node.mentions_private(
                |slot| Ok(self.slots.get(slot)?.role.is_private()),
                |child| {
                    self.private_exprs
                        .get(&child)
                        .copied()
                        .ok_or_else(|| Error("missing expression child".into()))
                },
            )?;
            self.private_exprs.insert(id, private);
        }
        for (_, slot) in self.slots.iter() {
            if !slot.role.is_private() {
                self.public_expression(slot.ty)?;
            }
            if let Some(value) = slot.value {
                self.public_expression(value)?;
            }
        }
        for (id, array) in self.expression_arrays.iter() {
            let attrs = match array.node {
                ArrayNode::Nil => (0, 0, 0),
                ArrayNode::Snoc { prefix, entry } => {
                    let prefix = self.expression_arrays.child(id, prefix)?;
                    let entry = self.expressions.get(entry)?;
                    (
                        natural(prefix.len)? + 1,
                        prefix.lbr.max(entry.lbr),
                        prefix.fvb.max(entry.fvb),
                    )
                }
            };
            natural(array.len)?;
            require(
                (array.len, array.lbr, array.fvb) == attrs,
                "expression array attributes mismatch",
            )?;
        }
        Ok(())
    }

    pub fn public_expression(&self, id: Id) -> Result<()> {
        require(
            self.private_exprs.get(&id) == Some(&false),
            "public expression mentions a private inductive member",
        )
    }

    fn validate_expression(&mut self, id: Id, expression: &Expression) -> Result<()> {
        let mut bounds = (0, 0, 0);
        let mut axioms = [0; 3];
        let mut count = 0;
        let mut child = |child, binder| -> Result<()> {
            let child = self.expressions.child(id, child)?;
            bounds.0 = bounds.0.max(child.lbr.saturating_sub(u64::from(binder)));
            bounds.1 = bounds.1.max(child.fvb);
            bounds.2 = bounds.2.max(child.lpb);
            axioms[count] = child.ax;
            count += 1;
            Ok(())
        };
        match expression.node {
            ExprNode::Bvar { index } => bounds.0 = natural(index)? + 1,
            ExprNode::Fvar { level, ty } => {
                let carried = self.expressions.child(id, ty)?;
                require(
                    carried.lbr == 0 && carried.fvb <= level,
                    "free-variable carried type is open or out of scope",
                )?;
                child(ty, false)?;
                bounds.1 = natural(level)? + 1;
            }
            ExprNode::Sort { level } => bounds.2 = self.levels.get(level)?.lpb,
            ExprNode::Const { slot, levels } => {
                bounds.2 = self.level_arrays.get(levels)?.lpb;
                axioms[0] = self.slots.get(slot)?.ax;
                count = 1;
            }
            ExprNode::App { function, argument } => {
                child(function, false)?;
                child(argument, false)?;
            }
            ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                child(domain, false)?;
                child(body, true)?;
            }
            ExprNode::Let { ty, value, body } => {
                child(ty, false)?;
                child(value, false)?;
                child(body, true)?;
            }
            ExprNode::Proj {
                structure,
                index,
                target,
            } => {
                natural(index)?;
                require(
                    self.slots.get(structure)?.kind == SlotKind::Inductive,
                    "projection structure is not inductive",
                )?;
                child(target, false)?;
            }
            ExprNode::Nat { ref digits } => {
                natural(digits.len() as u64)?;
                require(
                    digits.last() != Some(&0)
                        && digits.iter().all(|&digit| digit < 1 << hash::NAT_BASE_BITS),
                    "natural literal digits are not canonical",
                )?;
            }
            ExprNode::Str { ref value } => {
                natural(value.chars().count() as u64)?;
            }
        }
        let (lbr, fvb, lpb) = bounds;
        natural(lbr)?;
        natural(fvb)?;
        natural(lpb)?;
        require(
            (expression.lbr, expression.fvb, expression.lpb) == bounds,
            "expression bounds mismatch",
        )?;
        let digest = self.axiom_union(&axioms[..count], None)?;
        require(
            hash::to_u32s(&digest) == self.axioms.get(expression.ax)?.digest,
            "expression axiom set mismatch",
        )
    }
}
