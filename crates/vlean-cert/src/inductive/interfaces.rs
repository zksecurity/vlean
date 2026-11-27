//! Collect the data used by public inductive publication rows.
use super::{integer, Families};
use crate::{
    schema::SchemaError, ArrayNode, Certificate, ExprNode, ExpressionArray, Field, Id, Slot, Store,
};
use std::collections::{BTreeMap, HashMap};
use vlean_hash::{self as hash, inductive::Member, role, tag, Digest};

pub const CLAIM: &str = "inductive-interfaces";

pub struct Publication {
    pub slot: Id,
    pub fields: Vec<u64>,
    pub rules: BTreeMap<u64, Rule>,
}

#[derive(Clone, Copy)]
pub struct Rule {
    pub ctor: Id,
    pub fields: u64,
    pub rhs: Id,
}

pub struct Group {
    pub commitment: Digest,
    pub members: BTreeMap<Member, Publication>,
    pub positions: BTreeMap<Id, Member>,
}

fn error(message: &str) -> SchemaError {
    SchemaError(message.into())
}

/// Resolve certificate IDs through provider tags, including compacted and repacked stores.
pub struct Stores<'a> {
    slots: HashMap<Id, &'a Slot>,
    expressions: HashMap<Id, &'a ExprNode>,
    arrays: HashMap<Id, &'a ExpressionArray>,
}

fn index<T>(store: &Store<T>) -> Result<HashMap<Id, &T>, SchemaError> {
    store
        .rows
        .iter()
        .map(|row| {
            let id = row
                .id(store.providers)
                .ok_or_else(|| error("invalid interface store ID"))?;
            Ok((id, &row.node))
        })
        .collect()
}

impl<'a> Stores<'a> {
    pub fn new(cert: &'a Certificate) -> Result<Self, SchemaError> {
        Ok(Self {
            slots: index(&cert.slots)?,
            expressions: index(&cert.stores.expressions)?
                .into_iter()
                .map(|(id, expression)| (id, &expression.node))
                .collect(),
            arrays: index(&cert.stores.expression_arrays)?,
        })
    }

    fn slot(&self, id: Id) -> Result<&'a Slot, SchemaError> {
        self.slots
            .get(&id)
            .copied()
            .ok_or_else(|| error("invalid interface slot"))
    }

    fn expr(&self, id: Id) -> Result<&'a ExprNode, SchemaError> {
        self.expressions
            .get(&id)
            .copied()
            .ok_or_else(|| error("invalid interface expression"))
    }

    fn array(&self, id: Id) -> Result<&'a ExpressionArray, SchemaError> {
        self.arrays
            .get(&id)
            .copied()
            .ok_or_else(|| error("invalid interface expression array"))
    }

    fn len(&self, id: Id) -> Result<u64, SchemaError> {
        Ok(self.array(id)?.len)
    }

    fn entries(&self, mut id: Id) -> Result<Vec<Id>, SchemaError> {
        let mut entries = Vec::new();
        loop {
            match self.array(id)?.node {
                ArrayNode::Snoc { prefix, entry } if prefix < id => {
                    entries.push(entry);
                    id = prefix;
                }
                ArrayNode::Nil => break,
                _ => return Err(error("invalid interface array prefix")),
            }
        }
        entries.reverse();
        Ok(entries)
    }
}

impl Group {
    fn add(
        &mut self,
        role: u64,
        i: u64,
        j: u64,
        id: Id,
        fields: Vec<u64>,
    ) -> Result<(), SchemaError> {
        let pos = Member { role, i, j };
        if self.positions.insert(id, pos).is_some()
            || self
                .members
                .insert(
                    pos,
                    Publication {
                        slot: id,
                        fields,
                        rules: BTreeMap::new(),
                    },
                )
                .is_some()
        {
            return Err(error("duplicate inductive interface member"));
        }
        Ok(())
    }

    fn rule(&mut self, rec: Id, j: u64, item: Rule) -> Result<(), SchemaError> {
        let pos = self
            .positions
            .get(&rec)
            .ok_or_else(|| error("missing interface recursor"))?;
        if pos.role != role::RECURSOR
            || self
                .members
                .get_mut(pos)
                .unwrap()
                .rules
                .insert(j, item)
                .is_some()
        {
            return Err(error("duplicate or misplaced interface rule"));
        }
        Ok(())
    }
}

pub fn groups(
    cert: &Certificate,
    stores: &Stores<'_>,
) -> Result<BTreeMap<u64, Group>, SchemaError> {
    let mut groups = BTreeMap::new();
    for row in cert.rules.iter().filter(|row| row.rule == CLAIM) {
        crate::schema::catalog().validate_rule_shape(row)?;
        let rank = integer(row, "admission")?;
        let Field::Digest(words) = row.fields["interfaces"] else {
            return Err(error("invalid inductive interface digest"));
        };
        if words.iter().any(|&w| w >= 2013265921) {
            return Err(error("noncanonical inductive interface digest"));
        }
        let group = Group {
            commitment: hash::from_u32s(words),
            members: BTreeMap::new(),
            positions: BTreeMap::new(),
        };
        if groups.insert(rank, group).is_some() {
            return Err(error("duplicate inductive interface commitment"));
        }
    }

    let families = Families::new(&cert.rules)?;
    let mut nested = Vec::new();
    for row in &cert.rules {
        let n = |key| integer(row, key);
        let rank = row.rank.unwrap_or(0);
        match row.rule.as_str() {
            "adm-empty" | "adm-direct" | "adm-direct-prop" => {
                let [ind, rec] = [n("c")?, n("r")?];
                let group = groups
                    .get_mut(&rank)
                    .ok_or_else(|| error("missing inductive interface commitment"))?;
                let mut rules = Vec::new();
                let mut recursive = false;
                if row.rule != "adm-empty" {
                    let ctors = stores.entries(n("ctors")?)?;
                    let rhses = stores.entries(n("rules")?)?;
                    if ctors.len() != rhses.len() {
                        return Err(error("direct interface rule count mismatch"));
                    }
                    for (j, (entry, rhs)) in ctors.into_iter().zip(rhses).enumerate() {
                        let ExprNode::Const { slot: ctor, .. } = *stores.expr(entry)? else {
                            return Err(error("expected constructor in direct interface"));
                        };
                        let ctor_slot = stores.slot(ctor)?;
                        let nf = match *stores.expr(ctor_slot.ty)? {
                            ExprNode::Pi { domain, body } => {
                                recursive |= domain == body;
                                1
                            }
                            _ => 0,
                        };
                        group.add(
                            role::CONSTRUCTOR,
                            0,
                            j as u64,
                            ctor,
                            vec![ctor_slot.u, 0, nf],
                        )?;
                        rules.push(Rule {
                            ctor,
                            fields: nf,
                            rhs,
                        });
                    }
                }
                let count = rules.len() as u64;
                let k = u64::from(row.rule == "adm-direct-prop" && count == 1 && !recursive);
                group.add(
                    role::INDUCTIVE,
                    0,
                    0,
                    ind,
                    vec![stores.slot(ind)?.u, 0, 0, count, u64::from(recursive)],
                )?;
                group.add(
                    role::RECURSOR,
                    0,
                    0,
                    rec,
                    vec![stores.slot(rec)?.u, 0, 0, 1, count, k, count],
                )?;
                for (j, rule) in rules.into_iter().enumerate() {
                    group.rule(rec, j as u64, rule)?;
                }
            }
            "adm-family-block" => {
                let block = n("block")?;
                let members = families.members(block, rank);
                let head = members
                    .first()
                    .ok_or_else(|| error("missing inductive interface family"))?;
                if stores.slot(integer(head, "c")?)?.role.is_private() {
                    continue;
                }
                let group = groups
                    .get_mut(&rank)
                    .ok_or_else(|| error("missing inductive interface commitment"))?;
                let np = stores.len(n("params")?)?;
                let count = stores.len(block)?;
                let minors = stores.len(n("minors")?)?;
                let mut recursive = false;
                for member in members {
                    for ctor in families.constructors(block, rank, integer(member, "i")?) {
                        recursive |= integer(ctor, "is_rec")? == 1;
                    }
                }
                for member in members {
                    let n = |key| integer(member, key);
                    let [i, ind, rec] = [n("i")?, n("c")?, n("r")?];
                    let ni = stores.len(n("indices")?)?;
                    let nctors = stores.len(n("ctors")?)?;
                    group.add(
                        role::INDUCTIVE,
                        i,
                        0,
                        ind,
                        vec![stores.slot(ind)?.u, np, ni, nctors, u64::from(recursive)],
                    )?;
                    group.add(
                        role::RECURSOR,
                        i,
                        0,
                        rec,
                        vec![
                            stores.slot(rec)?.u,
                            np,
                            ni,
                            count,
                            minors,
                            n("has_k")?,
                            nctors,
                        ],
                    )?;
                    for ctor in families.constructors(block, rank, i) {
                        let j = integer(ctor, "j")?;
                        let id = integer(ctor, "k")?;
                        let fields = stores.len(integer(ctor, "fields")?)?;
                        group.add(
                            role::CONSTRUCTOR,
                            i,
                            j,
                            id,
                            vec![stores.slot(id)?.u, np, fields],
                        )?;
                        group.rule(
                            rec,
                            j,
                            Rule {
                                ctor: id,
                                fields,
                                rhs: integer(ctor, "rhs")?,
                            },
                        )?;
                    }
                }
            }
            "nested-publish-type" | "nested-publish-aux" => {
                let group = groups
                    .get_mut(&rank)
                    .ok_or_else(|| error("missing nested interface commitment"))?;
                let [i, rec, np, ni, nctors] = [n("i")?, n("r")?, n("np")?, n("ni")?, n("nctors")?];
                group.add(
                    role::RECURSOR,
                    i,
                    0,
                    rec,
                    vec![
                        stores.slot(rec)?.u,
                        np,
                        ni,
                        n("count")?,
                        n("nminors")?,
                        0,
                        nctors,
                    ],
                )?;
                if row.rule == "nested-publish-type" {
                    group.add(
                        role::INDUCTIVE,
                        i,
                        0,
                        n("c")?,
                        vec![n("u")?, np, ni, nctors, n("is_rec")?],
                    )?;
                }
            }
            "nested-publish-ctor" | "nested-publish-rule" => nested.push(row),
            _ => (),
        }
    }
    for row in nested {
        let n = |key| integer(row, key);
        let group = groups
            .get_mut(&row.rank.unwrap_or(0))
            .ok_or_else(|| error("missing nested interface commitment"))?;
        let [rec, j, ctor, fields, rhs] = [n("r")?, n("j")?, n("k")?, n("nfields")?, n("rhs")?];
        group.rule(rec, j, Rule { ctor, fields, rhs })?;
        if row.rule == "nested-publish-ctor" {
            group.add(
                role::CONSTRUCTOR,
                n("i")?,
                j,
                ctor,
                vec![n("u")?, n("np")?, fields],
            )?;
        }
    }
    if groups.values().any(|group| group.members.is_empty()) {
        return Err(error("inductive interface commitment lacks members"));
    }
    Ok(groups)
}

#[derive(Clone, Copy)]
pub enum Input {
    Expr(Id),
    Levels(Id),
    Address(Id),
}

pub struct Opening<'a> {
    pub expressions: BTreeMap<Id, Digest>,
    pub stores: &'a Stores<'a>,
    pub group: &'a Group,
}

impl Opening<'_> {
    pub fn reference<E>(
        &self,
        slot: Id,
        input: &mut impl FnMut(Input) -> Result<Digest, E>,
    ) -> Result<Digest, E>
    where
        E: From<SchemaError> + From<hash::HashError>,
    {
        Ok(match self.group.positions.get(&slot) {
            Some(member) => member.reference()?,
            None => input(Input::Address(slot))?,
        })
    }

    pub fn expression<E>(
        &mut self,
        root: Id,
        input: &mut impl FnMut(Input) -> Result<Digest, E>,
    ) -> Result<Digest, E>
    where
        E: From<SchemaError> + From<hash::HashError>,
    {
        let mut pending = vec![(root, false)];
        while let Some((id, expanded)) = pending.pop() {
            if self.expressions.contains_key(&id) {
                continue;
            }
            let node = self.stores.expr(id)?;
            if !expanded {
                pending.push((id, true));
                let mut add = |child: Id| pending.push((child, false));
                match *node {
                    ExprNode::Pi { domain, body } | ExprNode::Lam { domain, body } => {
                        add(body);
                        add(domain);
                    }
                    ExprNode::App { function, argument } => {
                        add(argument);
                        add(function);
                    }
                    ExprNode::Let { ty, value, body } => {
                        add(body);
                        add(value);
                        add(ty);
                    }
                    ExprNode::Proj { target, .. } => add(target),
                    _ => (),
                }
                continue;
            }
            let get = |id| &self.expressions[&id];
            let digest = match *node {
                ExprNode::Const { slot, levels } => hash::expr_const(
                    &self.reference(slot, input)?,
                    &input(Input::Levels(levels))?,
                ),
                ExprNode::Proj {
                    structure,
                    index,
                    target,
                } => hash::expr_proj(&self.reference(structure, input)?, index, get(target))?,
                ExprNode::Pi { domain, body } => hash::expr_pi(get(domain), get(body)),
                ExprNode::Lam { domain, body } => hash::expr_lam(get(domain), get(body)),
                ExprNode::App { function, argument } => {
                    hash::expr_app(get(function), get(argument))
                }
                ExprNode::Let { ty, value, body } => hash::expr_let(get(ty), get(value), get(body)),
                ExprNode::Fvar { .. } => {
                    return Err(error("free variable in inductive interface").into())
                }
                _ => input(Input::Expr(id))?,
            };
            self.expressions.insert(id, digest);
        }
        Ok(self.expressions[&root])
    }

    pub fn seed<E>(
        &mut self,
        role: u64,
        item: &Publication,
        input: &mut impl FnMut(Input) -> Result<Digest, E>,
    ) -> Result<Digest, E>
    where
        E: From<SchemaError> + From<hash::HashError>,
    {
        let tag = match role {
            role::INDUCTIVE => tag::INFO_IND,
            role::CONSTRUCTOR => tag::INFO_CTOR,
            _ => tag::INFO_REC,
        };
        let ty = self.expression(self.stores.slot(item.slot)?.ty, input)?;
        Ok(hash::hash_tagged(tag, &item.fields, &[ty])?)
    }

    pub fn rule<E>(
        &mut self,
        rule: Rule,
        input: &mut impl FnMut(Input) -> Result<Digest, E>,
    ) -> Result<Digest, E>
    where
        E: From<SchemaError> + From<hash::HashError>,
    {
        Ok(hash::rec_rule(&hash::RecRule {
            ctor: self.reference(rule.ctor, input)?,
            nfields: rule.fields,
            rhs: self.expression(rule.rhs, input)?,
        })?)
    }
}
