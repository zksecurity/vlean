use std::collections::{BTreeMap, BTreeSet};

use super::{
    interactions::{self, Trace, Traces},
    lookup_eval::{self, LookupPlan},
};
use eyre::{ensure, eyre, Result, WrapErr};
use openvm_stark_backend::{
    calculate_n_logup, keygen::types::MultiStarkVerifyingKey, p3_maybe_rayon::prelude::*,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use rustc_hash::{FxHashMap, FxHashSet};
use vlean_cert::{ArrayNode, Certificate, ExprNode, Field, Id, LevelNode, SlotKind, SlotRole};
use vlean_circuit::SC;
use vlean_hash::{self as hash, Digest, F};

use vlean_circuit::{
    air::{Bus, Group, Spec},
    store::{EA_FIELDS, EXPR_FIELDS, LA_FIELDS, LEVEL_FIELDS, SLOT_FIELDS},
    KernelCircuit, Table,
};

use super::{
    eval::{GroupWitness, Inputs, Records, SpecWitness},
    hash_witness::{DirectBlock, Hashes, Node},
    normalize::{self, digest, expr_kind, level_kind, slot_kind},
};

fn integer(n: u64) -> Result<F> {
    ensure!(
        n < u64::from(F::ORDER_U32),
        "integer {n} exceeds BabyBear field"
    );
    Ok(F::from_u64(n))
}

mod family_axioms;
mod interfaces;
mod names;

fn valid() -> Inputs {
    Inputs::from_iter([("valid".into(), F::ONE)])
}

fn field(row: &mut Inputs, key: &str, n: u64) -> Result<()> {
    row.insert(key.into(), integer(n)?);
    Ok(())
}

fn limbs(row: &mut Inputs, key: &str, d: Digest) {
    for (i, x) in d.into_iter().enumerate() {
        row.insert(format!("{key}.{i}"), x);
    }
}

fn read_id(row: &vlean_cert::RuleInstance, key: &str) -> Id {
    let Field::Integer(id) = row.fields[key] else {
        unreachable!()
    };
    id
}

fn input_fields(row: &mut Inputs, fields: &vlean_cert::Fields) -> Result<()> {
    for (key, field) in fields {
        match *field {
            Field::Integer(n) => {
                row.insert(key.clone(), integer(n)?);
            }
            Field::Digest(d) => limbs(row, key, digest(d)?),
            Field::Digests(_) => (),
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
struct Set {
    digest: Digest,
    opening: Option<Vec<(Digest, Digest)>>,
}

impl Set {
    fn new(digest: Digest, opening: Option<Vec<Digest>>) -> Self {
        let opening = opening.map(|addresses| {
            let mut chain = hash::hash_tagged(hash::tag::AXSET, &[addresses.len() as u64], &[])
                .expect("bounded axiom set");
            addresses
                .into_iter()
                .map(|address| {
                    chain = hash::compress(&chain, &address);
                    (address, chain)
                })
                .collect()
        });
        Self { digest, opening }
    }
}

#[derive(Default)]
struct Witness {
    name_parts: FxHashMap<(Digest, u64, vlean_cert::NameComponent, bool), Digest>,
    rows: BTreeMap<String, Vec<Inputs>>,
    records: Records,
    public: BTreeMap<String, Vec<F>>,
    sets: FxHashMap<Id, Set>,
    block_axioms: FxHashMap<(Id, Id), Id>,
    family_axioms: FxHashMap<(Id, u64), family_axioms::FamilyAxioms>,
    nested_axioms: FxHashMap<Id, family_axioms::NestedAxioms>,
}

impl Witness {
    fn row(&mut self, name: &str, row: Inputs) {
        self.rows.entry(name.into()).or_default().push(row);
    }

    fn store(
        &mut self,
        name: &str,
        bus: Bus,
        id: Id,
        fields: &[&str],
        scalars: &[u64],
        digests: &[(&str, Digest)],
    ) -> Result<()> {
        let mut row = valid();
        field(&mut row, "seq", if bus == Bus::Expr { id / 4 } else { id })?;
        assert_eq!(fields.len(), scalars.len());
        let mut payload = Vec::new();
        for (&key, &n) in fields.iter().zip(scalars) {
            let value = integer(n)?;
            row.insert(key.into(), value);
            payload.push(value);
        }
        for &(key, digest) in digests {
            limbs(&mut row, key, digest);
            payload.extend(digest);
        }
        self.records.insert((bus, integer(id)?), payload);
        self.row(name, row);
        Ok(())
    }

    fn stores(&mut self, cert: &Certificate, hashes: &Hashes<'_>) -> Result<()> {
        let mut private_exprs = FxHashMap::default();
        for row in &cert.stores.expressions.rows {
            use ExprNode::*;
            let e = &row.node;
            let id = row.id(4).unwrap();
            let mut digests = Vec::new();
            let [x, y, z] = match e.node {
                Bvar { index } => [index, 0, 0],
                Fvar { level, ty } => [level, ty, 0],
                Sort { level } => [level, 0, 0],
                Const { slot, levels } => [slot, levels, 0],
                App { function, argument } => [function, argument, 0],
                Lam { domain, body } | Pi { domain, body } => [domain, body, 0],
                Let { ty, value, body } => [ty, value, body],
                Proj {
                    structure,
                    index,
                    target,
                } => [structure, index, target],
                Nat { ref digits } => {
                    digests.push(("literal-hash", hashes.values[&Node::Expr(id)]));
                    self.packed_literal(id, hash::tag::EXPR_NAT, digits)?;
                    [digits.len() as u64, 0, 0]
                }
                Str { ref value } => {
                    let scalars: Vec<_> = value.chars().map(u32::from).collect();
                    digests.push(("literal-hash", hashes.values[&Node::Expr(id)]));
                    self.packed_literal(id, hash::tag::EXPR_STR, &scalars)?;
                    [scalars.len() as u64, 0, 0]
                }
            };
            self.store(
                &format!("expression-{}", row.tag),
                Bus::Expr,
                id,
                &EXPR_FIELDS,
                &[
                    expr_kind(&e.node).into(),
                    x,
                    y,
                    z,
                    e.lbr,
                    e.fvb,
                    e.lpb,
                    e.ax,
                ],
                &digests,
            )?;
            let private = e.node.mentions_private(
                |slot| {
                    cert.slots
                        .rows
                        .get(slot as usize)
                        .map(|row| row.node.role.is_private())
                        .ok_or_else(|| eyre!("missing slot {slot}"))
                },
                |child| {
                    private_exprs
                        .get(&child)
                        .copied()
                        .ok_or_else(|| eyre!("missing expression child {child}"))
                },
            )?;
            private_exprs.insert(id, private);
            let stored = self
                .rows
                .get_mut(&format!("expression-{}", row.tag))
                .unwrap();
            field(stored.last_mut().unwrap(), "private", u64::from(private))?;
            self.records.insert(
                (Bus::ExprPrivate, integer(id)?),
                vec![F::from_bool(private)],
            );
        }
        let mut flags: Vec<[bool; 2]> = Vec::with_capacity(cert.stores.levels.rows.len());
        for row in &cert.stores.levels.rows {
            let ([x, y], [zero, positive]) = match row.node.node {
                LevelNode::Zero => ([0, 0], [true, false]),
                LevelNode::Param { index } => ([index, 0], [false, false]),
                LevelNode::Succ { level } => ([level, 0], [false, true]),
                LevelNode::Max { left, right } => {
                    let [lz, lp] = flags
                        .get(left as usize)
                        .copied()
                        .ok_or_else(|| eyre!("level child is out of order"))?;
                    let [rz, rp] = flags
                        .get(right as usize)
                        .copied()
                        .ok_or_else(|| eyre!("level child is out of order"))?;
                    ([left, right], [lz && rz, lp || rp])
                }
                LevelNode::Imax { left, right } => (
                    [left, right],
                    flags
                        .get(right as usize)
                        .copied()
                        .ok_or_else(|| eyre!("level child is out of order"))?,
                ),
            };
            flags.push([zero, positive]);
            self.store(
                "level-store",
                Bus::Level,
                row.seq,
                &LEVEL_FIELDS,
                &[
                    level_kind(&row.node.node).into(),
                    x,
                    y,
                    row.node.lpb,
                    zero.into(),
                    positive.into(),
                ],
                &[],
            )?;
        }
        let array = |node: &ArrayNode| match *node {
            ArrayNode::Nil => [0, 0, 0],
            ArrayNode::Snoc { prefix, entry } => [1, prefix, entry],
        };
        for row in &cert.stores.expression_arrays.rows {
            let e = &row.node;
            let [snoc, prefix, entry] = array(&e.node);
            self.store(
                "expression-array-store",
                Bus::ExprArray,
                row.seq,
                &EA_FIELDS,
                &[snoc, prefix, entry, e.len, e.lbr, e.fvb],
                &[],
            )?;
        }
        for row in &cert.stores.level_arrays.rows {
            let e = &row.node;
            let [snoc, prefix, entry] = array(&e.node);
            self.store(
                "level-array-store",
                Bus::LevelArray,
                row.seq,
                &LA_FIELDS,
                &[snoc, prefix, entry, e.len, e.lpb],
                &[],
            )?;
        }
        let exports: FxHashSet<_> = cert.declaration_exports().collect();
        let mut public_names = Vec::new();
        for row in &cert.slots.rows {
            let slot = &row.node;
            let rank = slot.role.admission_rank().unwrap_or(0);
            let private = slot.role.is_private();
            self.store(
                "slot-store",
                Bus::Slot,
                row.seq,
                &SLOT_FIELDS,
                &[
                    slot_kind(&slot.kind).into(),
                    slot.u,
                    slot.ty,
                    slot.value.unwrap_or(0),
                    u64::from(slot.value.is_some()),
                    slot.ax,
                    rank,
                ],
                &[
                    ("name", digest(slot.name)?),
                    ("address", hashes.values[&Node::Address(row.seq)]),
                ],
            )?;
            let slot_row = self.rows.get_mut("slot-store").unwrap().last_mut().unwrap();
            field(slot_row, "private", u64::from(private))?;
            self.records.insert(
                (Bus::SlotPrivate, integer(row.seq)?),
                vec![F::from_bool(private)],
            );
            if rank != 0 {
                let scoped = self.name_components(&slot.name_components)?;
                let slot_row = self.rows.get_mut("slot-store").unwrap().last_mut().unwrap();
                field(slot_row, "macro-scoped", u64::from(scoped))?;
                field(slot_row, "name-depth", slot.name_components.len() as u64)?;
            }
            if !private {
                public_names.push((slot.name, row.seq));
            }
            if exports.contains(&row.seq) {
                self.rows
                    .get_mut("slot-store")
                    .unwrap()
                    .last_mut()
                    .unwrap()
                    .insert("exported".into(), F::ONE);
            }
        }
        public_names.sort_unstable();
        for (name, slot) in public_names {
            let mut row = valid();
            field(&mut row, "slot", slot)?;
            limbs(&mut row, "name", digest(name)?);
            self.row("public-slot-names", row);
        }
        for (&node, &hash) in &hashes.values {
            let (bus, id, name) = match node {
                Node::Open(id) => {
                    let kind =
                        expr_kind(&cert.stores.expressions.rows[(id / 4) as usize].node.node);
                    let bound = hashes.slot_bounds[&id];
                    let mut row = valid();
                    field(&mut row, "id", id)?;
                    field(&mut row, "bound", bound)?;
                    self.records.insert(
                        (Bus::OpenExprHash, integer(id)?),
                        [integer(bound)?].into_iter().chain(hash).collect(),
                    );
                    self.row(&format!("open-expression-{kind}"), row);
                    continue;
                }
                Node::Expr(id) => {
                    let kind =
                        expr_kind(&cert.stores.expressions.rows[(id / 4) as usize].node.node);
                    if matches!(kind, vlean_circuit::store::NAT | vlean_circuit::store::STR) {
                        self.records
                            .insert((Bus::ExprHash, integer(id)?), hash.to_vec());
                        continue;
                    }
                    (Bus::ExprHash, id, format!("digest-expression-{kind}"))
                }
                Node::Level(id) => {
                    let kind = level_kind(&cert.stores.levels.rows[id as usize].node.node);
                    (Bus::LevelHash, id, format!("digest-level-{kind}"))
                }
                Node::Levels(id) => {
                    self.records
                        .insert((Bus::LevelsHash, integer(id)?), hash.to_vec());
                    continue;
                }
                Node::Address(id) => {
                    self.records
                        .insert((Bus::Address, integer(id)?), hash.to_vec());
                    let class = vlean_hash::reserved::nat_primitive_class(&hash);
                    let elim = matches!(
                        cert.slots.rows[id as usize].node.kind,
                        SlotKind::Recursor | SlotKind::QuotLift | SlotKind::QuotInd
                    );
                    self.records.insert(
                        (Bus::NatOp, integer(id)?),
                        vec![F::from_u32(class), F::from_bool(elim)],
                    );
                    continue;
                }
                Node::BlockExpr(block, id) => {
                    self.block_expression(hashes, block, id)?;
                    continue;
                }
            };
            self.records.insert((bus, integer(id)?), hash.to_vec());
            let mut row = valid();
            field(&mut row, "id", id)?;
            self.row(&name, row);
        }
        self.interface_rows(hashes)?;
        for (&(id, total), &(prev, state)) in &hashes.chains {
            let mut row = valid();
            field(&mut row, "id", id)?;
            field(&mut row, "total", total)?;
            limbs(&mut row, "previous", prev);
            limbs(&mut row, "chain", state);
            self.row("digest-level-list", row);
        }
        for &(block, slot) in hashes.block_indices.keys() {
            let mut row = valid();
            field(&mut row, "block", block)?;
            field(&mut row, "slot", slot)?;
            match cert.stores.expression_arrays.rows[block as usize].node.node {
                ArrayNode::Nil => self.row("block-index-nil", row),
                ArrayNode::Snoc { prefix, .. } => {
                    let prior = hashes.block_indices[&(prefix, slot)];
                    field(&mut row, "old-hit", u64::from(prior.is_some()))?;
                    field(&mut row, "old-index", prior.unwrap_or(0))?;
                    self.row("block-index-snoc", row);
                }
            }
        }
        Ok(())
    }

    fn packed_literal(&mut self, id: Id, tag: u32, digits: &[u32]) -> Result<()> {
        let pack = |row: &mut Inputs, width: usize, data: &[u32]| -> Result<()> {
            for i in 0..width {
                let word = data.get(i).copied().unwrap_or(0);
                field(row, &format!("used{i}"), u64::from(i < data.len()))?;
                field(row, &format!("digit{i}"), u64::from(word))?;
                field(row, &format!("high{i}"), u64::from(word >= 0xe000))?;
            }
            Ok(())
        };
        let mut main = valid();
        field(&mut main, "id", id)?;
        field(&mut main, "nat-words", hash::nat_words(digits))?;
        field(
            &mut main,
            "nat-top",
            u64::from(digits.last().copied().unwrap_or(0)),
        )?;
        let (head, tail) = digits.split_at(digits.len().min(hash::INLINE));
        field(&mut main, "has-tail", u64::from(!tail.is_empty()))?;
        pack(&mut main, hash::INLINE, head)?;
        let mut start = head.len();
        let mut header = hash::header(tag, &[digits.len() as u64])?;
        for (limb, digit) in header[2..].iter_mut().zip(head) {
            *limb = F::from_u32(*digit);
        }
        let initial = hash::hash(&header, &[]);
        let mut chain = initial;
        for chunk in tail.chunks(8) {
            let mut row = valid();
            field(&mut row, "id", id)?;
            field(&mut row, "start", start as u64)?;
            field(&mut row, "end", (start + chunk.len()) as u64)?;
            pack(&mut row, 8, chunk)?;
            limbs(&mut row, "previous", chain);
            let word = std::array::from_fn(|i| F::from_u32(chunk.get(i).copied().unwrap_or(0)));
            limbs(&mut row, "initial", initial);
            chain = hash::compress(&chain, &word);
            start += chunk.len();
            limbs(&mut row, "chain", chain);
            self.row("literal-chunk", row);
        }
        limbs(&mut main, "chain", chain);
        self.row("literal-hash", main);
        Ok(())
    }

    fn block_expression(&mut self, hashes: &Hashes<'_>, block: Id, id: Id) -> Result<()> {
        let expr = &hashes.cert.stores.expressions.rows[(id / 4) as usize]
            .node
            .node;
        let mut row = valid();
        field(&mut row, "block", block)?;
        field(&mut row, "id", id)?;
        let children = match *expr {
            ExprNode::Const { slot, .. } => {
                if let Some(index) = hashes.block_indices[&(block, slot)] {
                    field(&mut row, "index", index)?;
                    self.row("block-digest-self", row);
                    return Ok(());
                }
                vec![]
            }
            ExprNode::App { function, argument } => vec![function, argument],
            ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => vec![domain, body],
            ExprNode::Let { ty, value, body } => vec![ty, value, body],
            ExprNode::Proj { target, .. } => vec![target],
            _ => vec![],
        };
        if !children.is_empty() {
            field(&mut row, "ax", self.block_axioms[&(block, id)])?;
        }
        for (j, child) in children.into_iter().enumerate() {
            field(
                &mut row,
                &format!("child-ax{j}"),
                self.block_axioms[&(block, child)],
            )?;
            limbs(
                &mut row,
                &format!("child{j}"),
                hashes.values[&Node::BlockExpr(block, child)],
            );
        }
        self.row(&format!("block-digest-{}", expr_kind(expr)), row);
        Ok(())
    }

    fn axiom_sets(&mut self, cert: &Certificate, hashes: &Hashes<'_>) -> Result<FxHashMap<Id, Id>> {
        self.sets
            .insert(0, Set::new(vlean_circuit::axiom::empty(), Some(vec![])));
        for set in &cert.stores.axiom_sets {
            let addresses = set
                .addresses
                .as_ref()
                .map(|items| items.iter().map(|&d| digest(d)).collect::<Result<Vec<_>>>())
                .transpose()?;
            self.sets
                .insert(set.id, Set::new(digest(set.digest)?, addresses));
        }
        self.family_axioms(cert, hashes)?;
        let mut singletons = FxHashMap::default();
        for row in &cert.slots.rows {
            if row.node.role == SlotRole::Imported || row.node.kind != SlotKind::Axiom {
                continue;
            }
            let addr = hashes.values[&Node::Address(row.seq)];
            let id = self.sets.len() as Id;
            self.sets
                .insert(id, Set::new(hash::axiom_set(&[addr])?, Some(vec![addr])));
            singletons.insert(row.seq, id);
            let mut data = valid();
            field(&mut data, "set", id)?;
            limbs(&mut data, "address", addr);
            self.row("axiom-singleton", data);
        }
        let mut sets: Vec<_> = self.sets.keys().copied().collect();
        sets.sort_unstable();
        for id in sets {
            let set = self.sets[&id].clone();
            let len = set.opening.as_ref().map_or(0, Vec::len) as u64;
            let last = set
                .opening
                .as_ref()
                .and_then(|rows| rows.last())
                .copied()
                .unwrap_or_default();
            self.store(
                "axiom-set-store",
                Bus::AxiomSet,
                id,
                &["len", "open"],
                &[len, u64::from(set.opening.is_some())],
                &[("digest", set.digest)],
            )?;
            let row = self
                .rows
                .get_mut("axiom-set-store")
                .unwrap()
                .last_mut()
                .unwrap();
            limbs(row, "last", last.0);
            limbs(row, "chain", last.1);
            if let Some(records) = set.opening {
                let mut prev = (
                    hash::ZERO,
                    hash::hash_tagged(hash::tag::AXSET, &[len], &[])?,
                );
                for (index, &(address, chain)) in records.iter().enumerate() {
                    let mut row = valid();
                    field(&mut row, "set", id)?;
                    field(&mut row, "index", (index + 1) as u64)?;
                    limbs(&mut row, "address", address);
                    limbs(&mut row, "chain", chain);
                    limbs(&mut row, "previous-address", prev.0);
                    limbs(&mut row, "previous-chain", prev.1);
                    self.row("axiom-set-prefix", row);
                    prev = (address, chain);
                }
            }
        }
        Ok(singletons)
    }

    fn block_spec_prefix(&mut self, fields: [u64; 3], specs: &[[u32; 8]]) -> Result<Digest> {
        let mut state = hash::hash_tagged(hash::tag::ADDR_BLOCK, &fields, &[])?;
        let mut prefix = valid();
        for (key, value) in ["u", "params", "count"].into_iter().zip(fields) {
            field(&mut prefix, key, value)?;
        }
        limbs(&mut prefix, "state", state);
        self.row("block-spec-prefix", prefix.clone());
        for (i, words) in specs.iter().enumerate() {
            let item = digest(*words)?;
            limbs(&mut prefix, "previous", state);
            state = hash::compress(&state, &item);
            field(&mut prefix, "index", i as u64 + 1)?;
            limbs(&mut prefix, "spec", item);
            limbs(&mut prefix, "state", state);
            self.row("block-spec-prefix", prefix.clone());
        }
        Ok(state)
    }

    fn rules(
        &mut self,
        cert: &Certificate,
        singletons: &FxHashMap<Id, Id>,
        hashes: &Hashes<'_>,
    ) -> Result<()> {
        let mut opened_blocks = FxHashMap::default();
        let mut blocks = hashes.direct.iter();
        let mut names = Vec::new();
        let mut family_names = Vec::new();
        let mut spans = BTreeSet::new();
        let seal_kinds: FxHashMap<(Id, u64), u64> = cert
            .rules
            .iter()
            .filter_map(|row| match row.rule.as_str() {
                "adm-family-block" => Some(((read_id(row, "block"), row.rank?), 0)),
                "adm-nested-block" => Some(((read_id(row, "block"), row.rank?), 1)),
                _ => None,
            })
            .collect();
        for rule in &cert.rules {
            if rule.rule == vlean_cert::inductive::interfaces::CLAIM {
                continue;
            }
            if rule.rule == "admission-span" {
                spans.insert((
                    read_id(rule, "first"),
                    read_id(rule, "last"),
                    Some(read_id(rule, "owner")),
                ));
                continue;
            }
            let mut row = valid();
            input_fields(&mut row, &rule.fields).wrap_err_with(|| format!("rule {}", rule.rule))?;
            if let Some(rank) = rule.rank {
                if let Some(group) = hashes.interfaces.get(&rank) {
                    limbs(
                        &mut row,
                        "interfaces",
                        group.opened_commitment().unwrap_or(hash::ZERO),
                    );
                }
                field(&mut row, "rank", rank)?;
                if vlean_cert::schema::is_point_admission(&rule.rule) {
                    spans.insert((rank, rank, None));
                }
            }
            match rule.rule.as_str() {
                "nested-copy-ctor" => self.nested_constructor(cert, rule, &mut row)?,
                "block-type" => {
                    let fields = ["u", "params", "count"].map(|key| read_id(rule, key));
                    let Field::Digests(specs) = &rule.fields["specs"] else {
                        return Err(eyre!("expected ordered block member specifications"));
                    };
                    let root = match opened_blocks.entry((fields, specs)) {
                        std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            *entry.insert(self.block_spec_prefix(fields, specs)?)
                        }
                    };
                    limbs(&mut row, "root", root);
                }
                "adm-axiom" => {
                    let slot = read_id(rule, "c");
                    // A wrong slot kind still reaches the admission AIR.
                    field(
                        &mut row,
                        "singleton",
                        singletons.get(&slot).copied().unwrap_or(0),
                    )?;
                }
                "digest" => field(&mut row, "id", read_id(rule, "e"))?,
                "ldigest" => field(&mut row, "id", read_id(rule, "l"))?,
                "ladigest" => field(&mut row, "id", read_id(rule, "us"))?,
                "adm-family-block" | "adm-family" | "family-ctor" => {
                    let block = read_id(rule, "block");
                    let rank = rule.rank.expect("normalized family rank");
                    let family = hashes
                        .families
                        .get(&(block, rank))
                        .ok_or_else(|| eyre!("missing inductive block context"))?;
                    let ax = &self.family_axioms[&(block, rank)];
                    let complete = family.group.last().expect("opened block");
                    if rule.rule == "adm-family-block" {
                        let first = *family_axioms::array_slots(cert, block)?
                            .first()
                            .ok_or_else(|| eyre!("empty inductive family"))?;
                        let private = cert.slots.rows[first as usize].node.role.is_private();
                        field(&mut row, "private", u64::from(private))?;
                        field(&mut row, "group-axioms", *ax.group.last().unwrap())?;
                        field(&mut row, "group-recursive", complete.recursive.into())?;
                        field(&mut row, "group-erasable", complete.erasable.into())?;
                        limbs(&mut row, "group-spec", complete.spec);
                    } else {
                        let i = read_id(rule, "i") as usize;
                        let states = family
                            .members
                            .get(i)
                            .ok_or_else(|| eyre!("missing inductive member context"))?;
                        let is_member = rule.rule == "adm-family";
                        let slot = read_id(rule, if is_member { "c" } else { "k" });
                        for id in std::iter::once(slot).chain(is_member.then(|| read_id(rule, "r")))
                        {
                            let d = digest(cert.slots.rows[id as usize].node.name)?;
                            let mut name = valid();
                            field(&mut name, "block", block)?;
                            field(&mut name, "member", id)?;
                            limbs(&mut name, "name", d);
                            family_names.push((block, hash::to_u32s(&d), name));
                        }
                        let (state, keys, label) = if is_member {
                            let previous = family.group[i];
                            field(&mut row, "group-axioms", ax.group[i])?;
                            field(&mut row, "next-group-axioms", ax.group[i + 1])?;
                            field(&mut row, "member-axioms", *ax.members[i].last().unwrap())?;
                            field(&mut row, "group-recursive", complete.recursive.into())?;
                            field(&mut row, "group-prev-recursive", previous.recursive.into())?;
                            field(&mut row, "group-prev-erasable", previous.erasable.into())?;
                            limbs(&mut row, "group-spec", previous.spec);
                            (
                                *states.last().unwrap(),
                                ["recursive", "erasable", "nullary"],
                                "ind-block",
                            )
                        } else {
                            let j = read_id(rule, "j") as usize;
                            field(
                                &mut row,
                                "previous-member-axioms",
                                ax.members[i]
                                    .get(j)
                                    .copied()
                                    .ok_or_else(|| eyre!("missing constructor position"))?,
                            )?;
                            field(
                                &mut row,
                                "member-axioms",
                                ax.members[i]
                                    .get(j + 1)
                                    .copied()
                                    .ok_or_else(|| eyre!("missing constructor position"))?,
                            )?;
                            (
                                *states
                                    .get(j)
                                    .ok_or_else(|| eyre!("missing constructor position"))?,
                                ["prev-recursive", "prev-erasable", "prev-nullary"],
                                "ctor-block",
                            )
                        };
                        let ty = cert.slots.rows[slot as usize].node.ty;
                        field(&mut row, "type-axioms", self.block_axioms[&(block, ty)])?;
                        for (key, flag) in keys.into_iter().zip(state.flags) {
                            field(&mut row, key, flag.into())?;
                        }
                        limbs(&mut row, "root", family.root);
                        limbs(&mut row, "spec-chain", state.spec);
                        limbs(&mut row, "rule-chain", state.rules);
                        limbs(&mut row, label, hashes.values[&Node::BlockExpr(block, ty)]);
                    }
                }
                "adm-direct" | "adm-direct-prop" => {
                    let block = blocks.next().expect("opened every direct block");
                    self.direct(&mut row, block, &mut names)?;
                }
                "adm-family-type" => {
                    let key = (read_id(rule, "block"), read_id(rule, "last"));
                    field(
                        &mut row,
                        "seal-kind",
                        seal_kinds.get(&key).copied().unwrap_or(0),
                    )?;
                }
                name if name.starts_with("nested-spec-") || name == "adm-nested-block" => {
                    self.nested_spec_witness(cert, rule, &mut row)?;
                }
                name if name.starts_with("nested-publish-") => {
                    let block = read_id(rule, "block");
                    let mut publish = |key: &str| -> Result<()> {
                        let id = read_id(rule, key);
                        let d = digest(cert.slots.rows[id as usize].node.name)?;
                        let mut name = valid();
                        field(&mut name, "block", block)?;
                        field(&mut name, "member", id)?;
                        limbs(&mut name, "name", d);
                        family_names.push((block, hash::to_u32s(&d), name));
                        Ok(())
                    };
                    match name {
                        "nested-publish-type" => {
                            publish("c")?;
                            publish("r")?;
                            let (i, nctors) = (read_id(rule, "i"), read_id(rule, "nctors"));
                            let ax = self
                                .nested_axioms
                                .get(&block)
                                .and_then(|nested| nested.ctors.get(&(i, nctors)))
                                .copied()
                                .unwrap_or(0);
                            field(&mut row, "ctor-axioms", ax)?;
                        }
                        "nested-publish-aux" => {
                            publish("r")?;
                            let types = cert.stores.expression_arrays.rows[block as usize].node.len;
                            let k = (read_id(rule, "i") + 1).saturating_sub(types);
                            field(&mut row, "rec-two-digits", u64::from(k >= 10))?;
                            field(&mut row, "rec-tens", k / 10)?;
                            field(&mut row, "rec-ones", k % 10)?;
                        }
                        "nested-publish-ctor" => publish("k")?,
                        _ => (),
                    }
                }
                _ => (),
            }
            self.row(&rule.rule, row);
        }
        for (first, last, owner) in spans {
            let mut row = valid();
            field(&mut row, "first", first)?;
            field(&mut row, "last", last)?;
            field(&mut row, "staged", u64::from(owner.is_some()))?;
            field(&mut row, "owner", owner.unwrap_or(0))?;
            self.row("admission-span", row);
        }
        names.sort_unstable_by_key(|(c, name, _)| (*c, *name));
        for (_, _, row) in names {
            self.row("direct-ctor-name", row);
        }
        family_names.sort_unstable_by_key(|(block, name, _)| (*block, *name));
        for (_, _, row) in family_names {
            self.row("family-member-name", row);
        }
        Ok(())
    }

    /// The accumulated axiom-set columns of the nested specification fold and its seal.
    fn nested_spec_witness(
        &self,
        cert: &Certificate,
        rule: &vlean_cert::RuleInstance,
        row: &mut Inputs,
    ) -> Result<()> {
        let block = read_id(rule, "block");
        let own = |key| {
            let ty = cert.slots.rows[read_id(rule, key) as usize].node.ty;
            self.block_axioms
                .get(&(block, ty))
                .copied()
                .ok_or_else(|| eyre!("missing block-relative axioms of a nested member"))
        };
        let Some(nested) = self.nested_axioms.get(&block) else {
            // A malformed fold: the AIRs reject whatever the columns hold.
            return Ok(());
        };
        let acc = |i: u64, j: u64| nested.ctors.get(&(i, j)).copied().unwrap_or(0);
        let group = |i: u64| nested.group.get(i as usize).copied().unwrap_or(0);
        match rule.rule.as_str() {
            "nested-spec-ctor-nil" => field(row, "type-axioms", own("member")?)?,
            "nested-spec-ctor-step" => {
                let (i, j) = (read_id(rule, "i"), read_id(rule, "j"));
                field(row, "type-axioms", own("member")?)?;
                field(row, "previous-axioms", acc(i, j))?;
                field(row, "next-axioms", acc(i, j + 1))?;
            }
            "nested-spec-member" => {
                let (i, nctors) = (read_id(rule, "i"), read_id(rule, "nctors"));
                field(row, "previous-axioms", group(i))?;
                field(row, "member-axioms", acc(i, nctors))?;
                field(row, "next-axioms", group(i + 1))?;
            }
            "nested-spec-root" | "adm-nested-block" => {
                field(row, "block-axioms", *nested.group.last().unwrap())?;
            }
            _ => (),
        }
        Ok(())
    }

    fn direct(
        &mut self,
        header: &mut Inputs,
        block: &DirectBlock,
        names: &mut Vec<(Id, [u32; 8], Inputs)>,
    ) -> Result<()> {
        field(header, "result", block.result)?;
        field(header, "recursive", u64::from(block.recursive))?;
        limbs(header, "spec-chain", block.spec_chain);
        limbs(header, "rule-chain", block.rule_chain);
        let mut common = valid();
        for (key, value) in [
            ("c", block.id),
            ("r", block.rec_id),
            ("ctors", block.ctors),
            ("levels", block.levels),
            ("rec", block.rec),
            ("major", block.major),
            ("prop", u64::from(block.proposition)),
            (
                "hash-k",
                u64::from(block.proposition && block.members.len() == 1 && !block.recursive),
            ),
        ] {
            field(&mut common, key, value)?;
        }
        let mut start = common.clone();
        field(&mut start, "prefix", block.nil[0])?;
        field(&mut start, "prefix_rules", block.nil[1])?;
        self.row("direct-start", start);
        field(&mut common, "rank", block.rank)?;
        common.insert("first".into(), header["first"]);
        limbs(&mut common, "block", block.block);
        for i in 0..8 {
            let key = format!("interfaces.{i}");
            common.insert(key.clone(), header[&key]);
        }
        for (j, member) in block.members.iter().enumerate() {
            let mut row = common.clone();
            for (key, value) in [
                ("ctor", member.constructor),
                ("entry", member.entry),
                ("rhs", member.rhs),
                ("prefix", member.prefix[0]),
                ("prefix_rules", member.prefix[1]),
                ("next", member.next[0]),
                ("next_rules", member.next[1]),
                ("cursor", member.cursor),
                ("body", member.body),
                ("recursive", u64::from(member.recursive_prefix)),
            ] {
                field(&mut row, key, value)?;
            }
            limbs(&mut row, "spec-chain", member.spec_chain);
            limbs(&mut row, "rule-chain", member.rule_chain);
            let air = if let Some((ty, rank)) = member.field {
                field(&mut row, "field", ty)?;
                field(&mut row, "premise_0_rank", rank)?;
                "direct-field"
            } else if member.recursive_field {
                "direct-unary"
            } else {
                "direct-nullary"
            };
            self.row(air, row);
            let mut name = valid();
            field(&mut name, "c", block.id)?;
            field(&mut name, "ctor", member.constructor)?;
            field(&mut name, "index", j as u64)?;
            limbs(&mut name, "name", member.name);
            names.push((block.id, hash::to_u32s(&member.name), name));
        }
        Ok(())
    }

    fn judgment(
        &mut self,
        hashes: &Hashes<'_>,
        j: &vlean_cert::Judgment,
        position: u64,
        rank: Option<u64>,
    ) -> Result<Digest> {
        let mut row = valid();
        for (key, value) in [
            ("position", position),
            ("left", j.left),
            ("right", j.right),
            ("rank", rank.unwrap_or(0)),
            ("kl", j.kl),
            ("kr", j.kr),
        ] {
            field(&mut row, key, value)?;
        }
        let node = if j.kind == vlean_cert::JudgmentKind::LvlLeq {
            Node::Level
        } else {
            Node::Open
        };
        let opening = hash::judgment(
            j.kind as u64,
            j.kl,
            j.kr,
            &hashes.values[&node(j.left)],
            &hashes.values[&node(j.right)],
        )?;
        let dir = if rank.is_some() { "export" } else { "import" };
        self.row(&format!("judgment-{dir}-{}", j.kind as u64), row);
        Ok(hash::core(
            &opening.address,
            &opening.info,
            &vlean_circuit::axiom::empty(),
        ))
    }

    fn boundaries(&mut self, cert: &Certificate, hashes: &Hashes<'_>) -> Result<()> {
        use vlean_cert::{ExportEntry, ImportEntry};
        let boundary = cert.boundary.as_ref();
        let count = boundary.map_or(cert.imports.len(), |b| b.imports.len());
        let mut mode = false;
        let mut acc = hash::hash_tagged(hash::tag::IMPORTS, &[count as u64], &[])?;
        for index in 0..count {
            let import = match boundary.map(|b| &b.imports[index]) {
                None => &cert.imports[index],
                Some(ImportEntry::Declaration(i)) => i,
                Some(ImportEntry::Judgment { opening, core }) => {
                    mode = true;
                    let position = (count - index) as u64;
                    let computed = self.judgment(hashes, opening, position, None)?;
                    ensure!(computed == digest(*core)?, "judgment import core mismatch");
                    let mut chain = valid();
                    field(&mut chain, "remaining", position)?;
                    field(&mut chain, "judgment", 1)?;
                    limbs(&mut chain, "core", computed);
                    limbs(&mut chain, "previous", acc);
                    acc = hash::compress(&acc, &computed);
                    limbs(&mut chain, "accumulator", acc);
                    self.row("imports", chain);
                    continue;
                }
            };
            let slot = &cert.slots.rows[import.slot as usize].node;
            let addr = digest(import.address)?;
            let info = digest(import.info)?;
            let ax = digest(import.axioms)?;
            let core = hash::core(&addr, &info, &ax);
            let mut chain = valid();
            field(&mut chain, "remaining", (count - index) as u64)?;
            field(&mut chain, "slot", import.slot)?;
            limbs(&mut chain, "core", core);
            limbs(&mut chain, "previous", acc);
            acc = hash::compress(&acc, &core);
            limbs(&mut chain, "accumulator", acc);
            self.row("imports", chain);
            let mut opening = valid();
            field(&mut opening, "slot", import.slot)?;
            limbs(&mut opening, "address", addr);
            limbs(&mut opening, "info", info);
            limbs(&mut opening, "axioms", ax);
            field(&mut opening, "bind-type", import.bind_type.into())?;
            field(&mut opening, "bind-value", import.bind_value.into())?;
            input_fields(&mut opening, &import.info_fields)?;
            if slot.kind == SlotKind::Definition {
                let Field::Digest(value) = import.info_fields["value"] else {
                    unreachable!()
                };
                limbs(&mut opening, "value-digest", digest(value)?);
            }
            if slot.kind == SlotKind::Recursor {
                let Field::Digest(ty) = import.info_fields["type"] else {
                    unreachable!()
                };
                let ty = digest(ty)?;
                let mut fields = vec![slot.u];
                for key in [
                    "num_params",
                    "num_indices",
                    "num_motives",
                    "num_minors",
                    "k",
                    "num_rules",
                ] {
                    let Field::Integer(n) = import.info_fields[key] else {
                        unreachable!()
                    };
                    fields.push(n);
                }
                let seed =
                    hash::hash_tagged(hash::tag::INFO_REC, &fields, &[digest(slot.name)?, ty])?;
                let mut hash = seed;
                for (i, rule) in std::iter::once(Ok(hash::ZERO))
                    .chain(import.recursor_rules.iter().map(|&d| digest(d)))
                    .enumerate()
                {
                    let rule = rule?;
                    let prev = hash;
                    if i != 0 {
                        hash = hash::compress(&prev, &rule);
                    }
                    let mut row = valid();
                    field(&mut row, "slot", import.slot)?;
                    field(&mut row, "index", i as u64)?;
                    limbs(&mut row, "seed", seed);
                    limbs(&mut row, "rule", rule);
                    limbs(&mut row, "previous", prev);
                    limbs(&mut row, "chain", hash);
                    self.row("recursor-rule-chain", row);
                }
                limbs(&mut opening, "rule-chain", hash);
            }
            self.row(
                &format!("import-opening-{}", slot_kind(&slot.kind)),
                opening,
            );
        }
        let imports = self.rows.entry("imports".into()).or_default();
        imports.resize_with(height(imports.len()), || empty_import_row(acc));
        field(&mut imports[0], "first", 1)?;
        self.public.insert("imports".into(), acc.to_vec());

        let mut cores = Vec::new();
        let mut seen = FxHashSet::default();
        for index in 0..boundary.map_or(cert.exports.len(), |b| b.exports.len()) {
            let id = match boundary.map(|b| &b.exports[index]) {
                None => cert.exports[index],
                Some(ExportEntry::Declaration(id)) => *id,
                Some(ExportEntry::Judgment {
                    opening,
                    provider_rank,
                }) => {
                    mode = true;
                    let core =
                        self.judgment(hashes, opening, index as u64, Some(*provider_rank))?;
                    cores.push(core);
                    let mut row = valid();
                    field(&mut row, "index", index as u64)?;
                    field(&mut row, "judgment", 1)?;
                    limbs(&mut row, "core", core);
                    self.row("export-leaf", row);
                    continue;
                }
            };
            ensure!(seen.insert(id), "duplicate export slot");
            let slot = &cert.slots.rows[id as usize].node;
            let declared = hashes
                .declarations
                .get(&id)
                .ok_or_else(|| eyre!("export slot is not admitted"))?;
            let ax = digest(cert.stores.axiom_sets[(slot.ax - 1) as usize].digest)?;
            let core = hash::core(&declared.address, &declared.info, &ax);
            self.records
                .insert((Bus::ExportCore, integer(id)?), core.to_vec());
            cores.push(core);
            let mut row = valid();
            field(&mut row, "slot", id)?;
            field(&mut row, "index", index as u64)?;
            limbs(&mut row, "core", core);
            self.row("export-leaf", row);
        }
        let mut powers = FxHashSet::default();
        let root = self.export_tree(0, &cores, &mut powers)?;
        for p in powers {
            let mut row = valid();
            field(&mut row, "power", p as u64)?;
            self.row("powers-of-two", row);
        }
        let mut exports = valid();
        field(&mut exports, "judgment-mode", mode.into())?;
        field(&mut exports, "count", cores.len() as u64)?;
        self.row("exports", exports);
        self.public.insert("exports".into(), root.to_vec());
        Ok(())
    }

    fn export_tree(
        &mut self,
        start: usize,
        cores: &[Digest],
        powers: &mut FxHashSet<usize>,
    ) -> Result<Digest> {
        Ok(match cores {
            [] => hash::export_empty(),
            [leaf] => *leaf,
            _ => {
                let split = hash::largest_power_of_two_below(cores.len());
                powers.insert(split);
                let left = self.export_tree(start, &cores[..split], powers)?;
                let right = self.export_tree(start + split, &cores[split..], powers)?;
                let mut row = valid();
                field(&mut row, "start", start as u64)?;
                field(&mut row, "count", cores.len() as u64)?;
                field(&mut row, "left-count", split as u64)?;
                limbs(&mut row, "left", left);
                limbs(&mut row, "right", right);
                self.row("export-node", row);
                hash::export_node(&left, &right)
            }
        })
    }

    fn scopes(&mut self, cert: &Certificate, requests: Vec<Vec<F>>) -> Result<()> {
        let mut seen = FxHashSet::default();
        for request in requests {
            let mut id = u64::from(request[0].as_canonical_u32());
            let mut depth = u64::from(request[1].as_canonical_u32());
            while seen.insert((id, depth)) {
                let mut row = valid();
                field(&mut row, "array", id)?;
                field(&mut row, "d", depth)?;
                self.row("abstraction-scope", row);
                let Some(cell) = cert.stores.expression_arrays.rows.get(id as usize) else {
                    break;
                };
                let ArrayNode::Snoc { prefix, .. } = cell.node.node else {
                    break;
                };
                if prefix >= id {
                    // Keep the witness finite for a malformed cyclic store.
                    break;
                }
                id = prefix;
                depth += 1;
            }
        }
        Ok(())
    }

    fn unions(&mut self, requests: Vec<Vec<F>>) {
        for request in requests {
            let mut row = valid();
            for (name, value) in ["out", "a", "b", "c"].into_iter().zip(request) {
                row.insert(name.into(), value);
            }
            self.row("axiom-union", row);
        }
    }

    fn subsets(&mut self, requests: Vec<Vec<F>>) -> Result<()> {
        let mut seen = FxHashSet::default();
        for request in requests {
            let [src, a, b, c, count]: [F; 5] = request.try_into().unwrap();
            let src_id = u64::from(src.as_canonical_u32());
            let destinations = [a, b, c].map(|v| u64::from(v.as_canonical_u32()));
            let Some(src_set) = self.sets.get(&src_id) else {
                continue;
            };
            let Some(opening) = src_set.opening.as_ref() else {
                continue;
            };
            let mut count = count.as_canonical_u32() as usize;
            if count > opening.len() {
                continue;
            }
            let mut rows = Vec::new();
            while seen.insert((src, a, b, c, count)) {
                let mut row = valid();
                field(&mut row, "src", src_id)?;
                field(&mut row, "count", count as u64)?;
                for (key, id) in ["a", "b", "c"].into_iter().zip(destinations) {
                    field(&mut row, key, id)?;
                }
                if count != 0 {
                    let (addr, chain) = opening[count - 1];
                    limbs(&mut row, "address", addr);
                    limbs(&mut row, "chain", chain);
                    let position = destinations.iter().position(|id| {
                        self.sets
                            .get(id)
                            .and_then(|set| set.opening.as_ref())
                            .is_some_and(|addresses| addresses.iter().any(|(x, _)| x == &addr))
                    });
                    if let Some(p) = position {
                        field(&mut row, ["pick-a", "pick-b", "pick-c"][p], 1)?;
                    }
                }
                rows.push(row);
                if count == 0 {
                    break;
                }
                count -= 1;
            }
            self.rows
                .entry("axiom-subset".into())
                .or_default()
                .extend(rows);
        }
        Ok(())
    }

    fn generated_tables(
        &mut self,
        cert: &Certificate,
        counts: &mut interactions::LookupCounts,
        mut refresh: impl FnMut(&Self, &[&str], &mut interactions::LookupCounts),
    ) -> Result<()> {
        let messages = |counts: &interactions::LookupCounts, bus: Bus| {
            interactions::messages_on_bus(counts, bus.index())
        };
        self.scopes(cert, messages(counts, Bus::AbstractionScope))?;
        self.unions(messages(counts, Bus::AxiomUnion));
        refresh(self, &["abstraction-scope", "axiom-union"], counts);
        self.subsets(messages(counts, Bus::AxiomSubset))?;
        refresh(self, &["axiom-subset"], counts);
        Ok(())
    }

    fn group_rows(&self, group: &Group) -> usize {
        group
            .members()
            .iter()
            .map(|member| self.rows.get(&member.name).map_or(0, Vec::len))
            .sum()
    }

    fn padded_height(&self, table: &Table) -> Option<usize> {
        match table {
            Table::Single(spec) => Some(height(self.rows.get(&spec.name)?.len())),
            Table::Group(group) => {
                let rows = self.group_rows(group);
                (rows != 0).then(|| height(rows))
            }
        }
    }

    fn count_shape_lookups(
        &self,
        table: &Table,
        plan: &LookupPlan<'_>,
    ) -> interactions::LookupCounts {
        let Some(h) = self.padded_height(table) else {
            return interactions::LookupCounts::default();
        };
        let empty = Inputs::default();
        match table {
            Table::Single(spec) => {
                let rows = &self.rows[&spec.name];
                let public = self.public.get(&spec.name).map_or(&[][..], Vec::as_slice);
                // Regular padding is the same at every position. The last row may
                // have a different witness, even if it is also padding.
                let padding = (rows.len() + 1 < h)
                    .then(|| spec.witness(&empty, &empty, &self.records, public, false));
                plan.count_generated(h, spec.width(), public, || {
                    |i: usize, out: &mut [F]| {
                        if let Some(pad) = padding.as_ref().filter(|_| i >= rows.len() && i + 1 < h)
                        {
                            out.copy_from_slice(pad);
                        } else {
                            spec.witness_into(
                                rows.get(i).unwrap_or(&empty),
                                rows.get(i + 1).unwrap_or(&empty),
                                &self.records,
                                public,
                                i + 1 == h,
                                out,
                            );
                        }
                    }
                })
            }
            Table::Group(group) => {
                let mut end = 0;
                let mut max_width = 0;
                let members: Vec<_> = group
                    .members()
                    .iter()
                    .enumerate()
                    .filter_map(|(i, member)| {
                        let rows = self.rows.get(&member.name)?;
                        if rows.is_empty() {
                            return None;
                        }
                        end += rows.len();
                        max_width = max_width.max(member.width());
                        Some((end, i, member, rows))
                    })
                    .collect();
                plan.count_generated(h, group.width(), &[], || {
                    let mut local = F::zero_vec(max_width);
                    let members = &members;
                    let empty = &empty;
                    move |i: usize, out: &mut [F]| {
                        out.fill(F::ZERO);
                        let k = members.partition_point(|(end, ..)| *end <= i);
                        if let Some(&(end, member_idx, member, rows)) = members.get(k) {
                            let row = &rows[i - (end - rows.len())];
                            let local = &mut local[..member.width()];
                            member.witness_into(row, empty, &self.records, &[], false, local);
                            group.place_into(member_idx, local, out);
                        }
                    }
                })
            }
        }
    }

    fn trace(&self, spec: &Spec) -> Option<Trace> {
        let rows = self.rows.get(&spec.name)?;
        let public_values = self.public.get(&spec.name).cloned().unwrap_or_default();
        let h = height(rows.len());
        let mut values = Vec::with_capacity(spec.width() * h);
        let empty = Inputs::default();
        for (i, row) in rows.iter().enumerate() {
            values.extend(spec.witness(
                row,
                rows.get(i + 1).unwrap_or(&empty),
                &self.records,
                &public_values,
                i + 1 == h,
            ));
        }
        if rows.len() < h {
            let padding = |last| spec.witness(&empty, &empty, &self.records, &public_values, last);
            let regular = h - rows.len() - 1;
            if regular > 0 {
                let row = padding(false);
                for _ in 0..regular {
                    values.extend_from_slice(&row);
                }
            }
            values.extend(padding(true));
        }
        Some(Trace {
            matrix: RowMajorMatrix::new(values, spec.width()),
            public_values,
        })
    }

    /// A group's rows are its members' rows in selector order, each built by the member's own
    /// witness and placed into the shared layout; padding rows are zero. No rows, no trace.
    fn group_trace(&self, group: &Group) -> Option<Trace> {
        let total: usize = group
            .members()
            .iter()
            .map(|member| self.rows.get(&member.name).map_or(0, Vec::len))
            .sum();
        if total == 0 {
            return None;
        }
        let h = height(total);
        let mut values = Vec::with_capacity(group.width() * h);
        let empty = Inputs::default();
        for (i, member) in group.members().iter().enumerate() {
            for row in self.rows.get(&member.name).into_iter().flatten() {
                let local = member.witness(row, &empty, &self.records, &[], false);
                values.extend(group.place(i, &local));
            }
        }
        values.resize(group.width() * h, F::ZERO);
        Some(Trace {
            matrix: RowMajorMatrix::new(values, group.width()),
            public_values: vec![],
        })
    }

    fn table_trace(&self, table: &Table) -> Option<Trace> {
        match table {
            Table::Single(spec) => self.trace(spec),
            Table::Group(group) => self.group_trace(group),
        }
    }

    fn collect(&self, circuit: &KernelCircuit) -> Traces {
        use openvm_stark_backend::p3_maybe_rayon::prelude::*;
        let mut traces = vec![None; circuit.tables().len() + 3];
        traces[2..2 + circuit.tables().len()]
            .par_iter_mut()
            .zip(circuit.tables())
            .for_each(|(trace, table)| *trace = self.table_trace(table));
        traces
    }
}

pub fn empty_import_row(previous: Digest) -> Inputs {
    let mut row = Inputs::default();
    for (i, &value) in previous.iter().enumerate() {
        row.insert(format!("previous.{i}"), value);
        row.insert(format!("accumulator.{i}"), value);
    }
    row
}

/// Check the streamed lookup counts against the counts of the built tables. For tests.
pub fn check_streamed_lookups(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
) -> Result<()> {
    let (cert, mut witness) = prepare(certificate, &mut |_| ())?;
    let check = |witness: &Witness, i: usize, table: &Table, counts: &mut _| {
        let Some(plan) = LookupPlan::new(&vk.inner.per_air[i + 2].symbolic_constraints, |_| true)
        else {
            return;
        };
        let actual = witness.count_shape_lookups(table, &plan);
        let mut reference = interactions::LookupCounts::default();
        if let Some(trace) = witness.table_trace(table) {
            interactions::count_table(vk, i + 2, &trace, &mut reference);
        }
        assert_eq!(actual, reference, "{} lookup messages", table.name());
        *counts = lookup_eval::merge_counts(std::mem::take(counts), actual);
    };
    let mut counts = interactions::LookupCounts::default();
    for (i, table) in circuit.tables().iter().enumerate() {
        check(&witness, i, table, &mut counts);
    }
    witness.generated_tables(&cert, &mut counts, |witness, names, counts| {
        for (i, table) in circuit.tables().iter().enumerate() {
            if names.contains(&table.name()) {
                check(witness, i, table, counts);
            }
        }
    })
}

fn height(n: usize) -> usize {
    n.max(2).next_power_of_two()
}

const RANGES: [(usize, u32); 2] = [
    (vlean_circuit::RANGE16_AIR, 16),
    (vlean_circuit::RANGE12_AIR, 12),
];

fn range_trace(bits: u32) -> Trace {
    let mut values = F::zero_vec(2 * (1 << bits));
    for (i, row) in values.as_chunks_mut::<2>().0.iter_mut().enumerate() {
        row[0] = F::from_usize(i);
    }
    Trace {
        matrix: RowMajorMatrix::new(values, 2),
        public_values: vec![],
    }
}

fn poseidon_inputs(entries: Vec<Vec<F>>) -> Vec<[F; 16]> {
    let mut inputs: Vec<[F; 16]> = entries
        .iter()
        .map(|e| e[..16].try_into().unwrap())
        .collect();
    inputs.sort_unstable_by_key(|input| input.map(|limb| limb.as_canonical_u32()));
    inputs.dedup();
    inputs
}

fn poseidon_trace(circuit: &KernelCircuit, entries: Vec<Vec<F>>) -> Option<Trace> {
    let mut inputs = poseidon_inputs(entries);
    if inputs.is_empty() {
        return None;
    }
    inputs.resize(height(inputs.len()), [F::ZERO; 16]);
    let computed = circuit.poseidon().generate_trace(inputs);
    let stride = computed.width + 2;
    let mut values = Vec::with_capacity(computed.values.len() / computed.width * stride);
    for inner in computed.values.chunks_exact(computed.width) {
        values.extend(inner);
        values.extend([F::ZERO; 2]);
    }
    Some(Trace {
        matrix: RowMajorMatrix::new(values, stride),
        public_values: vec![],
    })
}

fn prepare(certificate: Certificate, log: &mut impl FnMut(&str)) -> Result<(Certificate, Witness)> {
    let cert = normalize::certificate(certificate)?;
    log("normalize");
    let hashes = Hashes::build(&cert)?;
    log("hashes");
    let mut witness = Witness::default();
    let singletons = witness.axiom_sets(&cert, &hashes)?;
    witness.stores(&cert, &hashes)?;
    log("stores");
    witness.rules(&cert, &singletons, &hashes)?;
    witness.boundaries(&cert, &hashes)?;
    log("rules");
    Ok((cert, witness))
}

pub fn measure_shape(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
) -> Result<(u64, u64)> {
    let (cert, mut witness) = prepare(certificate, &mut |_| ())?;
    let buses = [
        Bus::AbstractionScope,
        Bus::AxiomUnion,
        Bus::AxiomSubset,
        Bus::Compress,
    ]
    .map(Bus::index);
    let plans: Vec<_> = vk
        .inner
        .per_air
        .iter()
        .map(|air| LookupPlan::new(&air.symbolic_constraints, |bus| buses.contains(&bus)))
        .collect();
    let mut counts = circuit
        .tables()
        .par_iter()
        .enumerate()
        .filter_map(|(i, table)| Some(witness.count_shape_lookups(table, plans[i + 2].as_ref()?)))
        .reduce(
            interactions::LookupCounts::default,
            lookup_eval::merge_counts,
        );
    witness.generated_tables(&cert, &mut counts, |witness, names, counts| {
        for (i, table) in circuit.tables().iter().enumerate() {
            if names.contains(&table.name()) {
                if let Some(plan) = &plans[i + 2] {
                    let more = witness.count_shape_lookups(table, plan);
                    *counts = lookup_eval::merge_counts(std::mem::take(counts), more);
                }
            }
        }
    })?;
    let mut cells = 0;
    let mut interactions = 0;
    let l_skip = vk.inner.params.l_skip;
    let mut account = |i: usize, h: usize| {
        let air = &vk.inner.per_air[i];
        cells += (h as u64) * (air.params.width.common_main as u64);
        interactions += (h.max(1 << l_skip) as u64) * (air.num_interactions() as u64);
    };
    for (air, bits) in RANGES {
        account(air, 1 << bits);
    }
    for (i, table) in circuit.tables().iter().enumerate() {
        if let Some(h) = witness.padded_height(table) {
            account(i + 2, h);
        }
    }
    let inputs = poseidon_inputs(interactions::messages_on_bus(
        &counts,
        Bus::Compress.index(),
    ));
    if !inputs.is_empty() {
        account(circuit.tables().len() + 2, height(inputs.len()));
    }
    let leaves = if interactions == 0 {
        0
    } else {
        1 << (l_skip + calculate_n_logup(l_skip, interactions))
    };
    Ok((cells, leaves))
}

/// The traces and the lookups left without a provider. For tests.
pub fn build(
    circuit: &KernelCircuit,
    certificate: &Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
) -> Result<(Traces, interactions::LookupCounts)> {
    build_with(circuit, certificate, vk, |_, _, _| ())
}

/// As `build`, after `edit` has changed the rows, records and public values. For tests.
pub fn build_with(
    circuit: &KernelCircuit,
    certificate: &Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
    edit: impl FnOnce(&mut BTreeMap<String, Vec<Inputs>>, &mut Records, &mut BTreeMap<String, Vec<F>>),
) -> Result<(Traces, interactions::LookupCounts)> {
    build_with_owned(circuit, certificate.clone(), vk, edit)
}

pub fn build_with_owned(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
    edit: impl FnOnce(&mut BTreeMap<String, Vec<Inputs>>, &mut Records, &mut BTreeMap<String, Vec<F>>),
) -> Result<(Traces, interactions::LookupCounts)> {
    let (cert, mut witness) = prepare(certificate, &mut |_| ())?;
    edit(&mut witness.rows, &mut witness.records, &mut witness.public);

    let mut traces = witness.collect(circuit);
    let mut counts = interactions::collect_lookups(vk, &traces);
    let messages = |counts: &interactions::LookupCounts, bus: Bus| {
        interactions::messages_on_bus(counts, bus.index())
    };
    let refresh = |witness: &Witness, names: &[&str], counts: &mut interactions::LookupCounts| {
        // Generated tables start absent. The test edit hook can seed one, in which
        // case replace its old contribution by recounting the current matrices.
        let mut replaced = false;
        for (i, table) in circuit.tables().iter().enumerate() {
            if names.contains(&table.name()) {
                let air = i + 2;
                replaced |= traces[air].is_some();
                traces[air] = witness.table_trace(table);
                if !replaced {
                    if let Some(trace) = &traces[air] {
                        interactions::count_table(vk, air, trace, counts);
                    }
                }
            }
        }
        if replaced {
            *counts = interactions::collect_lookups(vk, &traces);
        }
    };
    witness.generated_tables(&cert, &mut counts, refresh)?;
    for (air, bits) in RANGES {
        traces[air] = Some(range_trace(bits));
    }
    *traces.last_mut().unwrap() = poseidon_trace(circuit, messages(&counts, Bus::Compress));
    assign_multiplicities(circuit, vk, &mut traces, &mut counts);
    counts.retain(|_, count| *count != F::ZERO);
    Ok((traces, counts))
}

/// Assign counts to enabled providers. Inactive rows may encode the same
/// message as a live provider elsewhere in the trace.
pub fn assign_multiplicities(
    circuit: &KernelCircuit,
    vk: &MultiStarkVerifyingKey<SC>,
    traces: &mut Traces,
    counts: &mut interactions::LookupCounts,
) {
    interactions::assign_multiplicities_where(vk, traces, counts, |air, k, row| {
        match air.checked_sub(2).and_then(|i| circuit.tables().get(i)) {
            Some(Table::Group(group)) => group.provider_enabled(k, row),
            Some(Table::Single(spec)) => spec.provider_enabled(k, row),
            None => true,
        }
    });
}
