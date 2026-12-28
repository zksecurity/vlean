use std::collections::{BTreeMap, BTreeSet};

use super::{
    interactions::{self, Trace, Traces},
    lookup_eval::{self, LookupPlan},
    RangeTables,
};
use eyre::{bail, ensure, eyre, Result, WrapErr};
use openvm_stark_backend::{keygen::types::MultiStarkVerifyingKey, p3_maybe_rayon::prelude::*};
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
    eval::{input, BusRecords, Entry, GroupWitness, Inputs, Key, Records, Rows, SpecWitness},
    hash_witness::{DirectBlock, Hashes, Node},
    normalize::{self, digest, expr_kind, level_kind, slot_kind},
    poseidon::{CompactTraces, PoseidonRequests},
};

fn integer(n: u64) -> Result<F> {
    ensure!(
        n < u64::from(F::ORDER_U32),
        "integer {n} exceeds BabyBear field"
    );
    Ok(F::from_u64(n))
}

pub mod compact;
mod family_axioms;
mod interfaces;
mod names;

fn valid_with_capacity(extra: usize) -> Inputs {
    let mut row = Inputs::with_capacity(extra + 1);
    row.insert("valid", F::ONE);
    row
}

fn valid() -> Inputs {
    // Room for a few fields and a digest.
    valid_with_capacity(15)
}

fn field(row: &mut Inputs, key: impl Into<Key>, n: u64) -> Result<()> {
    row.insert(key, integer(n)?);
    Ok(())
}

fn limbs(row: &mut Inputs, key: impl Into<Key>, d: Digest) {
    let prefix = key.into().then(".");
    for (i, x) in d.into_iter().enumerate() {
        row.insert(prefix.index(i), x);
    }
}

fn read_id(row: &vlean_cert::RuleInstance, key: &str) -> Id {
    let Field::Integer(id) = row.fields[key] else {
        unreachable!()
    };
    id
}

/// Whether the row of a rule needs more than the rule itself and the interfaces of its rank, or
/// goes to several tables. [`Witness::rules`] handles these rules in certificate order.
fn needs_context(rule: &str) -> bool {
    matches!(
        rule,
        vlean_cert::inductive::interfaces::CLAIM
            | "block-spec-prefix"
            | "admission-span"
            | "digest"
            | "ldigest"
            | "ladigest"
            | "family-ctor"
    ) || rule.starts_with("adm-")
        || rule.starts_with("np-seal-")
        || vlean_cert::schema::is_point_admission(rule)
}

/// The columns that a rule gives directly.
fn rule_row(rule: &vlean_cert::RuleInstance, hashes: &Hashes<'_>) -> Result<Inputs> {
    let mut row = valid_with_capacity(rule.fields.len() + usize::from(rule.rank.is_some()));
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
    }
    Ok(row)
}

fn input_fields(row: &mut Inputs, fields: &vlean_cert::Fields) -> Result<()> {
    for (key, field) in fields {
        match *field {
            Field::Integer(n) => {
                row.insert(key, integer(n)?);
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

/// The declarations that a certificate imports and exports, in the order of its commitments.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Declarations {
    /// Address, info and axiom set.
    pub imports: Vec<[Digest; 3]>,
    pub exports: Vec<[Digest; 3]>,
}

#[derive(Default)]
struct Witness {
    name_parts: FxHashMap<(Digest, u64, vlean_cert::NameComponent), Digest>,
    rows: FxHashMap<Key, Rows>,
    /// Rows that are packed already, of rules that are not in `rows`.
    direct: FxHashMap<Key, compact::Placed>,
    records: Records,
    public: BTreeMap<String, Vec<F>>,
    sets: FxHashMap<Id, Set>,
    block_axioms: FxHashMap<(Id, Id), Id>,
    family_axioms: FxHashMap<(Id, u64), family_axioms::FamilyAxioms>,
    nested_axioms: FxHashMap<Id, family_axioms::NestedAxioms>,
    /// `None` if the boundary has a judgment.
    declarations: Option<Declarations>,
}

/// Rows and records of some computed hashes.
#[derive(Default)]
struct HashPart {
    rows: Vec<(Key, Rows)>,
    /// The identifiers of each bus and the values of all their records.
    records: Vec<(Bus, Vec<u32>, Vec<F>)>,
}

impl HashPart {
    fn row(&mut self, name: Key, row: &[Entry]) {
        let at = self.rows.iter().position(|(other, _)| *other == name);
        let at = at.unwrap_or_else(|| {
            self.rows.push((name, Rows::default()));
            self.rows.len() - 1
        });
        self.rows[at].1.push(row);
    }

    fn record(&mut self, bus: Bus, id: Id, fields: &[F]) -> Result<()> {
        let at = self.records.iter().position(|(other, ..)| *other == bus);
        let at = at.unwrap_or_else(|| {
            self.records.push((bus, vec![], vec![]));
            self.records.len() - 1
        });
        let (_, ids, values) = &mut self.records[at];
        ids.push(integer(id)?.as_canonical_u32());
        values.extend(fields);
        Ok(())
    }

    /// Block expressions are left out. Their rows depend on each other.
    fn add(
        &mut self,
        cert: &Certificate,
        hashes: &Hashes<'_>,
        node: Node,
        hash: Digest,
    ) -> Result<()> {
        use vlean_circuit::store::{NAT, STR};
        let expression = |id: Id| {
            let row = &cert.stores.expressions.rows[(id / 4) as usize];
            expr_kind(&row.node.node)
        };
        let valid = (Key::from("valid"), F::ONE);
        let (bus, id, name) = match node {
            Node::Open(id) => {
                let bound = integer(hashes.slot_bounds[&id])?;
                let mut record = [bound; 9];
                record[1..].copy_from_slice(&hash);
                self.record(Bus::OpenExprHash, id, &record)?;
                let name = Key::from("open-expression-").index(expression(id) as usize);
                let id = (Key::from("id"), integer(id)?);
                self.row(name, &[valid, id, (Key::from("bound"), bound)]);
                return Ok(());
            }
            Node::Expr(id) => {
                let kind = expression(id);
                let row = !matches!(kind, NAT | STR);
                let name = Key::from("digest-expression-").index(kind as usize);
                (Bus::ExprHash, id, row.then_some(name))
            }
            Node::Level(id) => {
                let kind = level_kind(&cert.stores.levels.rows[id as usize].node.node);
                let name = Key::from("digest-level-").index(kind as usize);
                (Bus::LevelHash, id, Some(name))
            }
            Node::Levels(id) => (Bus::LevelsHash, id, None),
            Node::Address(id) => {
                let class = vlean_hash::reserved::nat_primitive_class(&hash);
                let elim = matches!(
                    cert.slots.rows[id as usize].node.kind,
                    SlotKind::Recursor | SlotKind::QuotLift | SlotKind::QuotInd
                );
                let fields = [F::from_u32(class), F::from_bool(elim)];
                self.record(Bus::NatOp, id, &fields)?;
                (Bus::Address, id, None)
            }
            Node::BlockExpr(..) => return Ok(()),
        };
        self.record(bus, id, &hash)?;
        if let Some(name) = name {
            self.row(name, &[valid, (Key::from("id"), integer(id)?)]);
        }
        Ok(())
    }
}

impl Witness {
    fn row(&mut self, name: impl Into<Key>, row: Inputs) {
        self.rows.entry(name.into()).or_default().push(&row);
    }

    /// Record the message of a stored entry and return its row.
    fn store(
        &mut self,
        bus: Bus,
        id: Id,
        fields: &[&str],
        scalars: &[u64],
        digests: &[(&str, Digest)],
    ) -> Result<Inputs> {
        // Room for `seq` and the few columns callers add.
        let mut row = valid_with_capacity(8 + fields.len() + 8 * digests.len());
        field(&mut row, "seq", if bus == Bus::Expr { id / 4 } else { id })?;
        assert_eq!(fields.len(), scalars.len());
        let header = row.len();
        for (&key, &n) in fields.iter().zip(scalars) {
            field(&mut row, key, n)?;
        }
        for &(key, digest) in digests {
            limbs(&mut row, key, digest);
        }
        let payload = row[header..].iter().map(|&(_, value)| value);
        self.records.insert((bus, integer(id)?), payload);
        Ok(row)
    }

    fn expressions(cert: &Certificate, hashes: &Hashes<'_>) -> Result<Self> {
        let mut witness = Self::default();
        witness.expression_store(cert, hashes)?;
        Ok(witness)
    }

    fn expression_store(&mut self, cert: &Certificate, hashes: &Hashes<'_>) -> Result<()> {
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
                    [digits.len() as u64, 0, 0]
                }
                Str { ref value } => {
                    digests.push(("literal-hash", hashes.values[&Node::Expr(id)]));
                    [value.chars().count() as u64, 0, 0]
                }
            };
            self.literal(id, &e.node)?;
            let mut stored = self.store(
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
            field(&mut stored, "private", u64::from(private))?;
            self.row(Key::from("expression-").index(row.tag as usize), stored);
            self.records
                .insert((Bus::ExprPrivate, integer(id)?), [F::from_bool(private)]);
        }
        Ok(())
    }

    /// The level, array and slot stores.
    fn other_stores(&mut self, cert: &Certificate, hashes: &Hashes<'_>) -> Result<()> {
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
            let stored = self.store(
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
            self.row("level-store", stored);
        }
        let array = |node: &ArrayNode| match *node {
            ArrayNode::Nil => [0, 0, 0],
            ArrayNode::Snoc { prefix, entry } => [1, prefix, entry],
        };
        for row in &cert.stores.expression_arrays.rows {
            let e = &row.node;
            let [snoc, prefix, entry] = array(&e.node);
            let stored = self.store(
                Bus::ExprArray,
                row.seq,
                &EA_FIELDS,
                &[snoc, prefix, entry, e.len, e.lbr, e.fvb],
                &[],
            )?;
            self.row("expression-array-store", stored);
        }
        for row in &cert.stores.level_arrays.rows {
            let e = &row.node;
            let [snoc, prefix, entry] = array(&e.node);
            let stored = self.store(
                Bus::LevelArray,
                row.seq,
                &LA_FIELDS,
                &[snoc, prefix, entry, e.len, e.lpb],
                &[],
            )?;
            self.row("level-array-store", stored);
        }
        let exports: FxHashSet<_> = cert.declaration_exports().collect();
        let mut public_names = Vec::new();
        for row in &cert.slots.rows {
            let slot = &row.node;
            let rank = slot.role.admission_rank().unwrap_or(0);
            let private = slot.role.is_private();
            let mut stored = self.store(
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
            field(&mut stored, "private", u64::from(private))?;
            self.records.insert(
                (Bus::SlotPrivate, integer(row.seq)?),
                [F::from_bool(private)],
            );
            if rank != 0 {
                let scoped = self.name_components(&slot.name_components)?;
                field(&mut stored, "macro-scoped", u64::from(scoped))?;
                field(&mut stored, "name-depth", slot.name_components.len() as u64)?;
            }
            if !private {
                public_names.push((slot.name, row.seq));
            }
            if exports.contains(&row.seq) {
                stored.insert("exported", F::ONE);
            }
            self.row("slot-store", stored);
        }
        public_names.sort_unstable();
        for (name, slot) in public_names {
            let mut row = valid();
            field(&mut row, "slot", slot)?;
            limbs(&mut row, "name", digest(name)?);
            self.row("public-slot-names", row);
        }
        Ok(())
    }

    /// The rows and records of every computed hash. Reads the axiom sets of block expressions.
    fn hash_rows(&mut self, cert: &Certificate, hashes: &Hashes<'_>) -> Result<()> {
        let nodes: Vec<_> = hashes
            .values
            .iter()
            .map(|(&node, &hash)| (node, hash))
            .collect();
        let parts = nodes
            .par_chunks(super::RULE_CHUNK)
            .map(|nodes| {
                let mut part = HashPart::default();
                for &(node, hash) in nodes {
                    part.add(cert, hashes, node, hash)?;
                }
                Ok(part)
            })
            .collect::<Result<Vec<_>>>()?;
        let mut rows = Vec::with_capacity(parts.len());
        let mut buses = BTreeMap::<u16, Vec<_>>::new();
        for part in parts {
            rows.push(part.rows);
            for (bus, ids, values) in part.records {
                buses.entry(bus.index()).or_default().push((ids, values));
            }
        }
        let (records, ()) = join(
            || {
                let buses: Vec<_> = buses.into_iter().collect();
                let build = |(bus, parts): (u16, Vec<_>)| (bus, BusRecords::from_parts(&parts));
                buses.into_par_iter().map(build).collect::<Vec<_>>()
            },
            || {
                for (name, rows) in rows.into_iter().flatten() {
                    self.rows.entry(name).or_default().append(rows);
                }
            },
        );
        for (bus, records) in records {
            self.records.set(bus, records);
        }
        for (node, _) in nodes {
            if let Node::BlockExpr(block, id) = node {
                self.block_expression(hashes, block, id)?;
            }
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

    /// The rows that hash a literal. Any other expression has none.
    fn literal(&mut self, id: Id, node: &ExprNode) -> Result<()> {
        match node {
            ExprNode::Nat { digits } => self.packed_literal(id, hash::tag::EXPR_NAT, digits),
            ExprNode::Str { value } => {
                let scalars: Vec<_> = value.chars().map(u32::from).collect();
                self.packed_literal(id, hash::tag::EXPR_STR, &scalars)
            }
            _ => Ok(()),
        }
    }

    fn packed_literal(&mut self, id: Id, tag: u32, digits: &[u32]) -> Result<()> {
        let pack = |row: &mut Inputs, width: usize, data: &[u32]| -> Result<()> {
            for i in 0..width {
                let word = data.get(i).copied().unwrap_or(0);
                field(row, Key::from("used").index(i), u64::from(i < data.len()))?;
                field(row, Key::from("digit").index(i), u64::from(word))?;
                field(row, Key::from("high").index(i), u64::from(word >= 0xe000))?;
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
                Key::from("child-ax").index(j),
                self.block_axioms[&(block, child)],
            )?;
            limbs(
                &mut row,
                Key::from("child").index(j),
                hashes.values[&Node::BlockExpr(block, child)],
            );
        }
        self.row(
            Key::from("block-digest-").index(expr_kind(expr) as usize),
            row,
        );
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
            let mut stored = self.store(
                Bus::AxiomSet,
                id,
                &["len", "open"],
                &[len, u64::from(set.opening.is_some())],
                &[("digest", set.digest)],
            )?;
            limbs(&mut stored, "last", last.0);
            limbs(&mut stored, "chain", last.1);
            self.row("axiom-set-store", stored);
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
        let mut base = valid();
        for (key, value) in ["u", "params", "count"].into_iter().zip(fields) {
            field(&mut base, key, value)?;
        }
        let mut prefix = base.clone();
        limbs(&mut prefix, "state", state);
        self.row("block-spec-prefix", prefix);
        for (i, words) in specs.iter().enumerate() {
            let item = digest(*words)?;
            let mut prefix = base.clone();
            limbs(&mut prefix, "previous", state);
            state = hash::compress(&state, &item);
            field(&mut prefix, "index", i as u64 + 1)?;
            limbs(&mut prefix, "spec", item);
            limbs(&mut prefix, "state", state);
            self.row("block-spec-prefix", prefix);
        }
        Ok(state)
    }

    /// The rows of the rules without [`needs_context`], in certificate order. The rows of
    /// `wave` rules at a time exist twice while they are appended.
    fn plain_rules(
        &mut self,
        rules: &[vlean_cert::RuleInstance],
        hashes: &Hashes<'_>,
        wave: usize,
    ) -> Result<()> {
        for wave in rules.chunks(wave) {
            let parts: Vec<Result<FxHashMap<Key, Rows>>> = wave
                .par_chunks(super::RULE_CHUNK)
                .map(|rules| {
                    let mut part = FxHashMap::<Key, Rows>::default();
                    for rule in rules.iter().filter(|rule| !needs_context(&rule.rule)) {
                        let row = rule_row(rule, hashes)?;
                        part.entry((&rule.rule).into()).or_default().push(&row);
                    }
                    Ok(part)
                })
                .collect();
            for part in parts {
                for (name, rows) in part? {
                    self.rows.entry(name).or_default().append(rows);
                }
            }
        }
        Ok(())
    }

    fn rules(
        &mut self,
        cert: &Certificate,
        singletons: &FxHashMap<Id, Id>,
        hashes: &Hashes<'_>,
    ) -> Result<()> {
        let mut blocks = hashes.direct.iter();
        let mut names = Vec::new();
        let mut family_names = Vec::new();
        let mut spans = BTreeSet::new();
        // A few chunks per thread keep the threads busy without holding many rows twice.
        let wave = (3 * current_num_threads()).min(64) * super::RULE_CHUNK;
        self.plain_rules(&cert.rules, hashes, wave)?;
        let context: Vec<_> = cert
            .rules
            .par_iter()
            .with_min_len(super::RULE_CHUNK)
            .filter(|rule| needs_context(&rule.rule))
            .collect();
        for rule in context {
            if rule.rule == vlean_cert::inductive::interfaces::CLAIM {
                continue;
            }
            if rule.rule == "block-spec-prefix" {
                // The `block-spec-prefix` AIR proves the whole prefix chain of these specs.
                let fields = ["u", "params", "count"].map(|key| read_id(rule, key));
                let Field::Digests(specs) = &rule.fields["specs"] else {
                    return Err(eyre!("expected ordered block member specifications"));
                };
                let _root = self.block_spec_prefix(fields, specs)?;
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
            let mut row = rule_row(rule, hashes)?;
            if let Some(rank) = rule.rank {
                if vlean_cert::schema::is_point_admission(&rule.rule) {
                    spans.insert((rank, rank, None));
                }
            }
            if rule.rule.starts_with("np-seal-spec-")
                || rule.rule.starts_with("np-seal-publish-")
                || rule.rule == "np-seal-adm"
            {
                // The nested fold's axiom sets, as `type-axioms` for `family-ctor`.
                self.nested_axiom_columns(rule, &mut row)?;
            }
            match rule.rule.as_str() {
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
                // A nested public publication row publishes these member slots; each needs its
                // `family-member-name` row (`publish_family_member` reads `FamilyName`), as the
                // restored `1c75dc83` `nested-publish-*` rows had.
                "np-seal-publish-type" | "np-seal-publish-aux" | "np-seal-publish-ctor" => {
                    let block = read_id(rule, "block");
                    let slots: &[&str] = match rule.rule.as_str() {
                        "np-seal-publish-type" => &["c", "rec_slot"],
                        "np-seal-publish-aux" => &["rec_slot"],
                        _ => &["ctor"],
                    };
                    for key in slots {
                        let id = read_id(rule, key);
                        let d = digest(cert.slots.rows[id as usize].node.name)?;
                        let mut name = valid();
                        field(&mut name, "block", block)?;
                        field(&mut name, "member", id)?;
                        limbs(&mut name, "name", d);
                        family_names.push((block, hash::to_u32s(&d), name));
                    }
                }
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
        common.insert("first", input(header, "first").expect("rule field"));
        limbs(&mut common, "block", block.block);
        for i in 0..8 {
            let key = Key::from("interfaces.").index(i);
            common.insert(key, input(header, key).expect("opened interfaces"));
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
        self.row(
            Key::from("judgment-")
                .then(dir)
                .then("-")
                .index(j.kind as usize),
            row,
        );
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
        let mut declarations = Declarations::default();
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
                    field(&mut chain, "first", u64::from(index == 0))?;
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
            declarations.imports.push([addr, info, ax]);
            let mut chain = valid();
            field(&mut chain, "first", u64::from(index == 0))?;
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
                Key::from("import-opening-").index(slot_kind(&slot.kind) as usize),
                opening,
            );
        }
        let imports = self.rows.entry("imports".into()).or_default();
        let padding = empty_import_row(acc);
        let count = imports.len();
        if count == 0 {
            let mut first = padding.clone();
            field(&mut first, "first", 1)?;
            imports.push(&first);
        }
        for _ in imports.len()..height(count) {
            imports.push(&padding);
        }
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
            declarations
                .exports
                .push([declared.address, declared.info, ax]);
            self.records.insert((Bus::ExportCore, integer(id)?), core);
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
        self.declarations = (!mode).then_some(declarations);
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
                row.insert(name, value);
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
            let rows = self.rows.entry("axiom-subset".into()).or_default();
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
                rows.push(&row);
                if count == 0 {
                    break;
                }
                count -= 1;
            }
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

    /// Add the generated tables from streamed lookup counts, without building a matrix. Returns
    /// the counts on the buses that generate rows and on those in `more`.
    fn generate_streamed(
        &mut self,
        circuit: &KernelCircuit,
        cert: &Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
        more: &[Bus],
    ) -> Result<interactions::LookupCounts> {
        let buses: Vec<_> = [Bus::AbstractionScope, Bus::AxiomUnion, Bus::AxiomSubset]
            .iter()
            .chain(more)
            .map(|bus| bus.index())
            .collect();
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
            .filter_map(|(i, table)| Some(self.count_shape_lookups(table, plans[i + 2].as_ref()?)))
            .reduce(
                interactions::LookupCounts::default,
                lookup_eval::merge_counts,
            );
        self.generated_tables(cert, &mut counts, |witness, names, counts| {
            for (i, table) in circuit.tables().iter().enumerate() {
                if names.contains(&table.name()) {
                    if let Some(plan) = &plans[i + 2] {
                        let more = witness.count_shape_lookups(table, plan);
                        *counts = lookup_eval::merge_counts(std::mem::take(counts), more);
                    }
                }
            }
        })?;
        Ok(counts)
    }

    /// Rows before padding, if the table is in use.
    fn live(&self, name: &str) -> Option<usize> {
        let name = Key::from(name);
        let direct = || self.direct.get(&name).map(|direct| direct.rows);
        self.rows.get(&name).map(Rows::len).or_else(direct)
    }

    fn group_rows(&self, group: &Group) -> usize {
        group
            .members()
            .iter()
            .map(|member| self.live(&member.name).unwrap_or(0))
            .sum()
    }

    fn padded_height(&self, table: &Table) -> Option<usize> {
        match table {
            Table::Single(spec) => Some(height(self.live(&spec.name)?)),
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
        let empty: &[Entry] = &[];
        match table {
            Table::Single(spec) => {
                let columns = spec.input_columns();
                let rows = &self.rows[&Key::from(&spec.name)];
                let public = self.public.get(&spec.name).map_or(&[][..], Vec::as_slice);
                // Regular padding is the same at every position. The last row may
                // have a different witness, even if it is also padding.
                let padding = (rows.len() + 1 < h)
                    .then(|| spec.witness(&columns, empty, empty, &self.records, public, false));
                plan.count_generated(h, spec.width(), public, || {
                    |i: usize, out: &mut [F]| {
                        if let Some(pad) = padding.as_ref().filter(|_| i >= rows.len() && i + 1 < h)
                        {
                            out.copy_from_slice(pad);
                        } else {
                            spec.witness_into(
                                &columns,
                                rows.get(i),
                                rows.get(i + 1),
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
                        let rows = self.rows.get(&Key::from(&member.name))?;
                        if rows.is_empty() {
                            return None;
                        }
                        end += rows.len();
                        max_width = max_width.max(member.width());
                        Some((end, i, member, member.input_columns(), rows))
                    })
                    .collect();
                plan.count_generated(h, group.width(), &[], || {
                    let mut local = F::zero_vec(max_width);
                    let members = &members;
                    move |i: usize, out: &mut [F]| {
                        out.fill(F::ZERO);
                        let k = members.partition_point(|(end, ..)| *end <= i);
                        if let Some((end, member_idx, member, columns, rows)) = members.get(k) {
                            let row = rows.get(i - (end - rows.len()));
                            let local = &mut local[..member.width()];
                            member.witness_into(
                                columns,
                                row,
                                empty,
                                &self.records,
                                &[],
                                false,
                                local,
                            );
                            group.place_into(*member_idx, local, out);
                        }
                    }
                })
            }
        }
    }

    fn trace(&self, spec: &Spec) -> Option<Trace> {
        let rows = self.rows.get(&Key::from(&spec.name))?;
        let public_values = self.public.get(&spec.name).cloned().unwrap_or_default();
        let h = height(rows.len());
        let width = spec.width();
        let mut values = F::zero_vec(width * h);
        let columns = spec.input_columns();
        let empty: &[Entry] = &[];
        // Keep a global row index so next-row columns can cross worker boundaries.
        let (live, padding) = values.split_at_mut(rows.len() * width);
        live.par_chunks_exact_mut(width)
            .with_min_len(64)
            .enumerate()
            .for_each(|(i, out)| {
                spec.witness_into(
                    &columns,
                    rows.get(i),
                    rows.get(i + 1),
                    &self.records,
                    &public_values,
                    i + 1 == h,
                    out,
                );
            });
        if !padding.is_empty() {
            let (regular, last) = padding.split_at_mut(padding.len() - width);
            if !regular.is_empty() {
                let row =
                    spec.witness(&columns, empty, empty, &self.records, &public_values, false);
                for out in regular.chunks_exact_mut(width) {
                    out.copy_from_slice(&row);
                }
            }
            spec.witness_into(
                &columns,
                empty,
                empty,
                &self.records,
                &public_values,
                true,
                last,
            );
        }
        Some(Trace {
            matrix: RowMajorMatrix::new(values, spec.width()),
            public_values,
        })
    }

    /// A group's rows are its members' rows in selector order, each built by the member's own
    /// witness and placed into the shared layout; padding rows are zero. No rows, no trace.
    fn group_trace(&self, group: &Group) -> Option<Trace> {
        let total = self.group_rows(group);
        if total == 0 {
            return None;
        }
        let width = group.width();
        let mut values = F::zero_vec(width * height(total));
        let mut tail = &mut values[..];
        let empty: &[Entry] = &[];
        for (i, member) in group.members().iter().enumerate() {
            let Some(rows) = self.rows.get(&Key::from(&member.name)) else {
                continue;
            };
            // Disjoint, zero-initialized spans preserve selector order and
            // leave inactive columns and all padding zero.
            let (span, rest) = tail.split_at_mut(rows.len() * width);
            tail = rest;
            let columns = member.input_columns();
            span.par_chunks_exact_mut(width)
                .enumerate()
                .with_min_len(64)
                .for_each_init(
                    || F::zero_vec(member.width()),
                    |local, (j, out)| {
                        member.witness_into(
                            &columns,
                            rows.get(j),
                            empty,
                            &self.records,
                            &[],
                            false,
                            local,
                        );
                        group.place_into(i, local, out);
                    },
                );
        }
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
        row.insert(Key::from("previous.").index(i), value);
        row.insert(Key::from("accumulator.").index(i), value);
    }
    row
}

/// Check the streamed lookup counts against the counts of the built tables. For tests.
pub fn check_streamed_lookups(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
) -> Result<()> {
    let (cert, mut witness) = prepare(certificate, Witness::expressions, &mut |_| ())?;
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

pub(super) fn height(n: usize) -> usize {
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

fn poseidon_inputs(counts: &interactions::LookupCounts) -> Vec<[F; 16]> {
    // Only the input prefix is used. Sort it once, skipping the allocation
    // and canonical ordering of full messages used by other generated AIRs.
    let mut inputs: Vec<[F; 16]> = counts
        .keys()
        .filter(|(bus, _)| *bus == Bus::Compress.index())
        .map(|(_, msg)| msg[..16].try_into().unwrap())
        .collect();
    inputs.par_sort_unstable_by_key(|input| input.map(|limb| limb.as_canonical_u32()));
    inputs.dedup();
    inputs
}

pub(super) fn poseidon_trace(
    circuit: &KernelCircuit,
    counts: &interactions::LookupCounts,
) -> Option<Trace> {
    let mut inputs = poseidon_inputs(counts);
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

fn joined<T>(part: std::thread::ScopedJoinHandle<'_, T>) -> T {
    part.join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

/// Reserved, not used, by each thread of `prepare`.
const PART_STACK: usize = 64 << 20;

/// `expressions` gives the part of the expression store, like [`Witness::expressions`].
fn prepare(
    certificate: Certificate,
    expressions: impl FnOnce(&Certificate, &Hashes<'_>) -> Result<Witness> + Send,
    log: &mut impl FnMut(&'static str),
) -> Result<(Certificate, Witness)> {
    let cert = normalize::certificate(certificate)?;
    log("normalize");
    let hashes = Hashes::build(&cert)?;
    log("hashes");
    let mut witness = Witness::default();
    let singletons = witness.axiom_sets(&cert, &hashes)?;
    // The parts fill different tables and buses. Rules only read the axiom sets, which stay in
    // `witness`, and each part keeps its rows in the order of the certificate.
    let mut hashed = Witness {
        block_axioms: witness.block_axioms.clone(),
        ..Witness::default()
    };
    let mut others = Witness::default();
    let expressions = std::thread::scope(|scope| {
        let part = || std::thread::Builder::new().stack_size(PART_STACK);
        let expressions = part().spawn_scoped(scope, || expressions(&cert, &hashes))?;
        let others = part().spawn_scoped(scope, || others.other_stores(&cert, &hashes))?;
        let rules = part().spawn_scoped(scope, || {
            witness.rules(&cert, &singletons, &hashes)?;
            witness.boundaries(&cert, &hashes)
        })?;
        let hashed = hashed.hash_rows(&cert, &hashes);
        let expressions = joined(expressions)?;
        joined(others)?;
        hashed?;
        joined(rules)?;
        Ok::<_, eyre::Report>(expressions)
    })?;
    for part in [expressions, others, hashed] {
        for (name, rows) in part.rows {
            witness.rows.entry(name).or_default().append(rows);
        }
        witness.direct.extend(part.direct);
        witness.records.merge(part.records);
    }
    log("rows");
    Ok((cert, witness))
}

pub fn measure_dimensions(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
) -> Result<Vec<(usize, usize, usize)>> {
    super::check_certificate(&certificate)?;
    let (cert, mut witness) = prepare(certificate, Witness::expressions, &mut |_| ())?;
    let counts = witness.generate_streamed(circuit, &cert, vk, &[Bus::Compress])?;
    let mut dimensions = Vec::new();
    let mut account = |i: usize, h: usize| {
        dimensions.push((i, h, vk.inner.per_air[i].params.width.common_main));
    };
    for (air, bits) in RANGES {
        account(air, 1 << bits);
    }
    for (i, table) in circuit.tables().iter().enumerate() {
        if let Some(h) = witness.padded_height(table) {
            account(i + 2, h);
        }
    }
    let inputs = poseidon_inputs(&counts);
    if !inputs.is_empty() {
        account(circuit.tables().len() + 2, height(inputs.len()));
    }
    Ok(dimensions)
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
    edit: impl FnOnce(&mut FxHashMap<Key, Rows>, &mut Records, &mut BTreeMap<String, Vec<F>>),
) -> Result<(Traces, interactions::LookupCounts)> {
    build_with_owned(circuit, certificate.clone(), vk, edit)
}

pub fn build_with_owned(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
    edit: impl FnOnce(&mut FxHashMap<Key, Rows>, &mut Records, &mut BTreeMap<String, Vec<F>>),
) -> Result<(Traces, interactions::LookupCounts)> {
    let (mut traces, mut counts) = build_tables(
        circuit,
        certificate,
        vk,
        edit,
        RangeTables::Host,
        &mut |_| (),
    )?;
    *traces.last_mut().unwrap() = poseidon_trace(circuit, &counts);
    assign_multiplicities(circuit, vk, &mut traces, &mut counts);
    counts.retain(|_, count| *count != F::ZERO);
    Ok((traces, counts))
}

/// As `build_with_owned`, with the Poseidon2 table left as the requests that determine it.
pub(super) fn build_compact(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
    ranges: RangeTables,
    log: &mut impl FnMut(&'static str),
) -> Result<(CompactTraces, interactions::LookupCounts)> {
    let (traces, counts) = build_tables(circuit, certificate, vk, |_, _, _| (), ranges, log)?;
    log("release_inputs");
    finish_compact(circuit, vk, traces, counts, log)
}

fn finish_compact(
    circuit: &KernelCircuit,
    vk: &MultiStarkVerifyingKey<SC>,
    mut traces: Traces,
    mut counts: interactions::LookupCounts,
    log: &mut impl FnMut(&'static str),
) -> Result<(CompactTraces, interactions::LookupCounts)> {
    let poseidon = PoseidonRequests::take(vk, &mut counts)?;
    log("poseidon_requests");
    assign_multiplicities(circuit, vk, &mut traces, &mut counts);
    counts.retain(|_, count| *count != F::ZERO);
    log("assign_multiplicities");
    Ok((CompactTraces { traces, poseidon }, counts))
}

/// Every table except Poseidon2, before multiplicities are assigned, and all lookup counts.
fn build_tables(
    circuit: &KernelCircuit,
    certificate: Certificate,
    vk: &MultiStarkVerifyingKey<SC>,
    edit: impl FnOnce(&mut FxHashMap<Key, Rows>, &mut Records, &mut BTreeMap<String, Vec<F>>),
    ranges: RangeTables,
    log: &mut impl FnMut(&'static str),
) -> Result<(Traces, interactions::LookupCounts)> {
    let (mut cert, mut witness) = prepare(certificate, Witness::expressions, log)?;
    log("release_hashes");
    edit(&mut witness.rows, &mut witness.records, &mut witness.public);

    // No later step reads the rules, and each owns several small allocations.
    let rules = std::mem::take(&mut cert.rules);
    let (mut traces, ()) = join(|| witness.collect(circuit), || drop(rules));
    log("expand");
    let mut counts = interactions::collect_for(vk, &traces, ranges);
    log("count_lookups");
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
                        interactions::count_for(vk, air, trace, counts, ranges);
                    }
                }
            }
        }
        if replaced {
            *counts = interactions::collect_for(vk, &traces, ranges);
        }
    };
    witness.generated_tables(&cert, &mut counts, refresh)?;
    if ranges == RangeTables::Host {
        for (air, bits) in RANGES {
            traces[air] = Some(range_trace(bits));
        }
    }
    log("generated_tables");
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_rows_keep_their_order_across_parallel_chunks() -> Result<()> {
        fn empty<T>() -> vlean_cert::Store<T> {
            vlean_cert::Store {
                providers: 1,
                rows: vec![],
            }
        }
        let cert = Certificate {
            stores: vlean_cert::Stores {
                expressions: empty(),
                levels: empty(),
                expression_arrays: empty(),
                level_arrays: empty(),
                axiom_sets: vec![],
            },
            slots: empty(),
            imports: vec![],
            exports: vec![],
            rules: vec![],
            boundary: None,
        };
        let hashes = Hashes::build(&cert)?;
        let names = ["left", "right", "admission-span"];
        // One full wave of two chunks, then a wave of a full and a partial chunk.
        let wave = 2 * super::super::RULE_CHUNK;
        let count = wave + super::super::RULE_CHUNK + 5;
        let rules: Vec<_> = (0..count)
            .map(|i| vlean_cert::RuleInstance {
                rule: names[i % names.len()].into(),
                fields: vlean_cert::Fields::from_integers(&[("e", i as u64)], &[]),
                rank: None,
            })
            .collect();
        let mut witness = Witness::default();
        witness.plain_rules(&rules, &hashes, wave)?;
        assert_eq!(witness.rows.len(), 2);
        for (start, name) in names[..2].iter().enumerate() {
            let rows = &witness.rows[&Key::from(*name)];
            let indices = (start..count).step_by(names.len());
            assert_eq!(rows.len(), indices.len());
            for (i, source) in indices.enumerate() {
                assert_eq!(input(rows.get(i), "e"), Some(F::from_usize(source)));
            }
        }
        Ok(())
    }

    #[test]
    fn poseidon_rows_follow_distinct_canonical_input_prefixes() {
        let mut counts = interactions::LookupCounts::default();
        for (bus, input, output) in [
            (Bus::Compress, 2, 0),
            (Bus::Compress, 1, 2),
            (Bus::Compress, 1, 3),
            (Bus::AxiomSubset, 0, 0),
        ] {
            let mut msg = vec![F::from_u32(input); 16];
            msg.push(F::from_u32(output));
            counts.insert((bus.index(), msg), F::ONE);
        }
        assert_eq!(poseidon_inputs(&counts), vec![[F::ONE; 16], [F::TWO; 16]]);
    }
}
