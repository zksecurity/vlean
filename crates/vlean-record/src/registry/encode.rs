//! From a certificate to records that only need global IDs filled in.
//!
//! This part runs on the recording workers. References are positions among the
//! unit's own records of a table, so the interner only has to look them up. A
//! symbol names a slot in expressions and rows, apart from the slot's opening,
//! so equal public names agree across units whichever parts of the slot each
//! one opens. Equal rows are equal rule instances, ranks included.
use super::{
    order::{self, Groups},
    Premise, Premises, Provider,
};
use eyre::{bail, ensure, ContextCompat, Result};
use rustc_hash::{FxHashMap, FxHasher};
use std::hash::Hasher;
use vlean_cert::{
    schema::{catalog, premise_rank_index, FieldType, RuleSchema},
    ArrayNode, Certificate, Digest, ExprNode, Expression, ExpressionArray, Field, Fields, Id,
    Import, Level, LevelArray, LevelNode, NameComponent, RuleInstance, Slot, SlotKind, SlotRole,
    Store,
};
use vlean_dag::{
    self as dag, ExpressionTag, Kind, LevelTag, NameTag, OpeningKind, OpeningRole, StoreKind, Table,
};
use vlean_refcheck::dependencies::RowDependencies;

/// A translation of the IDs of each `Kind` that has local IDs.
#[derive(Default)]
pub(super) struct Ids([IdMap; 6]);

/// The recorder numbers objects without large gaps, so most IDs are indices.
#[derive(Default)]
struct IdMap {
    /// `NONE` where there is no ID.
    dense: Vec<u64>,
    /// All IDs that `dense` was too short for when they were added.
    sparse: FxHashMap<u64, u64>,
}

impl IdMap {
    const NONE: u64 = u64::MAX;

    fn get(&self, id: u64) -> Option<u64> {
        match self.dense.get(id as usize) {
            Some(&to) if to != Self::NONE => Some(to),
            _ if self.sparse.is_empty() => None,
            _ => self.sparse.get(&id).copied(),
        }
    }

    /// Whether the ID is new. It keeps its value otherwise.
    fn insert(&mut self, id: u64, to: u64) -> bool {
        if self.get(id).is_some() {
            return false;
        }
        let limit = 2 * self.dense.len() as u64 + 64;
        if id >= limit || to == Self::NONE {
            self.sparse.insert(id, to);
            return true;
        }
        let at = id as usize;
        if at >= self.dense.len() {
            self.dense.resize(at + 1, Self::NONE);
        }
        self.dense[at] = to;
        true
    }
}

impl Ids {
    pub fn insert(&mut self, kind: Kind, from: u64, to: u64) -> Result<()> {
        let new = self.0[kind as usize].insert(from, to);
        ensure!(new, "duplicate {kind:?} id {from}");
        Ok(())
    }
    pub fn get(&self, kind: Kind, id: u64) -> Result<u64> {
        let map = self.0.get(kind as usize);
        map.and_then(|map| map.get(id))
            .with_context(|| format!("unresolved {kind:?} id {id}"))
    }
}

/// One field of a record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Word {
    Plain(u64),
    /// A record of the same unit.
    Ref(Table, u64),
    /// The same or nothing, written as one plus the ID or zero.
    Optional(Table, Option<u64>),
}
use Word::{Optional, Plain, Ref};

impl Word {
    /// The integer that stands for it in a record.
    pub fn value(self) -> u64 {
        match self {
            Plain(value) | Ref(_, value) => value,
            // The addition only wraps for fingerprints.
            Optional(_, value) => value.map_or(0, |value| value.wrapping_add(1)),
        }
    }
}

/// The fields that some rows of a rule have in common.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Shape {
    pub rule: String,
    /// Name, kind and premise index.
    pub fields: Vec<(String, Kind, u32)>,
}

/// One admission unit. References are positions among the records with the
/// same table, or among `texts`.
pub(super) struct Unit {
    pub texts: Vec<Vec<u8>>,
    /// Records other than rows and texts, each after those it refers to.
    pub tables: Vec<Table>,
    ends: Vec<usize>,
    words: Vec<Word>,
    /// Shapes that this worker had not seen before. The rows count all shapes
    /// of the worker in order.
    pub shapes: Vec<Shape>,
    pub row_shapes: Vec<usize>,
    /// Ranks and operands of all rows, by the fields of their shapes.
    pub operands: Vec<u64>,
    /// With positions as symbols.
    pub premises: Premises,
    pub groups: Groups,
    /// By `StoreKind`.
    pub stores: [dag::Store; 6],
    pub imports: Vec<u64>,
    /// Symbols.
    pub exports: Vec<u64>,
    /// Symbols of the unit's own declarations.
    pub admitted: Vec<u64>,
}

impl Unit {
    pub fn records(&self) -> impl Iterator<Item = (Table, &[Word])> {
        let mut start = 0;
        self.tables
            .iter()
            .zip(&self.ends)
            .map(move |(&table, &end)| {
                let words = &self.words[start..end];
                start = end;
                (table, words)
            })
    }
}

/// The shapes that one worker has seen. Member names and types come from the
/// schema, so entries can outlive a unit's local object bindings.
#[derive(Default)]
pub(super) struct Shapes {
    rules: FxHashMap<String, Known>,
    count: usize,
}

struct Known {
    schema: &'static RuleSchema,
    /// Whether a flag among the operands can change the kind of others.
    flagged: bool,
    shapes: Vec<(usize, Shape)>,
}

impl Shapes {
    /// The shape of a row, which is also added to `new` if this is its first.
    fn get(&mut self, row: &RuleInstance, new: &mut Vec<Shape>) -> Result<(usize, &Shape)> {
        if !self.rules.contains_key(&row.rule) {
            let schema = catalog()
                .rule(&row.rule)
                .with_context(|| format!("unknown rule {}", row.rule))?;
            let known = Known {
                schema,
                flagged: schema.family.is_some() && schema.fields.contains_key("ok"),
                shapes: Vec::new(),
            };
            self.rules.insert(row.rule.clone(), known);
        }
        let known = self.rules.get_mut(&row.rule).expect("inserted rule");
        let same = |(_, shape): &(usize, Shape)| {
            row.fields
                .keys()
                .eq(shape.fields.iter().map(|(name, ..)| name))
                && (!known.flagged
                    || shape.fields.iter().all(|&(ref name, kind, _)| {
                        field_kind(known.schema, name, &row.fields)
                            .is_ok_and(|found| found.0 == kind)
                    }))
        };
        let at = match known.shapes.iter().position(same) {
            Some(at) => at,
            None => {
                let fields = row.fields.keys().map(|name| {
                    let (kind, premise) = field_kind(known.schema, name, &row.fields)?;
                    Ok((name.clone(), kind, premise))
                });
                let shape = Shape {
                    rule: row.rule.clone(),
                    fields: fields.collect::<Result<_>>()?,
                };
                new.push(shape.clone());
                known.shapes.push((self.count, shape));
                self.count += 1;
                known.shapes.len() - 1
            }
        };
        let (id, shape) = &known.shapes[at];
        Ok((*id, shape))
    }
}

fn field_kind(schema: &RuleSchema, name: &str, fields: &Fields) -> Result<(Kind, u32)> {
    let kind = match schema.operand_type(name, fields) {
        Some(FieldType::Expression) => Kind::Expression,
        Some(FieldType::Level) => Kind::Level,
        Some(FieldType::ExpressionArray) => Kind::ExpressionArray,
        Some(FieldType::LevelArray) => Kind::LevelArray,
        Some(FieldType::Slot) => Kind::Slot,
        Some(FieldType::AxiomSet) => Kind::AxiomSet,
        Some(FieldType::Natural) if schema.is_admission_rank(name) => Kind::AdmissionRank,
        Some(FieldType::Natural) => Kind::Natural,
        Some(FieldType::Digest) => Kind::Digest,
        Some(FieldType::Digests) => Kind::Digests,
        None => match premise_rank_index(name) {
            Some(premise) => return Ok((Kind::PremiseRank, premise.try_into()?)),
            None => bail!("unknown field {name} of {}", schema.rule),
        },
    };
    Ok((kind, 0))
}

#[derive(Default)]
struct Encoder {
    /// Positions of local IDs.
    ids: Ids,
    texts: Vec<Vec<u8>>,
    text_index: FxHashMap<Vec<u8>, u64>,
    digest_index: FxHashMap<Digest, u64>,
    tables: Vec<Table>,
    ends: Vec<usize>,
    words: Vec<Word>,
    /// Records of each table so far.
    counts: [u64; dag::FIXED_TABLES],
    /// The first record with some content, by hash.
    contents: FxHashMap<u64, Content>,
}

struct Content {
    /// Index among all records, and how many of its words are the content.
    record: usize,
    len: usize,
    /// Position in its table.
    position: u64,
    uses: u64,
}

impl Encoder {
    fn record(&mut self, table: Table, words: impl IntoIterator<Item = Word>) -> u64 {
        self.words.extend(words);
        self.tables.push(table);
        self.ends.push(self.words.len());
        let at = &mut self.counts[table as usize];
        *at += 1;
        *at - 1
    }

    /// The position of the first record in a table that starts with these
    /// words, and how often this was asked before. The caller adds a record
    /// if there is none.
    fn find(&mut self, table: Table, words: &[Word]) -> (u64, u64) {
        let mut h = FxHasher::default();
        h.write_usize(table as usize);
        for word in words {
            h.write_u64(word.value());
        }
        let mut hash = h.finish();
        loop {
            let Some(found) = self.contents.get_mut(&hash) else {
                let position = self.counts[table as usize];
                let content = Content {
                    record: self.tables.len(),
                    len: words.len(),
                    position,
                    uses: 1,
                };
                self.contents.insert(hash, content);
                return (position, 0);
            };
            let start = found.record.checked_sub(1).map_or(0, |i| self.ends[i]);
            if self.tables[found.record] == table && self.words[start..start + found.len] == *words
            {
                found.uses += 1;
                return (found.position, found.uses - 1);
            }
            hash = hash.wrapping_add(1);
        }
    }

    /// A record for a local ID. A further one with the same content differs in
    /// the last field, so that both local IDs can be told apart.
    fn bind(&mut self, kind: Kind, local: Id, words: &[Word]) -> Result<u64> {
        let table = kind.table().context("kind without a table")?;
        let (_, copy) = self.find(table, words);
        let words = words.iter().copied().chain([Plain(copy)]);
        let at = self.record(table, words);
        self.ids.insert(kind, local, at)?;
        Ok(at)
    }

    /// Equal lists have one position, so that `bind` can compare records that
    /// contain them.
    fn list(&mut self, words: Vec<Word>) -> u64 {
        let (at, uses) = self.find(Table::Lists, &words);
        if uses == 0 {
            self.record(Table::Lists, words);
        }
        at
    }

    fn get(&self, kind: Kind, id: Id) -> Result<Word> {
        let table = kind.table().context("kind without a table")?;
        Ok(Ref(table, self.ids.get(kind, id)?))
    }

    fn text(&mut self, bytes: Vec<u8>) -> Word {
        let at = self.texts.len() as u64;
        let at = *self.text_index.entry(bytes).or_insert_with_key(|bytes| {
            self.texts.push(bytes.clone());
            at
        });
        Ref(Table::Texts, at)
    }

    fn digest(&mut self, digest: &Digest) -> u64 {
        if let Some(&at) = self.digest_index.get(digest) {
            return at;
        }
        let at = self.record(Table::Digests, digest.map(|limb| Plain(limb.into())));
        self.digest_index.insert(*digest, at);
        at
    }

    fn digests(&mut self, digests: &[Digest]) -> u64 {
        let ids: Vec<_> = digests
            .iter()
            .map(|digest| Ref(Table::Digests, self.digest(digest)))
            .collect();
        self.list(ids)
    }

    fn store<T, const N: usize>(
        &mut self,
        kind: Kind,
        store: &Store<T>,
        record: impl Fn(&mut Self, &T) -> Result<[Word; N]>,
    ) -> Result<dag::Store> {
        let (mut out, order) = layout(store)?;
        // References within a store decrease, so each one is already bound.
        for (local, at) in order {
            let record = record(self, &store.rows[at].node)?;
            out.objects[at] = self.bind(kind, local, &record)?;
        }
        Ok(out)
    }

    fn level(&mut self, level: &Level) -> Result<[Word; 4]> {
        let get = |id| self.get(Kind::Level, id);
        let none = Plain(0);
        let (tag, a, b) = match level.node {
            LevelNode::Zero => (LevelTag::Zero, none, none),
            LevelNode::Succ { level } => (LevelTag::Succ, get(level)?, none),
            LevelNode::Max { left, right } => (LevelTag::Max, get(left)?, get(right)?),
            LevelNode::Imax { left, right } => (LevelTag::Imax, get(left)?, get(right)?),
            LevelNode::Param { index } => (LevelTag::Param, Plain(index), none),
        };
        Ok([Plain(tag.code()), a, b, Plain(level.lpb)])
    }

    fn array(&self, node: &ArrayNode, array: Kind, entry: Kind) -> Result<[Word; 2]> {
        let table = array.table().context("array without a table")?;
        Ok(match *node {
            ArrayNode::Nil => [Optional(table, None), Plain(0)],
            ArrayNode::Snoc { prefix, entry: e } => [
                Optional(table, Some(self.ids.get(array, prefix)?)),
                self.get(entry, e)?,
            ],
        })
    }

    fn level_array(&mut self, array: &LevelArray) -> Result<[Word; 4]> {
        let [prefix, entry] = self.array(&array.node, Kind::LevelArray, Kind::Level)?;
        Ok([prefix, entry, Plain(array.len), Plain(array.lpb)])
    }

    fn expression_array(&mut self, array: &ExpressionArray) -> Result<[Word; 5]> {
        let [prefix, entry] = self.array(&array.node, Kind::ExpressionArray, Kind::Expression)?;
        let [len, loose, fvars] = [array.len, array.lbr, array.fvb].map(Plain);
        Ok([prefix, entry, len, loose, fvars])
    }

    fn expression(&mut self, expression: &Expression) -> Result<[Word; 8]> {
        use ExpressionTag as T;
        let get = |id| self.get(Kind::Expression, id);
        let slot = |id| self.get(Kind::Slot, id);
        let none = Plain(0);
        let (tag, [a, b, c]) = match &expression.node {
            ExprNode::Bvar { index } => (T::Bvar, [Plain(*index), none, none]),
            ExprNode::Fvar { level, ty } => (T::Fvar, [Plain(*level), get(*ty)?, none]),
            ExprNode::Sort { level } => (T::Sort, [self.get(Kind::Level, *level)?, none, none]),
            ExprNode::Const { slot: s, levels } => {
                let levels = self.get(Kind::LevelArray, *levels)?;
                (T::Const, [slot(*s)?, levels, none])
            }
            ExprNode::App { function, argument } => {
                (T::App, [get(*function)?, get(*argument)?, none])
            }
            ExprNode::Lam { domain, body } => (T::Lam, [get(*domain)?, get(*body)?, none]),
            ExprNode::Pi { domain, body } => (T::Pi, [get(*domain)?, get(*body)?, none]),
            ExprNode::Let { ty, value, body } => (T::Let, [get(*ty)?, get(*value)?, get(*body)?]),
            ExprNode::Proj {
                structure,
                index,
                target,
            } => (T::Proj, [slot(*structure)?, Plain(*index), get(*target)?]),
            ExprNode::Nat { digits } => {
                let bytes = digits.iter().flat_map(|d| d.to_le_bytes()).collect();
                (T::Nat, [self.text(bytes), none, none])
            }
            ExprNode::Str { value } => (T::Str, [self.text(value.as_bytes().into()), none, none]),
        };
        Ok([
            Plain(tag.code()),
            a,
            b,
            c,
            Plain(expression.lbr),
            Plain(expression.fvb),
            Plain(expression.lpb),
            self.get(Kind::AxiomSet, expression.ax)?,
        ])
    }

    fn opening(&mut self, symbol: Word, slot: &Slot) -> Result<u64> {
        let kind = match slot.kind {
            SlotKind::Axiom => OpeningKind::Axiom,
            SlotKind::Definition => OpeningKind::Definition,
            SlotKind::Theorem => OpeningKind::Theorem,
            SlotKind::Opaque => OpeningKind::Opaque,
            SlotKind::Inductive => OpeningKind::Inductive,
            SlotKind::Constructor => OpeningKind::Constructor,
            SlotKind::Recursor => OpeningKind::Recursor,
            SlotKind::Quot => OpeningKind::Quot,
            SlotKind::QuotMk => OpeningKind::QuotMk,
            SlotKind::QuotLift => OpeningKind::QuotLift,
            SlotKind::QuotInd => OpeningKind::QuotInd,
        };
        let mut components = Vec::new();
        for part in &slot.name_components {
            let (tag, text) = match part {
                NameComponent::Str(text) => (NameTag::Str, text),
                NameComponent::Num(text) => (NameTag::Num, text),
            };
            components.extend([Plain(tag.code()), self.text(text.as_bytes().into())]);
        }
        let (role, rank) = match slot.role {
            SlotRole::Imported => (OpeningRole::Imported, 0),
            SlotRole::Admitted { rank } => (OpeningRole::Admitted, rank),
            SlotRole::Private { rank } => (OpeningRole::Private, rank),
        };
        let value = slot
            .value
            .map(|value| self.ids.get(Kind::Expression, value))
            .transpose()?;
        let record = [
            symbol,
            Plain(kind.code()),
            Plain(slot.u),
            self.get(Kind::Expression, slot.ty)?,
            Optional(Table::Expressions, value),
            Ref(Table::Digests, self.digest(&slot.name)),
            Ref(Table::Lists, self.list(components)),
            self.get(Kind::AxiomSet, slot.ax)?,
            Plain(role.code()),
            Plain(rank),
        ];
        Ok(self.record(Table::Openings, record))
    }

    fn import(&mut self, import: &Import) -> Result<u64> {
        let mut fields = Vec::new();
        for (name, value) in &import.info_fields {
            let (kind, value) = match value {
                Field::Integer(n) => (Kind::Natural, Plain(*n)),
                Field::Digest(d) => (Kind::Digest, Ref(Table::Digests, self.digest(d))),
                Field::Digests(ds) => (Kind::Digests, Ref(Table::Lists, self.digests(ds))),
            };
            fields.extend([self.text(name.as_bytes().into()), Plain(kind.code()), value]);
        }
        let record = [
            self.get(Kind::Slot, import.slot)?,
            Ref(Table::Digests, self.digest(&import.address)),
            Ref(Table::Digests, self.digest(&import.info)),
            Ref(Table::Digests, self.digest(&import.axioms)),
            Ref(Table::Lists, self.list(fields)),
            Ref(Table::Lists, self.digests(&import.recursor_rules)),
            Plain(import.bind_type.into()),
            Plain(import.bind_value.into()),
        ];
        Ok(self.record(Table::Imports, record))
    }

    fn row(
        &mut self,
        ids: &Ids,
        shape: &Shape,
        row: &RuleInstance,
        out: &mut Vec<u64>,
    ) -> Result<()> {
        out.push(match row.rank {
            Some(rank) => rank.checked_add(1).context("invalid rank")?,
            None => 0,
        });
        for (value, (name, kind, _)) in row.fields.values().zip(&shape.fields) {
            out.push(match (kind, value) {
                (Kind::Digest, Field::Digest(d)) => self.digest(d),
                (Kind::Digests, Field::Digests(ds)) => self.digests(ds),
                (Kind::Natural | Kind::PremiseRank | Kind::AdmissionRank, Field::Integer(n)) => *n,
                (_, Field::Integer(id)) => ids.get(*kind, *id)?,
                _ => bail!("wrong type for field {name} of {}", row.rule),
            });
        }
        Ok(())
    }
}

/// The runs of local IDs, and the rows by increasing local ID.
fn layout<T>(store: &Store<T>) -> Result<(dag::Store, Vec<(Id, usize)>)> {
    let mut out = dag::Store {
        providers: store.providers.into(),
        runs: Vec::new(),
        objects: vec![0; store.rows.len()],
    };
    let mut order = Vec::with_capacity(store.rows.len());
    for (at, row) in store.rows.iter().enumerate() {
        order.push((row.id(store.providers).context("invalid local ID")?, at));
        push_run(&mut out, row.seq, row.tag.into());
    }
    order.sort_unstable();
    Ok((out, order))
}

fn push_run(store: &mut dag::Store, seq: u64, tag: u64) {
    match store.runs.last_mut() {
        Some([first, t, len]) if *t == tag && first.checked_add(*len) == Some(seq) => *len += 1,
        _ => store.runs.push([seq, tag, 1]),
    }
}

/// Rows from which a second thread helps with a unit.
const LARGE: usize = 1 << 17;

/// Encode the certificate of one complete admission unit, with the premises
/// that its replay used. The unit's position only names its private slots.
pub(super) fn encode(
    unit: usize,
    cert: &Certificate,
    observed: Vec<RowDependencies>,
    shapes: &mut Shapes,
) -> Result<Unit> {
    ensure!(
        cert.boundary.is_none(),
        "a unit cannot have a mixed boundary"
    );
    ensure!(observed.len() == cert.rules.len(), "wrong premise count");
    let mut e = Encoder::default();
    let mut axiom_sets = dag::Store {
        providers: 1,
        ..Default::default()
    };
    for set in &cert.stores.axiom_sets {
        let opening = set.addresses.as_ref().map(|list| e.digests(list));
        let record = [
            Ref(Table::Digests, e.digest(&set.digest)),
            Optional(Table::Lists, opening),
        ];
        push_run(&mut axiom_sets, set.id, 0);
        let at = e.bind(Kind::AxiomSet, set.id, &record)?;
        axiom_sets.objects.push(at);
    }
    // Name every slot before the expressions that its opening refers to.
    let (mut slots, order) = layout(&cert.slots)?;
    let mut private = 0;
    let mut admitted = Vec::new();
    for &(local, at) in &order {
        let slot = &cert.slots.rows[at].node;
        let record = if slot.role.is_private() {
            private += 1;
            [Plain(1), Plain(unit as u64), Plain(private - 1)]
        } else {
            let name = Ref(Table::Digests, e.digest(&slot.name));
            [Plain(0), name, Plain(0)]
        };
        let symbol = e.bind(Kind::Slot, local, &record)?;
        if slot.role.admission_rank().is_some() {
            admitted.push(symbol);
        }
    }
    let stores = &cert.stores;
    let levels = e.store(Kind::Level, &stores.levels, Encoder::level)?;
    let level_arrays = e.store(Kind::LevelArray, &stores.level_arrays, Encoder::level_array)?;
    let expressions = e.store(Kind::Expression, &stores.expressions, Encoder::expression)?;
    let expression_arrays = e.store(
        Kind::ExpressionArray,
        &stores.expression_arrays,
        Encoder::expression_array,
    )?;
    for &(local, at) in &order {
        let symbol = e.get(Kind::Slot, local)?;
        slots.objects[at] = e.opening(symbol, &cert.slots.rows[at].node)?;
    }
    let imports = cert
        .imports
        .iter()
        .map(|import| e.import(import))
        .collect::<Result<_>>()?;
    let exports = cert
        .exports
        .iter()
        .map(|&slot| e.ids.get(Kind::Slot, slot))
        .collect::<Result<_>>()?;
    // All IDs are bound, so the rows and their premises are independent.
    let ids = std::mem::take(&mut e.ids);
    let connect = || {
        let premises = premises(&ids, observed)?;
        Ok((order::groups(&premises)?, premises))
    };
    let mut new = Vec::new();
    let mut operands = Vec::new();
    let mut row_shapes = Vec::with_capacity(cert.rules.len());
    let mut rows = || -> Result<()> {
        for row in &cert.rules {
            let (id, shape) = shapes.get(row, &mut new)?;
            row_shapes.push(id);
            e.row(&ids, shape, row, &mut operands)?;
        }
        Ok(())
    };
    let (rows, connected): (_, Result<_>) = if cert.rules.len() < LARGE {
        (rows(), connect())
    } else {
        std::thread::scope(|scope| -> Result<_> {
            let other = std::thread::Builder::new().spawn_scoped(scope, connect)?;
            let rows = rows();
            let connected = other
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            Ok((rows, connected))
        })?
    };
    rows?;
    let (groups, premises) = connected?;
    // In the order of `StoreKind`.
    let stores: [dag::Store; StoreKind::ALL.len()] = [
        axiom_sets,
        levels,
        level_arrays,
        expressions,
        expression_arrays,
        slots,
    ];
    Ok(Unit {
        texts: e.texts,
        tables: e.tables,
        ends: e.ends,
        words: e.words,
        shapes: new,
        row_shapes,
        operands,
        groups,
        premises,
        stores,
        imports,
        exports,
        admitted,
    })
}

fn premises(ids: &Ids, rows: Vec<RowDependencies>) -> Result<Premises> {
    let ranked = |premise: usize| -> Result<_> { Ok(dag::Slot::Ranked(premise.try_into()?)) };
    let count = rows
        .iter()
        .map(|row| row.premises.len() + row.imports.len())
        .sum();
    let mut out = Premises {
        ends: Vec::with_capacity(rows.len()),
        items: Vec::with_capacity(count),
    };
    for row in rows {
        ensure!(
            row.assumptions.is_empty(),
            "a unit cannot assume a judgment"
        );
        let start = out.items.len();
        for (premise, slot) in row.imports {
            out.items.push(Premise {
                slot: ranked(premise)?,
                provider: Provider::Import {
                    slot,
                    symbol: ids.get(Kind::Slot, slot)?,
                },
            });
        }
        for edge in row.premises {
            out.items.push(Premise {
                slot: edge.premise.map_or(Ok(dag::Slot::Structural), ranked)?,
                provider: Provider::Row(edge.provider),
            });
        }
        // Stable, so structural premises keep their order.
        out.items[start..].sort_by_key(|premise| premise.slot);
        out.ends.push(out.items.len());
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ids_can_have_gaps_but_no_second_value() -> Result<()> {
        let mut ids = Ids::default();
        let far = [1 << 40, u64::MAX, 300, 100];
        for (i, id) in far.into_iter().chain(0..400).chain([1000]).enumerate() {
            let again = i >= far.len() && far.contains(&id);
            assert_eq!(ids.insert(Kind::Level, id, id ^ 1).is_err(), again);
        }
        for id in far.into_iter().chain(0..400).chain([1000]) {
            assert_eq!(ids.get(Kind::Level, id)?, id ^ 1);
            assert!(ids.insert(Kind::Level, id, 7).is_err());
            assert!(ids.get(Kind::Expression, id).is_err());
        }
        assert!(ids.get(Kind::Level, 999).is_err());
        assert!(ids.get(Kind::Level, u64::MAX - 1).is_err());
        ids.insert(Kind::Level, 999, u64::MAX)?;
        assert_eq!(ids.get(Kind::Level, 999)?, u64::MAX);
        Ok(())
    }
}
