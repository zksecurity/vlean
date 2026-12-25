//! From a certificate to global records.
//!
//! Every local ID becomes the ID of a record with the same content. A symbol
//! names a slot in expressions and rows, apart from the slot's opening, so
//! equal public names agree across units whichever parts of the slot each one
//! opens. Equal rows are equal rule instances, ranks included.
use super::{
    intern::{Shape, Sink},
    Premise, Premises, Provider, Term,
};
use eyre::{bail, ensure, ContextCompat, Result};
use rustc_hash::FxHashMap;
use vlean_cert::{
    schema::{catalog, premise_rank_index, FieldType, RuleSchema},
    ArrayNode, Certificate, ExprNode, Expression, ExpressionArray, Field, Fields, Id, Import,
    Level, LevelArray, LevelNode, NameComponent, RuleInstance, Slot, SlotKind, SlotRole, Store,
};
use vlean_dag::{self as dag, ExpressionTag, Kind, LevelTag, StoreKind, Table};
use vlean_refcheck::dependencies::RowDependencies;

/// The position in this list is the code in the file.
pub(super) const SLOT_KINDS: [SlotKind; 11] = [
    SlotKind::Axiom,
    SlotKind::Definition,
    SlotKind::Theorem,
    SlotKind::Opaque,
    SlotKind::Inductive,
    SlotKind::Constructor,
    SlotKind::Recursor,
    SlotKind::Quot,
    SlotKind::QuotMk,
    SlotKind::QuotLift,
    SlotKind::QuotInd,
];

/// Global IDs of each `Kind` that has local IDs, or the inverse.
#[derive(Default)]
pub(super) struct Ids([FxHashMap<u64, u64>; 6]);

impl Ids {
    pub fn insert(&mut self, kind: Kind, from: u64, to: u64) -> Result<()> {
        let old = self.0[kind as usize].insert(from, to);
        ensure!(old.is_none(), "duplicate {kind:?} id {from}");
        Ok(())
    }
    pub fn get(&self, kind: Kind, id: u64) -> Result<u64> {
        let map = self.0.get(kind as usize);
        map.and_then(|map| map.get(&id).copied())
            .with_context(|| format!("unresolved {kind:?} id {id}"))
    }
}

/// Fields that hold a value or nothing are one plus the value, or zero. The
/// addition only wraps for fingerprints.
fn some(id: u64) -> u64 {
    id.wrapping_add(1)
}

/// Shape IDs belong to one graph. Member names and types come from the schema,
/// so entries can outlive a unit's local object bindings.
#[derive(Default)]
pub(super) struct Shapes {
    rules: FxHashMap<String, Known>,
    count: usize,
}

struct Known {
    schema: &'static RuleSchema,
    /// Whether a flag among the operands can change the kind of others.
    flagged: bool,
    shapes: Vec<Shape>,
}

impl Shapes {
    fn get(&mut self, row: &RuleInstance) -> Result<&Shape> {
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
        let same = |shape: &Shape| {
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
                known.shapes.push(Shape {
                    id: self.count,
                    rule: row.rule.clone(),
                    fields: fields.collect::<Result<_>>()?,
                });
                self.count += 1;
                known.shapes.len() - 1
            }
        };
        Ok(&known.shapes[at])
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

struct Encoder<'a, S> {
    ids: Ids,
    sink: &'a mut S,
    /// Local occurrences of each global record so far, by table.
    copies: FxHashMap<(Table, u64), u64>,
}

impl<S: Sink> Encoder<'_, S> {
    /// Give a local ID a global ID that no other local ID of this unit has. A
    /// further occurrence of the same content differs in the last field.
    fn bind(&mut self, kind: Kind, local: Id, mut record: Vec<u64>) -> Result<u64> {
        let table = kind.table().context("kind without a table")?;
        record.push(0);
        let mut id = self.sink.object(table, &record)?;
        let copies = self.copies.entry((table, id)).or_insert(0);
        if *copies > 0 {
            *record.last_mut().expect("copy field") = *copies;
            id = self.sink.object(table, &record)?;
        }
        *copies += 1;
        self.ids.insert(kind, local, id)?;
        Ok(id)
    }

    fn digest(&mut self, digest: &[u32; 8]) -> Result<u64> {
        self.sink.object(Table::Digests, &digest.map(u64::from))
    }

    fn digests(&mut self, digests: &[[u32; 8]]) -> Result<u64> {
        let ids = digests
            .iter()
            .map(|digest| self.digest(digest))
            .collect::<Result<Vec<_>>>()?;
        self.sink.list(&ids)
    }

    fn store<T>(
        &mut self,
        kind: Kind,
        store: &Store<T>,
        record: impl Fn(&mut Self, &T) -> Result<Vec<u64>>,
    ) -> Result<dag::Store> {
        let (mut out, order) = layout(store)?;
        // References within a store decrease, so each one is already bound.
        for (local, at) in order {
            let record = record(self, &store.rows[at].node)?;
            out.objects[at] = self.bind(kind, local, record)?;
        }
        Ok(out)
    }

    fn level(&mut self, level: &Level) -> Result<Vec<u64>> {
        let get = |id| self.ids.get(Kind::Level, id);
        let (tag, a, b) = match level.node {
            LevelNode::Zero => (LevelTag::Zero, 0, 0),
            LevelNode::Succ { level } => (LevelTag::Succ, get(level)?, 0),
            LevelNode::Max { left, right } => (LevelTag::Max, get(left)?, get(right)?),
            LevelNode::Imax { left, right } => (LevelTag::Imax, get(left)?, get(right)?),
            LevelNode::Param { index } => (LevelTag::Param, index, 0),
        };
        Ok(vec![tag.code(), a, b, level.lpb])
    }

    fn array(&self, node: &ArrayNode, array: Kind, entry: Kind) -> Result<[u64; 2]> {
        Ok(match *node {
            ArrayNode::Nil => [0, 0],
            ArrayNode::Snoc { prefix, entry: e } => {
                [some(self.ids.get(array, prefix)?), self.ids.get(entry, e)?]
            }
        })
    }

    fn level_array(&mut self, array: &LevelArray) -> Result<Vec<u64>> {
        let [prefix, entry] = self.array(&array.node, Kind::LevelArray, Kind::Level)?;
        Ok(vec![prefix, entry, array.len, array.lpb])
    }

    fn expression_array(&mut self, array: &ExpressionArray) -> Result<Vec<u64>> {
        let [prefix, entry] = self.array(&array.node, Kind::ExpressionArray, Kind::Expression)?;
        Ok(vec![prefix, entry, array.len, array.lbr, array.fvb])
    }

    fn expression(&mut self, expression: &Expression) -> Result<Vec<u64>> {
        use ExpressionTag as T;
        let get = |id| self.ids.get(Kind::Expression, id);
        let slot = |id| self.ids.get(Kind::Slot, id);
        let (tag, [a, b, c]) = match &expression.node {
            ExprNode::Bvar { index } => (T::Bvar, [*index, 0, 0]),
            ExprNode::Fvar { level, ty } => (T::Fvar, [*level, get(*ty)?, 0]),
            ExprNode::Sort { level } => (T::Sort, [self.ids.get(Kind::Level, *level)?, 0, 0]),
            ExprNode::Const { slot: s, levels } => {
                let levels = self.ids.get(Kind::LevelArray, *levels)?;
                (T::Const, [slot(*s)?, levels, 0])
            }
            ExprNode::App { function, argument } => (T::App, [get(*function)?, get(*argument)?, 0]),
            ExprNode::Lam { domain, body } => (T::Lam, [get(*domain)?, get(*body)?, 0]),
            ExprNode::Pi { domain, body } => (T::Pi, [get(*domain)?, get(*body)?, 0]),
            ExprNode::Let { ty, value, body } => (T::Let, [get(*ty)?, get(*value)?, get(*body)?]),
            ExprNode::Proj {
                structure,
                index,
                target,
            } => (T::Proj, [slot(*structure)?, *index, get(*target)?]),
            ExprNode::Nat { digits } => {
                let bytes: Vec<_> = digits.iter().flat_map(|d| d.to_le_bytes()).collect();
                (T::Nat, [self.sink.text(&bytes)?, 0, 0])
            }
            ExprNode::Str { value } => (T::Str, [self.sink.text(value.as_bytes())?, 0, 0]),
        };
        Ok(vec![
            tag.code(),
            a,
            b,
            c,
            expression.lbr,
            expression.fvb,
            expression.lpb,
            self.ids.get(Kind::AxiomSet, expression.ax)?,
        ])
    }

    fn opening(&mut self, symbol: u64, slot: &Slot) -> Result<u64> {
        let kind = SLOT_KINDS
            .iter()
            .position(|kind| *kind == slot.kind)
            .context("unknown slot kind")?;
        let mut components = Vec::new();
        for part in &slot.name_components {
            let (tag, text) = match part {
                NameComponent::Str(text) => (0, text),
                NameComponent::Num(text) => (1, text),
            };
            components.extend([tag, self.sink.text(text.as_bytes())?]);
        }
        let (role, rank) = match slot.role {
            SlotRole::Imported => (0, 0),
            SlotRole::Admitted { rank } => (1, rank),
            SlotRole::Private { rank } => (2, rank),
        };
        let value = match slot.value {
            Some(value) => some(self.ids.get(Kind::Expression, value)?),
            None => 0,
        };
        let record = [
            symbol,
            kind as u64,
            slot.u,
            self.ids.get(Kind::Expression, slot.ty)?,
            value,
            self.digest(&slot.name)?,
            self.sink.list(&components)?,
            self.ids.get(Kind::AxiomSet, slot.ax)?,
            role,
            rank,
        ];
        self.sink.object(Table::Openings, &record)
    }

    fn import(&mut self, import: &Import) -> Result<u64> {
        let mut fields = Vec::new();
        for (name, value) in &import.info_fields {
            let name = self.sink.text(name.as_bytes())?;
            let (kind, value) = match value {
                Field::Integer(n) => (Kind::Natural, *n),
                Field::Digest(d) => (Kind::Digest, self.digest(d)?),
                Field::Digests(ds) => (Kind::Digests, self.digests(ds)?),
            };
            fields.extend([name, kind.code(), value]);
        }
        let record = [
            self.ids.get(Kind::Slot, import.slot)?,
            self.digest(&import.address)?,
            self.digest(&import.info)?,
            self.digest(&import.axioms)?,
            self.sink.list(&fields)?,
            self.digests(&import.recursor_rules)?,
            import.bind_type.into(),
            import.bind_value.into(),
        ];
        self.sink.object(Table::Imports, &record)
    }

    fn row(
        &mut self,
        shapes: &mut Shapes,
        row: &RuleInstance,
        record: &mut Vec<u64>,
    ) -> Result<u64> {
        let shape = shapes.get(row)?;
        record.clear();
        record.push(row.rank.map_or(0, some));
        for (value, (name, kind, _)) in row.fields.values().zip(&shape.fields) {
            record.push(match (kind, value) {
                (Kind::Digest, Field::Digest(d)) => self.digest(d)?,
                (Kind::Digests, Field::Digests(ds)) => self.digests(ds)?,
                (Kind::Natural | Kind::PremiseRank | Kind::AdmissionRank, Field::Integer(n)) => *n,
                (_, Field::Integer(id)) => self.ids.get(*kind, *id)?,
                _ => bail!("wrong type for field {name} of {}", row.rule),
            });
        }
        self.sink.row(shape, record)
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

/// Encode the certificate of one complete admission unit, with the premises
/// that its replay used.
pub(super) fn encode<S: Sink>(
    unit: usize,
    cert: Certificate,
    observed: Vec<RowDependencies>,
    shapes: &mut Shapes,
    sink: &mut S,
) -> Result<Term> {
    ensure!(
        cert.boundary.is_none(),
        "a unit cannot have a mixed boundary"
    );
    ensure!(observed.len() == cert.rules.len(), "wrong premise count");
    let mut e = Encoder {
        ids: Ids::default(),
        sink,
        copies: FxHashMap::default(),
    };
    let mut axiom_sets = dag::Store {
        providers: 1,
        ..Default::default()
    };
    for set in &cert.stores.axiom_sets {
        let opening = match &set.addresses {
            Some(addresses) => some(e.digests(addresses)?),
            None => 0,
        };
        let record = vec![e.digest(&set.digest)?, opening];
        push_run(&mut axiom_sets, set.id, 0);
        axiom_sets
            .objects
            .push(e.bind(Kind::AxiomSet, set.id, record)?);
    }
    // Name every slot before the expressions that its opening refers to.
    let (mut slots, order) = layout(&cert.slots)?;
    let mut private = 0;
    let mut admitted = Vec::new();
    for &(local, at) in &order {
        let slot = &cert.slots.rows[at].node;
        let record = if slot.role.is_private() {
            private += 1;
            vec![1, unit as u64, private - 1]
        } else {
            vec![0, e.digest(&slot.name)?, 0]
        };
        let symbol = e.bind(Kind::Slot, local, record)?;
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
        let symbol = e.ids.get(Kind::Slot, local)?;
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
    let mut record = Vec::new();
    let rows = cert
        .rules
        .iter()
        .map(|row| e.row(shapes, row, &mut record))
        .collect::<Result<_>>()?;
    let premises = observed
        .into_iter()
        .map(|row| premises(&e.ids, row))
        .collect::<Result<Vec<_>>>()?;
    // In the order of `StoreKind`.
    let stores: [dag::Store; StoreKind::ALL.len()] = [
        axiom_sets,
        levels,
        level_arrays,
        expressions,
        expression_arrays,
        slots,
    ];
    Ok(Term {
        stores,
        rows,
        premises: Premises::new(premises),
        imports,
        exports,
        admitted,
    })
}

fn premises(ids: &Ids, row: RowDependencies) -> Result<Vec<Premise>> {
    ensure!(
        row.assumptions.is_empty(),
        "a unit cannot assume a judgment"
    );
    let ranked = |premise: usize| -> Result<_> { Ok(dag::Slot::Ranked(premise.try_into()?)) };
    let mut out = Vec::with_capacity(row.premises.len() + row.imports.len());
    for (premise, slot) in row.imports {
        out.push(Premise {
            slot: ranked(premise)?,
            provider: Provider::Import {
                slot,
                symbol: ids.get(Kind::Slot, slot)?,
            },
        });
    }
    for edge in row.premises {
        out.push(Premise {
            slot: edge.premise.map_or(Ok(dag::Slot::Structural), ranked)?,
            provider: Provider::Row(edge.provider),
        });
    }
    // Stable, so structural premises keep their order.
    out.sort_by_key(|premise| premise.slot);
    Ok(out)
}
