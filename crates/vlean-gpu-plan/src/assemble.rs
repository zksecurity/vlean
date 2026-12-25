//! Lower consecutive registry units to one kernel certificate.
//!
//! The registry stores one derivation per unit and names every row and object by an ID that is
//! shared across its partition. A row that an earlier unit already proved is kept once. The
//! result is untrusted: the planner replays it before use.
use eyre::{ensure, OptionExt, Result, WrapErr};
use rustc_hash::FxHashMap;
use std::{fmt, ops::Range, sync::mpsc::sync_channel, thread};
use vlean_cert::{
    schema::{catalog, premise_rank_key, FieldType},
    width::INTEGER_LIMIT,
    ArrayNode, Certificate, ExprNode, Field, Id, Import, LevelNode, Row, RuleInstance, Slot,
    SlotRole, Store, Stores,
};
use vlean_record::{
    registry::{Derivation, Objects, Provider, Slot as Premise},
    Registry,
};

/// Encoded bytes that one unit may read.
const UNIT_LIMIT: u64 = 4 << 30;
/// Units decoded ahead of the assembly.
const AHEAD: usize = 8;

/// The selection cannot be one certificate, whatever the memory. Fewer units can be.
#[derive(Debug)]
pub struct Oversize;
impl fmt::Display for Oversize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "admission ranks exceed {INTEGER_LIMIT}")
    }
}
impl std::error::Error for Oversize {}

fn empty<T>() -> Store<T> {
    Store {
        providers: 1,
        rows: Vec::new(),
    }
}

/// The dense certificate ID of each partition object of one kind.
type Ids = FxHashMap<u64, Id>;

fn assign(ids: &mut Ids, object: u64) -> Id {
    let next = ids.len() as Id;
    *ids.entry(object).or_insert(next)
}

fn get(ids: &[Id], local: Id) -> Result<Id> {
    ids.get(local as usize)
        .copied()
        .ok_or_eyre("unknown local operand")
}

fn shift(rank: u64, base: u64) -> Result<u64> {
    rank.checked_add(base)
        .filter(|&rank| rank < u64::from(INTEGER_LIMIT))
        .ok_or_else(|| Oversize.into())
}

/// Append the rows of a store that are new. Recorded stores are dense and list children first,
/// so the merged store does too.
fn merge<T>(
    out: &mut Store<T>,
    input: Store<T>,
    objects: &[u64],
    ids: &mut Ids,
    mut translate: impl FnMut(&mut T, &[Id]) -> Result<()>,
) -> Result<Vec<Id>> {
    ensure!(input.rows.len() == objects.len(), "wrong store length");
    let mut local = Vec::with_capacity(objects.len());
    for (mut row, &object) in input.rows.into_iter().zip(objects) {
        ensure!(
            row.id(input.providers) == Some(local.len() as Id),
            "expected a dense recorded store"
        );
        let id = assign(ids, object);
        if id as usize == out.rows.len() {
            translate(&mut row.node, &local)?;
            out.rows.push(Row {
                seq: id,
                tag: 0,
                node: row.node,
            });
        }
        local.push(id);
    }
    Ok(local)
}

fn array(node: &mut ArrayNode, previous: &[Id], entries: &[Id]) -> Result<()> {
    if let ArrayNode::Snoc { prefix, entry } = node {
        *prefix = get(previous, *prefix)?;
        *entry = get(entries, *entry)?;
    }
    Ok(())
}

/// Certificate IDs of one unit's objects.
struct Local {
    levels: Vec<Id>,
    level_arrays: Vec<Id>,
    expressions: Vec<Id>,
    expression_arrays: Vec<Id>,
    slots: Vec<Id>,
    sets: Vec<Id>,
}

impl Local {
    fn translate(&self, row: &mut RuleInstance, base: u64) -> Result<()> {
        let schema = catalog()
            .rule(&row.rule)
            .ok_or_eyre("unknown registry rule")?;
        for name in schema.fields.keys() {
            let ty = schema.operand_type(name, &row.fields);
            let Some(Field::Integer(value)) = row.fields.get_mut(name) else {
                continue;
            };
            let ids = match ty {
                Some(FieldType::Expression) => &self.expressions,
                Some(FieldType::ExpressionArray) => &self.expression_arrays,
                Some(FieldType::Level) => &self.levels,
                Some(FieldType::LevelArray) => &self.level_arrays,
                Some(FieldType::Slot) => &self.slots,
                Some(FieldType::AxiomSet) => &self.sets,
                Some(FieldType::Natural) if schema.is_admission_rank(name) => {
                    *value = shift(*value, base)?;
                    continue;
                }
                _ => continue,
            };
            *value = get(ids, *value)?;
        }
        Ok(())
    }
}

struct Assembler {
    out: Certificate,
    levels: Ids,
    level_arrays: Ids,
    expressions: Ids,
    expression_arrays: Ids,
    slots: Ids,
    sets: Ids,
    /// The rank of each derivation already in the certificate.
    nodes: FxHashMap<u64, Option<u64>>,
    imports: FxHashMap<Id, Import>,
    /// The highest rank so far. The next unit is admitted above it.
    base: u64,
}

impl Assembler {
    fn new() -> Self {
        Self {
            out: Certificate {
                stores: Stores {
                    levels: empty(),
                    level_arrays: empty(),
                    expressions: empty(),
                    expression_arrays: empty(),
                    axiom_sets: Vec::new(),
                },
                slots: empty(),
                imports: Vec::new(),
                exports: Vec::new(),
                rules: Vec::new(),
                boundary: None,
            },
            levels: Ids::default(),
            level_arrays: Ids::default(),
            expressions: Ids::default(),
            expression_arrays: Ids::default(),
            slots: Ids::default(),
            sets: Ids::default(),
            nodes: FxHashMap::default(),
            imports: FxHashMap::default(),
            base: 0,
        }
    }

    fn stores(&mut self, input: Stores, objects: Objects) -> Result<Local> {
        let out = &mut self.out.stores;
        let slots: Vec<_> = objects
            .symbols
            .iter()
            .map(|&symbol| assign(&mut self.slots, symbol))
            .collect();
        ensure!(
            input.axiom_sets.len() == objects.axiom_sets.len(),
            "wrong axiom set count"
        );
        let mut sets = Vec::with_capacity(input.axiom_sets.len());
        for (mut set, object) in input.axiom_sets.into_iter().zip(objects.axiom_sets) {
            ensure!(set.id as usize == sets.len(), "expected dense axiom sets");
            set.id = assign(&mut self.sets, object);
            sets.push(set.id);
            if set.id as usize == out.axiom_sets.len() {
                out.axiom_sets.push(set);
            }
        }
        let levels = merge(
            &mut out.levels,
            input.levels,
            &objects.levels,
            &mut self.levels,
            |level, previous| {
                match &mut level.node {
                    LevelNode::Succ { level } => *level = get(previous, *level)?,
                    LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                        *left = get(previous, *left)?;
                        *right = get(previous, *right)?;
                    }
                    _ => {}
                }
                Ok(())
            },
        )?;
        let level_arrays = merge(
            &mut out.level_arrays,
            input.level_arrays,
            &objects.level_arrays,
            &mut self.level_arrays,
            |a, previous| array(&mut a.node, previous, &levels),
        )?;
        let expressions = merge(
            &mut out.expressions,
            input.expressions,
            &objects.expressions,
            &mut self.expressions,
            |expression, previous| {
                expression.ax = get(&sets, expression.ax)?;
                match &mut expression.node {
                    ExprNode::Fvar { ty, .. } => *ty = get(previous, *ty)?,
                    ExprNode::Sort { level } => *level = get(&levels, *level)?,
                    ExprNode::Const { slot, levels } => {
                        *slot = get(&slots, *slot)?;
                        *levels = get(&level_arrays, *levels)?;
                    }
                    ExprNode::App {
                        function: a,
                        argument: b,
                    }
                    | ExprNode::Pi { domain: a, body: b }
                    | ExprNode::Lam { domain: a, body: b } => {
                        *a = get(previous, *a)?;
                        *b = get(previous, *b)?;
                    }
                    ExprNode::Let { ty, value, body } => {
                        *ty = get(previous, *ty)?;
                        *value = get(previous, *value)?;
                        *body = get(previous, *body)?;
                    }
                    ExprNode::Proj {
                        structure, target, ..
                    } => {
                        *structure = get(&slots, *structure)?;
                        *target = get(previous, *target)?;
                    }
                    _ => {}
                }
                Ok(())
            },
        )?;
        let expression_arrays = merge(
            &mut out.expression_arrays,
            input.expression_arrays,
            &objects.expression_arrays,
            &mut self.expression_arrays,
            |a, previous| array(&mut a.node, previous, &expressions),
        )?;
        Ok(Local {
            levels,
            level_arrays,
            expressions,
            expression_arrays,
            slots,
            sets,
        })
    }

    /// Add a unit's slots. A declaration that an earlier unit of the batch admitted is not
    /// imported again, and several openings of one import are combined.
    fn boundary(
        &mut self,
        local: &Local,
        slots: Store<Slot>,
        imports: Vec<Import>,
        exports: Vec<Id>,
    ) -> Result<()> {
        ensure!(
            slots.rows.len() == local.slots.len(),
            "wrong declaration slot count"
        );
        let rows = &mut self.out.slots.rows;
        for (i, row) in slots.rows.into_iter().enumerate() {
            ensure!(
                row.id(slots.providers) == Some(i as Id),
                "expected dense recorded slots"
            );
            let id = local.slots[i];
            let mut slot = row.node;
            slot.ty = get(&local.expressions, slot.ty)?;
            slot.value = slot
                .value
                .map(|value| get(&local.expressions, value))
                .transpose()?;
            slot.ax = get(&local.sets, slot.ax)?;
            if let SlotRole::Admitted { rank } | SlotRole::Private { rank } = &mut slot.role {
                *rank = shift(*rank, self.base)?;
            }
            if id as usize == rows.len() {
                rows.push(Row {
                    seq: id,
                    tag: 0,
                    node: slot,
                });
                continue;
            }
            let prior = &mut rows
                .get_mut(id as usize)
                .ok_or_eyre("missing earlier slot")?
                .node;
            ensure!(
                slot.role == SlotRole::Imported
                    && prior.name == slot.name
                    && prior.ty == slot.ty
                    && prior.u == slot.u
                    && prior.kind == slot.kind
                    && prior.ax == slot.ax,
                "incompatible declaration openings"
            );
            if let Some(value) = slot.value {
                ensure!(
                    *prior.value.get_or_insert(value) == value,
                    "inconsistent value openings"
                );
            }
        }
        for mut import in imports {
            import.slot = get(&local.slots, import.slot)?;
            let slot = rows
                .get(import.slot as usize)
                .ok_or_eyre("unknown import slot")?;
            if slot.node.role != SlotRole::Imported {
                continue;
            }
            if let Some(prior) = self.imports.get_mut(&import.slot) {
                ensure!(
                    prior.address == import.address
                        && prior.info == import.info
                        && prior.axioms == import.axioms
                        && prior.info_fields == import.info_fields
                        && prior.recursor_rules == import.recursor_rules,
                    "inconsistent declaration imports"
                );
                prior.bind_type |= import.bind_type;
                prior.bind_value |= import.bind_value;
            } else {
                self.imports.insert(import.slot, import);
            }
        }
        for export in exports {
            self.out.exports.push(get(&local.slots, export)?);
        }
        Ok(())
    }

    fn append(&mut self, unit: Derivation) -> Result<()> {
        let certificate = unit.certificate;
        ensure!(
            certificate.boundary.is_none(),
            "unexpected judgment boundary in a recorded unit"
        );
        let count = certificate.rules.len();
        ensure!(
            unit.nodes.len() == count && unit.premises.len() == count,
            "wrong derivation length"
        );
        let local = self.stores(certificate.stores, unit.objects)?;
        self.boundary(
            &local,
            certificate.slots,
            certificate.imports,
            certificate.exports,
        )?;

        // Every unit gets its own rank interval. A repeated derivation keeps the rank of its
        // first occurrence, which is lower.
        let mut end = self.base;
        let mut rows = Vec::with_capacity(count);
        for (row, node) in certificate.rules.iter().zip(unit.nodes) {
            let rank = row.rank.map(|rank| shift(rank, self.base)).transpose()?;
            end = end.max(rank.unwrap_or(0));
            // A structural row that names its admission interval belongs to that interval.
            if row.fields.contains_key("first") {
                rows.push((rank, true));
            } else if let Some(&prior) = self.nodes.get(&node) {
                rows.push((prior, false));
            } else {
                self.nodes.insert(node, rank);
                rows.push((rank, true));
            }
        }
        for (i, mut row) in certificate.rules.into_iter().enumerate() {
            let (rank, new) = rows[i];
            if !new {
                continue;
            }
            local.translate(&mut row, self.base)?;
            row.rank = rank;
            for premise in unit.premises.row(i) {
                let Premise::Ranked(position) = premise.slot else {
                    continue;
                };
                let rank = match premise.provider {
                    Provider::Row(provider) => rows
                        .get(provider)
                        .and_then(|&(rank, _)| rank)
                        .ok_or_eyre("missing ranked provider")?,
                    Provider::Import { slot, .. } => self
                        .out
                        .slots
                        .rows
                        .get(get(&local.slots, slot)? as usize)
                        .ok_or_eyre("unknown premise slot")?
                        .node
                        .role
                        .admission_rank()
                        .unwrap_or(0),
                };
                *row.fields
                    .get_mut(premise_rank_key(position as usize).as_ref())
                    .ok_or_eyre("missing premise rank")? = Field::Integer(rank);
            }
            self.out.rules.push(row);
        }
        self.base = end;
        Ok(())
    }

    fn finish(mut self) -> Certificate {
        self.out.imports = self.imports.into_values().collect();
        self.out.imports.sort_by_key(|import| import.slot);
        self.out
    }
}

/// One certificate for `units`, which must lie in one partition of the registry.
pub fn assemble(registry: &mut Registry, units: Range<usize>) -> Result<Certificate> {
    ensure!(!units.is_empty(), "empty unit range");
    ensure!(
        registry.same_partition(&[units.start, units.end - 1]),
        "units from different registry partitions"
    );
    thread::scope(|scope| {
        let (send, receive) = sync_channel(AHEAD);
        thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, move || {
                for i in units {
                    // The assembly stops receiving after an error.
                    if send.send((i, registry.read(i, UNIT_LIMIT))).is_err() {
                        break;
                    }
                }
            })
            .wrap_err("start the registry reader")?;
        let mut assembler = Assembler::new();
        for (i, unit) in receive {
            unit.and_then(|unit| assembler.append(unit))
                .wrap_err_with(|| format!("lower registry unit {i}"))?;
        }
        Ok(assembler.finish())
    })
}
