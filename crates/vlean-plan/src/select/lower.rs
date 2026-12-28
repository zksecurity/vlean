//! Lower a selection of complete registry units into a single K certificate.
//! The planner owns the numbering, rank intervals and import boundary. It
//! must still replay the result and check the requested exports and budgets.
use super::{packing::TERM_LIMIT, BudgetLimit};
use eyre::{ensure, OptionExt, Result, WrapErr};
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use vlean_cert::{
    schema::{catalog, premise_rank_key, FieldType},
    ArrayNode, Certificate, ExprNode, Field, Id, Import, LevelNode, Row, RuleInstance, SlotRole,
    Store, Stores,
};
use vlean_record::registry::{Derivation, Objects, Provider, Slot as Input};
use vlean_record::Registry;

fn empty<T>() -> Store<T> {
    Store {
        providers: 1,
        rows: Vec::new(),
    }
}

#[derive(Default)]
struct Index {
    // One dense K namespace per object kind. An ID is meaningful only in
    // the table for its kind.
    levels: HashMap<u64, Id>,
    level_arrays: HashMap<u64, Id>,
    expressions: HashMap<u64, Id>,
    expression_arrays: HashMap<u64, Id>,
    slots: HashMap<u64, Id>,
    sets: HashMap<u64, Id>,
    nodes: HashMap<u64, Option<u64>>,
    imports: HashMap<Id, Import>,
    base: u64,
}

fn assign(table: &mut HashMap<u64, Id>, global: u64) -> Id {
    let next = table.len() as Id;
    *table.entry(global).or_insert(next)
}

fn get(table: &[Id], local: Id) -> Result<Id> {
    table
        .get(usize::try_from(local)?)
        .copied()
        .ok_or_eyre("unknown local operand")
}

// Recorder stores use dense IDs in child-first order. Reading in that order
// also preserves the strict child-before-parent checks after coalescing.
fn merge<T>(
    out: &mut Store<T>,
    input: Store<T>,
    globals: &[u64],
    index: &mut HashMap<u64, Id>,
    mut visit: impl FnMut(&mut T, &[Id]) -> Result<()>,
) -> Result<Vec<Id>> {
    ensure!(
        input.rows.len() == globals.len(),
        "wrong store projection length"
    );
    let mut ids = Vec::with_capacity(globals.len());
    for (mut row, &global) in input.rows.into_iter().zip(globals) {
        ensure!(
            row.id(input.providers) == Some(ids.len() as Id),
            "expected dense recorded store"
        );
        let id = assign(index, global);
        if id == out.rows.len() as Id {
            visit(&mut row.node, &ids)?;
            out.rows.push(Row {
                seq: id,
                tag: 0,
                node: row.node,
            });
        }
        ids.push(id);
    }
    Ok(ids)
}

fn array(node: &mut ArrayNode, previous: &[Id], entries: &[Id]) -> Result<()> {
    if let ArrayNode::Snoc { prefix, entry } = node {
        *prefix = get(previous, *prefix)?;
        *entry = get(entries, *entry)?;
    }
    Ok(())
}

fn shift(rank: u64, base: u64) -> Result<u64> {
    rank.checked_add(base)
        .filter(|r| *r < u64::from(vlean_cert::width::INTEGER_LIMIT))
        .ok_or_eyre("admission rank overflow")
}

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
            let Some(Field::Integer(id)) = row.fields.get_mut(name) else {
                continue;
            };
            let table = match ty {
                Some(FieldType::Expression) => &self.expressions,
                Some(FieldType::ExpressionArray) => &self.expression_arrays,
                Some(FieldType::Level) => &self.levels,
                Some(FieldType::LevelArray) => &self.level_arrays,
                Some(FieldType::Slot) => &self.slots,
                Some(FieldType::AxiomSet) => &self.sets,
                Some(FieldType::Natural) => {
                    if schema.is_admission_rank(name) {
                        *id = shift(*id, base)?;
                    }
                    continue;
                }
                _ => continue,
            };
            *id = get(table, *id)?;
        }
        Ok(())
    }
}

impl Index {
    fn stores(&mut self, dest: &mut Stores, src: Stores, p: Objects) -> Result<Local> {
        let mut slots = Vec::with_capacity(p.symbols.len());
        for global in p.symbols {
            slots.push(assign(&mut self.slots, global));
        }
        ensure!(
            src.axiom_sets.len() == p.axiom_sets.len(),
            "wrong axiom set count"
        );
        let mut sets = Vec::with_capacity(src.axiom_sets.len());
        for (mut set, global) in src.axiom_sets.into_iter().zip(p.axiom_sets) {
            ensure!(set.id == sets.len() as Id, "expected dense axiom sets");
            set.id = assign(&mut self.sets, global);
            sets.push(set.id);
            if set.id == dest.axiom_sets.len() as Id {
                dest.axiom_sets.push(set);
            }
        }
        let levels = merge(
            &mut dest.levels,
            src.levels,
            &p.levels,
            &mut self.levels,
            |l, prev| {
                match &mut l.node {
                    LevelNode::Succ { level } => *level = get(prev, *level)?,
                    LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                        *left = get(prev, *left)?;
                        *right = get(prev, *right)?;
                    }
                    _ => {}
                }
                Ok(())
            },
        )?;
        let level_arrays = merge(
            &mut dest.level_arrays,
            src.level_arrays,
            &p.level_arrays,
            &mut self.level_arrays,
            |a, prev| array(&mut a.node, prev, &levels),
        )?;
        let expressions = merge(
            &mut dest.expressions,
            src.expressions,
            &p.expressions,
            &mut self.expressions,
            |e, prev| {
                e.ax = get(&sets, e.ax)?;
                match &mut e.node {
                    ExprNode::Fvar { ty, .. } => *ty = get(prev, *ty)?,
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
                        *a = get(prev, *a)?;
                        *b = get(prev, *b)?;
                    }
                    ExprNode::Let { ty, value, body } => {
                        *ty = get(prev, *ty)?;
                        *value = get(prev, *value)?;
                        *body = get(prev, *body)?;
                    }
                    ExprNode::Proj {
                        structure, target, ..
                    } => {
                        *structure = get(&slots, *structure)?;
                        *target = get(prev, *target)?;
                    }
                    _ => {}
                }
                Ok(())
            },
        )?;
        let expression_arrays = merge(
            &mut dest.expression_arrays,
            src.expression_arrays,
            &p.expression_arrays,
            &mut self.expression_arrays,
            |a, prev| array(&mut a.node, prev, &expressions),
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

    // A symbol can be imported with several compatible openings, or
    // admitted by an earlier unit in the same proof.
    fn boundary(
        &mut self,
        out: &mut Certificate,
        local: &Local,
        slots: Store<vlean_cert::Slot>,
        imports: Vec<Import>,
        exports: Vec<Id>,
    ) -> Result<()> {
        for (i, row) in slots.rows.into_iter().enumerate() {
            ensure!(
                row.id(slots.providers) == Some(i as Id),
                "expected dense recorded slots"
            );
            let id = local.slots[i];
            let mut slot = row.node;
            slot.ty = get(&local.expressions, slot.ty)?;
            slot.value = slot.value.map(|x| get(&local.expressions, x)).transpose()?;
            slot.ax = get(&local.sets, slot.ax)?;
            if let SlotRole::Admitted { rank } | SlotRole::Private { rank } = &mut slot.role {
                *rank = shift(*rank, self.base)?;
            }
            if id == out.slots.rows.len() as Id {
                out.slots.rows.push(Row {
                    seq: id,
                    tag: 0,
                    node: slot,
                });
            } else {
                let prior = &mut out
                    .slots
                    .rows
                    .get_mut(id as usize)
                    .ok_or_eyre("missing prior slot")?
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
                        prior.value.get_or_insert(value) == &value,
                        "inconsistent value opening"
                    );
                }
            }
        }
        for mut import in imports {
            import.slot = get(&local.slots, import.slot)?;
            if out
                .slots
                .rows
                .get(import.slot as usize)
                .ok_or_eyre("unknown import slot")?
                .node
                .role
                == SlotRole::Imported
            {
                if let Some(prev) = self.imports.get_mut(&import.slot) {
                    ensure!(
                        prev.address == import.address
                            && prev.info == import.info
                            && prev.axioms == import.axioms
                            && prev.info_fields == import.info_fields
                            && prev.recursor_rules == import.recursor_rules,
                        "inconsistent declaration import"
                    );
                    prev.bind_type |= import.bind_type;
                    prev.bind_value |= import.bind_value;
                } else {
                    self.imports.insert(import.slot, import);
                }
            }
        }
        for export in exports {
            out.exports.push(get(&local.slots, export)?);
        }
        Ok(())
    }

    fn append(&mut self, out: &mut Certificate, d: Derivation, limit: Option<usize>) -> Result<()> {
        let cert = d.certificate;
        let p = d.objects;
        ensure!(
            cert.boundary.is_none(),
            "unexpected cut in recorded admission"
        );
        ensure!(cert.slots.rows.len() == p.symbols.len(), "wrong slot count");
        let local = self.stores(&mut out.stores, cert.stores, p)?;
        self.boundary(out, &local, cert.slots, cert.imports, cert.exports)?;

        // Reserve disjoint admission intervals. A repeated node uses the
        // rank of its first provider, even if it is in an earlier interval.
        ensure!(
            cert.rules.len() == d.nodes.len() && d.premises.len() == d.nodes.len(),
            "wrong derivation length"
        );
        let mut ranks = Vec::with_capacity(d.nodes.len());
        let mut end = self.base;
        for row in &cert.rules {
            let rank = row.rank.map(|r| shift(r, self.base)).transpose()?;
            end = end.max(rank.unwrap_or(0));
            ranks.push(rank);
        }
        let mut keep = Vec::with_capacity(d.nodes.len());
        for (i, &node) in d.nodes.iter().enumerate() {
            // A structural row that names its admission interval (e.g.
            // np-view-all-nil) must be instantiated once per interval.
            if cert.rules[i].fields.contains_key("first") {
                keep.push(true);
                continue;
            }
            if let Some(&prior) = self.nodes.get(&node) {
                ranks[i] = prior;
                keep.push(false);
            } else {
                self.nodes.insert(node, ranks[i]);
                keep.push(true);
            }
        }
        for (i, mut row) in cert.rules.into_iter().enumerate() {
            if !keep[i] {
                continue;
            }
            if let Some(max) = limit {
                if out.rules.len() >= max {
                    return Err(BudgetLimit(format!("recording exceeds {max} rule rows")).into());
                }
            }
            local.translate(&mut row, self.base)?;
            row.rank = ranks[i];
            for edge in d.premises.row(i) {
                let Input::Ranked(k) = edge.slot else {
                    continue;
                };
                let rank = match edge.provider {
                    Provider::Row(provider) => ranks
                        .get(provider)
                        .copied()
                        .flatten()
                        .ok_or_eyre("missing ranked provider")?,
                    Provider::Import { slot, .. } => out
                        .slots
                        .rows
                        .get(get(&local.slots, slot)? as usize)
                        .ok_or_eyre("unknown premise slot")?
                        .node
                        .role
                        .admission_rank()
                        .unwrap_or(0),
                };
                let key = premise_rank_key(k as usize);
                *row.fields
                    .get_mut(key.as_ref())
                    .ok_or_eyre("missing premise rank")? = Field::Integer(rank);
            }
            out.rules.push(row);
        }
        self.base = end;
        Ok(())
    }
}

pub(super) fn assemble(
    registry: &mut Registry,
    indices: &[usize],
    limit: Option<usize>,
    progress: Option<&AtomicUsize>,
) -> Result<Certificate> {
    ensure!(!indices.is_empty(), "empty registry selection");
    ensure!(
        registry.same_partition(indices),
        "cannot assemble across recording partitions"
    );
    let mut index = Index::default();
    let mut out = Certificate {
        stores: Stores {
            levels: empty(),
            level_arrays: empty(),
            expressions: empty(),
            expression_arrays: empty(),
            axiom_sets: vec![],
        },
        slots: empty(),
        imports: vec![],
        exports: vec![],
        rules: vec![],
        boundary: None,
    };
    for &i in indices {
        // Decoding materializes the entire input unit before merging any
        // of its nodes. Respect the planner's live-row limit on that input
        // too. An oversized singleton can be retried under a larger lease.
        if let Some(max) = limit {
            let root = registry
                .roots()
                .get(i)
                .ok_or_eyre("unit outside registry")?;
            if root.rows > max as u64 {
                return Err(
                    BudgetLimit(format!("registry unit {i} exceeds {max} rule rows")).into(),
                );
            }
        }
        let unit = registry.read(i, TERM_LIMIT)?;
        index
            .append(&mut out, unit, limit)
            .wrap_err_with(|| format!("lowering registry unit {i}"))?;
        if let Some(progress) = progress {
            progress.store(out.rules.len(), Ordering::Relaxed);
        }
    }
    out.imports = index.imports.into_values().collect();
    out.imports.sort_by_key(|i| i.slot);
    Ok(out)
}
