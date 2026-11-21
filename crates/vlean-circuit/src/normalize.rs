//! Repack certificate stores into the fixed provider counts used by K.

use eyre::{ensure, eyre, Result};
use p3_field::PrimeField32;
use rustc_hash::FxHashMap;
use vlean_cert::{
    schema::{catalog, FieldType},
    ArrayNode, Certificate, ExprNode, Field, Id, LevelNode, Row, Store,
};
use vlean_hash::F;

pub(crate) fn expr_kind(node: &ExprNode) -> u32 {
    use crate::store::*;
    match node {
        ExprNode::Bvar { .. } => BVAR,
        ExprNode::Fvar { .. } => FVAR,
        ExprNode::Sort { .. } => SORT,
        ExprNode::Const { .. } => CONST,
        ExprNode::App { .. } => APP,
        ExprNode::Lam { .. } => LAM,
        ExprNode::Pi { .. } => PI,
        ExprNode::Let { .. } => LET,
        ExprNode::Proj { .. } => PROJ,
        ExprNode::Nat { .. } => NAT,
        ExprNode::Str { .. } => STR,
    }
}

fn arity(node: &ExprNode) -> u32 {
    match node {
        ExprNode::Bvar { .. } => 0,
        ExprNode::Sort { .. } | ExprNode::Nat { .. } | ExprNode::Str { .. } => 1,
        ExprNode::Let { .. } | ExprNode::Proj { .. } => 3,
        _ => 2,
    }
}

pub(crate) fn level_kind(node: &LevelNode) -> u32 {
    use crate::store::*;
    match node {
        LevelNode::Zero => ZERO,
        LevelNode::Param { .. } => PARAM,
        LevelNode::Succ { .. } => SUCC,
        LevelNode::Max { .. } => MAX,
        LevelNode::Imax { .. } => IMAX,
    }
}

pub(crate) fn slot_kind(kind: &vlean_cert::SlotKind) -> u32 {
    use crate::store::*;
    use vlean_cert::SlotKind::*;
    match kind {
        Axiom => AXIOM,
        Definition => DEF,
        Theorem => THM,
        Opaque => OPAQUE,
        Inductive => IND,
        Constructor => CTOR,
        Recursor => REC,
        Quot => QUOT,
        QuotMk => QUOT + 1,
        QuotLift => QUOT + 2,
        QuotInd => QUOT + 3,
    }
}

type IdMap = FxHashMap<Id, Id>;

fn pack<T>(store: &mut Store<T>, providers: u32, tag: impl Fn(&T) -> u32) -> Result<IdMap> {
    ensure!(store.providers > 0, "zero provider count");
    let mut seqs = FxHashMap::default();
    let mut rows = Vec::with_capacity(store.rows.len());
    for row in std::mem::take(&mut store.rows) {
        let id = row
            .id(store.providers)
            .ok_or_else(|| eyre!("invalid certificate row identifier"))?;
        ensure!(
            seqs.insert(row.tag, row.seq)
                .is_none_or(|seq| seq < row.seq),
            "sequence does not increase within provider"
        );
        rows.push((id, row.node));
    }
    rows.sort_unstable_by_key(|(id, _)| *id);
    let mut map = IdMap::default();
    store.providers = providers;
    for (i, (old, node)) in rows.into_iter().enumerate() {
        let row = Row {
            seq: i as u64,
            tag: tag(&node),
            node,
        };
        let new = row.id(providers).expect("internal provider layout");
        ensure!(
            new < u64::from(crate::INTEGER_LIMIT),
            "store exceeds circuit identifier width"
        );
        store.rows.push(row);
        map.insert(old, new);
    }
    Ok(map)
}

fn id(map: &IdMap, old: Id) -> Result<Id> {
    map.get(&old)
        .copied()
        .ok_or_else(|| eyre!("missing certificate store id {old}"))
}

pub(crate) fn digest(d: vlean_cert::Digest) -> Result<vlean_hash::Digest> {
    ensure!(
        d.iter().all(|&limb| limb < F::ORDER_U32),
        "noncanonical digest limb"
    );
    Ok(vlean_hash::from_u32s(d))
}

pub(crate) fn certificate(mut cert: Certificate) -> Result<Certificate> {
    let ex = pack(&mut cert.stores.expressions, 4, |e| arity(&e.node))?;
    let lv = pack(&mut cert.stores.levels, 1, |_| 0)?;
    let ea = pack(&mut cert.stores.expression_arrays, 1, |_| 0)?;
    let la = pack(&mut cert.stores.level_arrays, 1, |_| 0)?;
    let sl = pack(&mut cert.slots, 1, |_| 0)?;
    let mut ax = IdMap::default();
    cert.stores.axiom_sets.sort_unstable_by_key(|s| s.id);
    for (index, set) in cert.stores.axiom_sets.iter_mut().enumerate() {
        let new = (index + 1) as u64; // The circuit reserves its own empty set at 0.
        ensure!(ax.insert(set.id, new).is_none(), "duplicate axiom-set id");
        set.id = new;
    }
    for row in &mut cert.stores.expressions.rows {
        let e = &mut row.node;
        use ExprNode::*;
        e.node = match e.node {
            Bvar { .. } => e.node.clone(),
            Fvar { level, ty } => Fvar {
                level,
                ty: id(&ex, ty)?,
            },
            Sort { level } => Sort {
                level: id(&lv, level)?,
            },
            Const { slot, levels } => Const {
                slot: id(&sl, slot)?,
                levels: id(&la, levels)?,
            },
            App { function, argument } => App {
                function: id(&ex, function)?,
                argument: id(&ex, argument)?,
            },
            Lam { domain, body } => Lam {
                domain: id(&ex, domain)?,
                body: id(&ex, body)?,
            },
            Pi { domain, body } => Pi {
                domain: id(&ex, domain)?,
                body: id(&ex, body)?,
            },
            Let { ty, value, body } => Let {
                ty: id(&ex, ty)?,
                value: id(&ex, value)?,
                body: id(&ex, body)?,
            },
            Proj {
                structure,
                index,
                target,
            } => Proj {
                structure: id(&sl, structure)?,
                index,
                target: id(&ex, target)?,
            },
            Nat { .. } | Str { .. } => e.node.clone(),
        };
        e.ax = id(&ax, e.ax)?;
    }
    for row in &mut cert.stores.levels.rows {
        use LevelNode::*;
        row.node.node = match row.node.node {
            Zero | Param { .. } => row.node.node.clone(),
            Succ { level } => Succ {
                level: id(&lv, level)?,
            },
            Max { left, right } => Max {
                left: id(&lv, left)?,
                right: id(&lv, right)?,
            },
            Imax { left, right } => Imax {
                left: id(&lv, left)?,
                right: id(&lv, right)?,
            },
        };
    }
    for row in &mut cert.stores.expression_arrays.rows {
        if let ArrayNode::Snoc { prefix, entry } = &mut row.node.node {
            *prefix = id(&ea, *prefix)?;
            *entry = id(&ex, *entry)?;
        }
    }
    for row in &mut cert.stores.level_arrays.rows {
        if let ArrayNode::Snoc { prefix, entry } = &mut row.node.node {
            *prefix = id(&la, *prefix)?;
            *entry = id(&lv, *entry)?;
        }
    }
    for row in &mut cert.slots.rows {
        row.node.ty = id(&ex, row.node.ty)?;
        row.node.value = row.node.value.map(|v| id(&ex, v)).transpose()?;
        row.node.ax = id(&ax, row.node.ax)?;
    }
    for import in &mut cert.imports {
        import.slot = id(&sl, import.slot)?;
        catalog()
            .validate_import_shape(&cert.slots.rows[import.slot as usize].node.kind, import)?;
    }
    for export in &mut cert.exports {
        *export = id(&sl, *export)?;
    }
    if let Some(boundary) = &mut cert.boundary {
        let remap = |j: &mut vlean_cert::Judgment| -> Result<()> {
            let m = if j.kind == vlean_cert::JudgmentKind::LvlLeq {
                &lv
            } else {
                &ex
            };
            j.left = id(m, j.left)?;
            j.right = id(m, j.right)?;
            Ok(())
        };
        for item in &mut boundary.imports {
            match item {
                vlean_cert::ImportEntry::Declaration(i) => {
                    i.slot = id(&sl, i.slot)?;
                    catalog()
                        .validate_import_shape(&cert.slots.rows[i.slot as usize].node.kind, i)?;
                }
                vlean_cert::ImportEntry::Judgment { opening, .. } => remap(opening)?,
            }
        }
        for item in &mut boundary.exports {
            match item {
                vlean_cert::ExportEntry::Declaration(slot) => *slot = id(&sl, *slot)?,
                vlean_cert::ExportEntry::Judgment { opening, .. } => remap(opening)?,
            }
        }
    }
    for rule in &mut cert.rules {
        catalog().validate_rule_shape(rule)?;
        let schema = catalog().rule(&rule.rule).expect("validated schema");
        for (name, ty) in &schema.fields {
            let map = match ty {
                FieldType::Expression => &ex,
                FieldType::Level => &lv,
                FieldType::ExpressionArray => &ea,
                FieldType::LevelArray => &la,
                FieldType::Slot => &sl,
                FieldType::AxiomSet => &ax,
                FieldType::Natural | FieldType::Digest | FieldType::Digests => continue,
            };
            let Field::Integer(value) = rule.fields.get_mut(name).expect("validated field") else {
                unreachable!()
            };
            *value = id(map, *value)?;
        }
    }
    Ok(cert)
}
