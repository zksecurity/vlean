//! Repack certificate stores into the fixed provider counts used by K.

use eyre::{ensure, eyre, Result};
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use p3_field::PrimeField32;
use rustc_hash::FxHashMap;
use vlean_cert::{
    schema::{catalog, FieldType},
    ArrayNode, AxiomSet, Certificate, ExprNode, Expression, Field, Id, LevelNode, Row, Store,
};
use vlean_hash::F;

pub fn expr_kind(node: &ExprNode) -> u32 {
    use vlean_circuit::store::*;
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

pub fn level_kind(node: &LevelNode) -> u32 {
    use vlean_circuit::store::*;
    match node {
        LevelNode::Zero => ZERO,
        LevelNode::Param { .. } => PARAM,
        LevelNode::Succ { .. } => SUCC,
        LevelNode::Max { .. } => MAX,
        LevelNode::Imax { .. } => IMAX,
    }
}

pub fn slot_kind(kind: &vlean_cert::SlotKind) -> u32 {
    use vlean_cert::SlotKind::*;
    use vlean_circuit::store::*;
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

/// From the ids of a store to those of the packed store.
enum IdMap {
    /// The ids were `0..len`, and each grows by `shift`.
    Shifted {
        len: u64,
        shift: u64,
    },
    /// Id `i` was in row `i`, which now belongs to provider `tags[i]`.
    Tagged {
        providers: u32,
        tags: Vec<u8>,
    },
    Table(FxHashMap<Id, Id>),
}

impl IdMap {
    #[inline]
    fn get(&self, old: Id) -> Option<Id> {
        match self {
            Self::Shifted { len, shift } => (old < *len).then(|| old + shift),
            Self::Tagged { providers, tags } => {
                let tag = *tags.get(usize::try_from(old).ok()?)?;
                Some(old * u64::from(*providers) + u64::from(tag))
            }
            Self::Table(map) => map.get(&old).copied(),
        }
    }
}

fn check_width(new: Id) -> Result<()> {
    ensure!(
        new < u64::from(vlean_circuit::INTEGER_LIMIT),
        "store exceeds circuit identifier width"
    );
    Ok(())
}

fn pack<T>(store: &mut Store<T>, providers: u32, tag: impl Fn(&T) -> u32) -> Result<IdMap> {
    ensure!(store.providers > 0, "zero provider count");
    match pack_dense(store, providers, &tag)? {
        Some(map) => Ok(map),
        None => pack_any(store, providers, tag),
    }
}

/// Pack in place a store with one provider whose row `i` has id `i`, as the GPU planner emits.
/// None leaves any other store unchanged.
fn pack_dense<T>(
    store: &mut Store<T>,
    providers: u32,
    tag: impl Fn(&T) -> u32,
) -> Result<Option<IdMap>> {
    if store.providers != 1 {
        return Ok(None);
    }
    let dense = |i: usize, row: &Row<T>| row.seq == i as u64 && row.tag == 0;
    let len = store.rows.len();
    if providers == 1 {
        if !store.rows.iter().enumerate().all(|(i, row)| dense(i, row)) {
            return Ok(None);
        }
        if let Some(last) = len.checked_sub(1) {
            check_width(last as u64)?;
        }
        return Ok(Some(IdMap::Shifted {
            len: len as u64,
            shift: 0,
        }));
    }
    let mut tags = Vec::with_capacity(len);
    for i in 0..len {
        let row = &mut store.rows[i];
        if !dense(i, row) {
            for row in &mut store.rows[..i] {
                row.tag = 0;
            }
            return Ok(None);
        }
        row.tag = tag(&row.node);
        tags.push(u8::try_from(row.tag).expect("internal provider layout"));
    }
    store.providers = providers;
    if let Some(last) = store.rows.last() {
        // Ids increase with the row.
        check_width(last.id(providers).expect("internal provider layout"))?;
    }
    Ok(Some(IdMap::Tagged { providers, tags }))
}

fn pack_any<T>(store: &mut Store<T>, providers: u32, tag: impl Fn(&T) -> u32) -> Result<IdMap> {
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
    let mut map = FxHashMap::default();
    store.providers = providers;
    for (i, (old, node)) in rows.into_iter().enumerate() {
        let row = Row {
            seq: i as u64,
            tag: tag(&node),
            node,
        };
        let new = row.id(providers).expect("internal provider layout");
        check_width(new)?;
        store.rows.push(row);
        map.insert(old, new);
    }
    Ok(IdMap::Table(map))
}

#[inline]
fn id(map: &IdMap, old: Id) -> Result<Id> {
    map.get(old)
        .ok_or_else(|| eyre!("missing certificate store id {old}"))
}

fn remap(map: &IdMap, value: &mut Id) -> Result<()> {
    *value = id(map, *value)?;
    Ok(())
}

pub fn digest(d: vlean_cert::Digest) -> Result<vlean_hash::Digest> {
    ensure!(
        d.iter().all(|&limb| limb < F::ORDER_U32),
        "noncanonical digest limb"
    );
    Ok(vlean_hash::from_u32s(d))
}

fn pack_axiom_sets(sets: &mut [AxiomSet]) -> Result<IdMap> {
    let shift = 1; // The circuit reserves its own empty set at 0.
    if sets.iter().enumerate().all(|(i, set)| set.id == i as u64) {
        for set in &mut *sets {
            set.id += shift;
        }
        return Ok(IdMap::Shifted {
            len: sets.len() as u64,
            shift,
        });
    }
    sets.sort_unstable_by_key(|s| s.id);
    let mut map = FxHashMap::default();
    for (index, set) in sets.iter_mut().enumerate() {
        let new = index as u64 + shift;
        ensure!(map.insert(set.id, new).is_none(), "duplicate axiom-set id");
        set.id = new;
    }
    Ok(IdMap::Table(map))
}

pub fn certificate(mut cert: Certificate) -> Result<Certificate> {
    let ex = pack(&mut cert.stores.expressions, 4, |e| arity(&e.node))?;
    let lv = pack(&mut cert.stores.levels, 1, |_| 0)?;
    let ea = pack(&mut cert.stores.expression_arrays, 1, |_| 0)?;
    let la = pack(&mut cert.stores.level_arrays, 1, |_| 0)?;
    let sl = pack(&mut cert.slots, 1, |_| 0)?;
    let ax = pack_axiom_sets(&mut cert.stores.axiom_sets)?;
    let remap_expression = |row: &mut Row<Expression>| -> Result<()> {
        use ExprNode::*;
        match &mut row.node.node {
            Bvar { .. } | Nat { .. } | Str { .. } => (),
            Fvar { ty, .. } => remap(&ex, ty)?,
            Sort { level } => remap(&lv, level)?,
            Const { slot, levels } => {
                remap(&sl, slot)?;
                remap(&la, levels)?;
            }
            App { function, argument } => {
                remap(&ex, function)?;
                remap(&ex, argument)?;
            }
            Lam { domain, body } | Pi { domain, body } => {
                remap(&ex, domain)?;
                remap(&ex, body)?;
            }
            Let { ty, value, body } => {
                remap(&ex, ty)?;
                remap(&ex, value)?;
                remap(&ex, body)?;
            }
            Proj {
                structure, target, ..
            } => {
                remap(&sl, structure)?;
                remap(&ex, target)?;
            }
        }
        remap(&ax, &mut row.node.ax)
    };
    // Report the first error in certificate order.
    let expressions = cert.stores.expressions.rows.par_iter_mut();
    let expressions = expressions.with_min_len(super::RULE_CHUNK);
    if let Some(err) = expressions.find_map_first(|row| remap_expression(row).err()) {
        return Err(err);
    }
    for row in &mut cert.stores.levels.rows {
        use LevelNode::*;
        match &mut row.node.node {
            Zero | Param { .. } => (),
            Succ { level } => remap(&lv, level)?,
            Max { left, right } | Imax { left, right } => {
                remap(&lv, left)?;
                remap(&lv, right)?;
            }
        }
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
        let judgment = |j: &mut vlean_cert::Judgment| -> Result<()> {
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
                vlean_cert::ImportEntry::Judgment { opening, .. } => judgment(opening)?,
            }
        }
        for item in &mut boundary.exports {
            match item {
                vlean_cert::ExportEntry::Declaration(slot) => *slot = id(&sl, *slot)?,
                vlean_cert::ExportEntry::Judgment { opening, .. } => judgment(opening)?,
            }
        }
    }
    let remap_rule = |rule: &mut vlean_cert::RuleInstance| -> Result<()> {
        catalog().validate_rule_shape(rule)?;
        let schema = catalog().rule(&rule.rule).expect("validated schema");
        // Both lists are in name order, and the rule has every field of the schema.
        let mut fields = rule.fields.iter_mut();
        for (name, ty) in &schema.fields {
            let (_, field) = fields
                .find(|(key, _)| *key == name)
                .expect("validated field");
            let map = match ty {
                FieldType::Expression => &ex,
                FieldType::Level => &lv,
                FieldType::ExpressionArray => &ea,
                FieldType::LevelArray => &la,
                FieldType::Slot => &sl,
                FieldType::AxiomSet => &ax,
                FieldType::Natural | FieldType::Digest | FieldType::Digests => continue,
            };
            let Field::Integer(value) = field else {
                unreachable!()
            };
            remap(map, value)?;
        }
        Ok(())
    };
    let rules = cert.rules.par_iter_mut().with_min_len(super::RULE_CHUNK);
    if let Some(err) = rules.find_map_first(|rule| remap_rule(rule).err()) {
        return Err(err);
    }
    Ok(cert)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_cert::{
        schema::premise_rank_key, AxiomSet, ExpressionArray, Fields, Import, Level, LevelArray,
        RuleInstance, Slot, SlotKind, SlotRole, Stores,
    };

    const KINDS: u64 = 11;

    fn store<T>(nodes: impl IntoIterator<Item = T>) -> Store<T> {
        let row = |(node, seq)| Row { seq, tag: 0, node };
        Store {
            providers: 1,
            rows: nodes.into_iter().zip(0..).map(row).collect(),
        }
    }

    /// `n` rows in each store, every node kind, one row of every rule, and ids `gap` apart.
    fn sample(n: u64, gap: u64) -> Certificate {
        assert!(n >= KINDS);
        // Refer to earlier and later rows.
        let at = |i: u64| i * 7 % n * gap;
        let expression = |i| {
            use ExprNode::*;
            let node = match i % KINDS {
                0 => Bvar { index: i },
                1 => Fvar {
                    level: i,
                    ty: at(i),
                },
                2 => Sort { level: at(i) },
                3 => Const {
                    slot: at(i),
                    levels: at(i + 1),
                },
                4 => App {
                    function: at(i),
                    argument: at(i + 1),
                },
                5 => Lam {
                    domain: at(i),
                    body: at(i + 1),
                },
                6 => Pi {
                    domain: at(i),
                    body: at(i + 1),
                },
                7 => Let {
                    ty: at(i),
                    value: at(i + 1),
                    body: at(i + 2),
                },
                8 => Proj {
                    structure: at(i),
                    index: i,
                    target: at(i + 1),
                },
                9 => Nat { digits: vec![1, 2] },
                _ => Str { value: "s".into() },
            };
            Expression {
                node,
                lbr: i,
                fvb: 0,
                lpb: 0,
                ax: at(i),
            }
        };
        let level = |i| {
            let (left, right) = (at(i), at(i + 1));
            let node = match i % 5 {
                0 => LevelNode::Zero,
                1 => LevelNode::Succ { level: left },
                2 => LevelNode::Max { left, right },
                3 => LevelNode::Imax { left, right },
                _ => LevelNode::Param { index: i },
            };
            Level { node, lpb: i }
        };
        let array = |i| match i {
            0 => ArrayNode::Nil,
            _ => ArrayNode::Snoc {
                prefix: at(i),
                entry: at(i + 1),
            },
        };
        let slot = |i| Slot {
            kind: SlotKind::Axiom,
            u: 0,
            ty: at(i),
            value: (i % 2 == 0).then(|| at(i + 1)),
            name: [0; 8],
            name_components: vec![],
            ax: at(i),
            role: SlotRole::Imported,
        };
        let value = |ty: &FieldType, i| match ty {
            FieldType::Digest => Field::Digest([0; 8]),
            FieldType::Digests => Field::Digests(vec![]),
            // Naturals are also the flags of optional premises.
            FieldType::Natural => Field::Integer(1),
            _ => Field::Integer(at(i)),
        };
        let fields = |schema: &std::collections::BTreeMap<String, FieldType>| -> Fields {
            let field =
                |((name, ty), i): ((&String, &FieldType), u64)| (name.clone(), value(ty, i));
            schema.iter().zip(1..).map(field).collect()
        };
        let rule = |schema: &vlean_cert::schema::RuleSchema| {
            let mut fields = fields(&schema.fields);
            for (i, premise) in schema.premises.iter().enumerate() {
                if premise.selected_fact(&fields).unwrap().is_some() {
                    // A rank, which no store contains.
                    fields.insert(premise_rank_key(i).into_owned(), Field::Integer(u64::MAX));
                }
            }
            RuleInstance {
                rule: schema.rule.clone(),
                fields,
                rank: schema.ranked.then_some(1),
            }
        };
        let mut cert = Certificate {
            stores: Stores {
                expressions: store((0..n).map(expression)),
                levels: store((0..n).map(level)),
                expression_arrays: store((0..n).map(|i| ExpressionArray {
                    node: array(i),
                    len: i,
                    lbr: 0,
                    fvb: 0,
                })),
                level_arrays: store((0..n).map(|i| LevelArray {
                    node: array(i),
                    len: i,
                    lpb: 0,
                })),
                axiom_sets: (0..n)
                    .map(|i| AxiomSet {
                        id: i * gap,
                        digest: [i as u32; 8],
                        addresses: None,
                    })
                    .collect(),
            },
            slots: store((0..n).map(slot)),
            imports: vec![Import {
                slot: at(1),
                address: [0; 8],
                info: [0; 8],
                axioms: [0; 8],
                info_fields: fields(&catalog().import(&SlotKind::Axiom).unwrap().fields),
                recursor_rules: vec![],
                bind_type: true,
                bind_value: false,
            }],
            exports: vec![at(2), at(3)],
            rules: catalog().rules.iter().map(rule).collect(),
            boundary: None,
        };
        fn spread<T>(store: &mut Store<T>, gap: u64) {
            for row in &mut store.rows {
                row.seq *= gap;
            }
        }
        spread(&mut cert.stores.expressions, gap);
        spread(&mut cert.stores.levels, gap);
        spread(&mut cert.stores.expression_arrays, gap);
        spread(&mut cert.stores.level_arrays, gap);
        spread(&mut cert.slots, gap);
        cert
    }

    fn error(cert: Certificate) -> String {
        certificate(cert).unwrap_err().to_string()
    }

    #[test]
    fn dense_and_sparse_ids_pack_alike() {
        let dense = certificate(sample(50, 1)).unwrap();
        assert_eq!(dense, certificate(sample(50, 3)).unwrap());

        let expressions = &dense.stores.expressions;
        assert_eq!(expressions.providers, 4);
        // Row 4 is an application of rows 28 (Pi, arity 2) and 35 (Sort, arity 1).
        assert_eq!((expressions.rows[4].seq, expressions.rows[4].tag), (4, 2));
        assert_eq!(
            expressions.rows[4].node.node,
            ExprNode::App {
                function: 28 * 4 + 2,
                argument: 35 * 4 + 1,
            }
        );
        assert_eq!(expressions.rows[4].node.ax, 29);
        assert_eq!(dense.stores.axiom_sets[0].id, 1);
    }

    #[test]
    fn packed_stores_stay_packed() {
        let packed = certificate(sample(50, 1)).unwrap();
        assert_eq!(certificate(packed.clone()).unwrap(), packed);
    }

    #[test]
    fn a_store_that_stops_being_dense_is_packed_from_the_start() {
        let mut cert = sample(50, 1);
        let mut expected = certificate(cert.clone()).unwrap();
        // Nothing refers to the added row.
        for (cert, seq) in [(&mut cert, 1000), (&mut expected, 50)] {
            let rows = &mut cert.stores.expressions.rows;
            let row = rows[0].clone();
            rows.push(Row { seq, ..row });
        }
        assert_eq!(certificate(cert).unwrap(), expected);
    }

    #[test]
    fn missing_ids_are_rejected() {
        for gap in [1, 2] {
            let n = 50 * gap;
            let missing = format!("missing certificate store id {n}");
            let edits: [fn(&mut Certificate, u64); 7] = [
                |c, n| {
                    c.stores.expressions.rows[1].node.node = ExprNode::Fvar { level: 0, ty: n };
                },
                |c, n| c.stores.expressions.rows[0].node.ax = n,
                |c, n| c.stores.levels.rows[1].node.node = LevelNode::Succ { level: n },
                |c, n| {
                    c.stores.level_arrays.rows[1].node.node = ArrayNode::Snoc {
                        prefix: n,
                        entry: 0,
                    };
                },
                |c, n| {
                    c.stores.expression_arrays.rows[1].node.node = ArrayNode::Snoc {
                        prefix: n,
                        entry: 0,
                    };
                },
                |c, n| c.imports[0].slot = n,
                |c, n| c.exports[0] = n,
            ];
            for edit in edits {
                let mut cert = sample(50, gap);
                edit(&mut cert, n);
                assert_eq!(error(cert), missing);
            }
            let mut cert = sample(50, gap);
            cert.exports[0] = u64::MAX;
            assert_eq!(
                error(cert),
                format!("missing certificate store id {}", u64::MAX)
            );
        }
    }

    #[test]
    fn malformed_stores_are_rejected() {
        let expressions = |edit: fn(&mut Store<Expression>)| {
            let mut cert = sample(50, 1);
            edit(&mut cert.stores.expressions);
            error(cert)
        };
        assert_eq!(expressions(|s| s.providers = 0), "zero provider count");
        let identifier = "invalid certificate row identifier";
        assert_eq!(expressions(|s| s.rows[9].tag = 1), identifier);
        let order = "sequence does not increase within provider";
        assert_eq!(expressions(|s| s.rows[9].seq = 8), order);
        assert_eq!(expressions(|s| s.rows.swap(3, 4)), order);

        let mut cert = sample(50, 1);
        cert.slots.rows[9].seq = 8;
        assert_eq!(error(cert), order);
        let mut cert = sample(50, 1);
        cert.stores.axiom_sets[9].id = 8;
        assert_eq!(error(cert), "duplicate axiom-set id");
    }

    #[test]
    fn ids_that_exceed_the_circuit_width_are_rejected() {
        let limit = u64::from(vlean_circuit::INTEGER_LIMIT);
        assert!(check_width(limit - 1).is_ok());
        assert!(check_width(limit).is_err());
    }
}
