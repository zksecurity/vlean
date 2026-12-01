use super::*;
use vlean_cert::{ExportEntry, Id, ImportEntry, Judgment, JudgmentKind, MixedBoundary, SlotRole};
use vlean_refcheck::CheckedOpening;

pub(super) fn mixed(cert: &mut Certificate) -> &mut MixedBoundary {
    cert.boundary.get_or_insert_with(|| MixedBoundary {
        imports: std::mem::take(&mut cert.imports)
            .into_iter()
            .map(ImportEntry::Declaration)
            .collect(),
        exports: std::mem::take(&mut cert.exports)
            .into_iter()
            .map(ExportEntry::Declaration)
            .collect(),
    })
}

pub(super) fn fact(kind: JudgmentKind, left: Id, right: Id) -> Judgment {
    Judgment {
        kind,
        left,
        right,
        kl: 0,
        kr: 0,
    }
}

/// Split one selected provider and redirect its named premise. These small fixtures
/// have one point admission and never refer to the admitted slot in their stores.
fn split(
    cert: &Certificate,
    provider_name: &str,
    opening: Judgment,
    consumer_name: &str,
    premise: usize,
) -> (Certificate, Certificate) {
    let mut producer = cert.clone();
    let mut consumer = cert.clone();
    let index = cert
        .rules
        .iter()
        .position(|r| r.rule == provider_name)
        .unwrap();
    let provider = &cert.rules[index];
    let rank = provider.rank.unwrap();
    producer
        .slots
        .rows
        .retain(|r| r.node.role == SlotRole::Imported);
    producer
        .rules
        .retain(|r| r.rank.is_none() || r.rank <= Some(rank));
    producer.exports.clear();
    mixed(&mut producer).exports.push(ExportEntry::Judgment {
        opening,
        provider_rank: rank,
    });
    let checked = check(&producer).unwrap();
    assert_eq!(checked.exports.len(), 1);
    assert!(
        matches!(checked.export_openings[0], CheckedOpening::Judgment{opening:j,..} if j==opening)
    );
    let core = hash::to_u32s(&checked.exports[0].digest());
    consumer.rules.remove(index);
    let key = format!("premise_{premise}_rank");
    let row = row_mut(&mut consumer, consumer_name);
    assert_eq!(n(row, &key), rank);
    set(row, &key, 0);
    mixed(&mut consumer)
        .imports
        .insert(0, ImportEntry::Judgment { opening, core });
    let glued = glue(&producer, &consumer, consumer_name, premise);
    assert_eq!(check(&glued).unwrap(), check(cert).unwrap());
    (producer, consumer)
}

/// The cutter above retains the source ids and all structural rows. Rebuild the
/// proof from the two pieces alone, restoring each missing provider and edge.
fn glue(producer: &Certificate, consumer: &Certificate, rule: &str, premise: usize) -> Certificate {
    let produced = check(producer).unwrap();
    let mut glued = consumer.clone();
    let ExportEntry::Judgment {
        opening,
        provider_rank,
    } = producer.boundary.as_ref().unwrap().exports[0]
    else {
        panic!()
    };
    let ImportEntry::Judgment {
        opening: assumed,
        core,
    } = mixed(&mut glued).imports.remove(0)
    else {
        panic!()
    };
    assert_eq!(assumed, opening);
    assert_eq!(hash::to_u32s(&produced.exports[0].digest()), core);
    set(
        row_mut(&mut glued, rule),
        &format!("premise_{premise}_rank"),
        provider_rank,
    );
    for proved in &producer.rules {
        if !glued.rules.contains(proved) {
            glued.rules.push(proved.clone());
        }
    }
    glued
}

fn round_trip(
    cert: &Certificate,
    provider: &str,
    opening: Judgment,
    consumer: &str,
    premise: usize,
) {
    let old = check(cert).unwrap();
    let (p, c) = split(cert, provider, opening, consumer, premise);
    let produced = check(&p).unwrap();
    let consumed = check(&c).unwrap();
    assert_eq!(produced.exports, consumed.imports[..1]);
    assert_eq!(produced.export_openings, consumed.import_openings[..1]);
    assert_eq!(old.exports, consumed.exports);
    assert_eq!(old.export_root, consumed.export_root);
}

/// A piece that proves and exports `LvlLeq(0, 0, 0, 0)`: the kernel's `is_geq(0, 0)` by equal
/// normal forms. Only inductive admissions consume this judgment, and their blocks exclude
/// boundaries, so no recorded admission cuts it.
fn level_producer() -> (Certificate, Id) {
    let (mut p, _) = emit(PHASE, &["baseP"]);
    assert_eq!(p.stores.levels.providers, 1);
    p.slots.rows.retain(|r| r.node.role == SlotRole::Imported);
    p.rules.retain(|r| r.rank.is_none());
    p.exports.clear();
    let zero = p
        .stores
        .levels
        .rows
        .iter()
        .find(|r| r.node.node == LevelNode::Zero)
        .unwrap()
        .seq;
    for (name, fields) in [
        ("loffset-base", vec![("l", zero)]),
        ("lnorm-atom", vec![("l", zero), ("r", zero), ("k", 0)]),
    ] {
        let mut structural = row(name, &fields, 0);
        structural.rank = None;
        p.rules.push(structural);
    }
    p.rules
        .push(row("geq-eq", &[("u", zero), ("v", zero), ("n", zero)], 1));
    let opening = fact(JudgmentKind::LvlLeq, zero, zero);
    mixed(&mut p).exports.push(ExportEntry::Judgment {
        opening,
        provider_rank: 1,
    });
    (p, zero)
}

/// Import the exported level judgment of `level_producer` with offsets `kl` and `kr`.
fn level_consumer(core: vlean_cert::Digest, kl: u64, kr: u64) -> Certificate {
    let (mut c, _) = emit(PHASE, &["baseP"]);
    let zero = c
        .stores
        .levels
        .rows
        .iter()
        .find(|r| r.node.node == LevelNode::Zero)
        .unwrap()
        .seq;
    let mut opening = fact(JudgmentKind::LvlLeq, zero, zero);
    opening.kl = kl;
    opening.kr = kr;
    mixed(&mut c)
        .imports
        .push(ImportEntry::Judgment { opening, core });
    c
}

#[test]
fn check_and_level_round_trip() {
    let (p, _) = level_producer();
    let produced = check(&p).unwrap();
    assert_eq!(produced.exports.len(), 1);
    let core = hash::to_u32s(&produced.exports[0].digest());
    let c = level_consumer(core, 0, 0);
    let (plain, _) = emit(PHASE, &["baseP"]);
    assert_eq!(check(&c).unwrap().exports, check(&plain).unwrap().exports);
    let (cert, _) = emit(PHASE, &["baseP"]);
    let r = cert.rules.iter().find(|r| r.rule == "check-sort").unwrap();
    round_trip(
        &cert,
        "check-sort",
        fact(JudgmentKind::Check, n(r, "e"), n(r, "T")),
        "adm-axiom",
        0,
    );
}

#[test]
fn infer_round_trip() {
    let (cert, _) = emit(ETA_DOMAIN, &["witness"]);
    let r = cert.rules.iter().find(|r| r.rule == "infer-fvar").unwrap();
    round_trip(
        &cert,
        "infer-fvar",
        fact(JudgmentKind::Infer, n(r, "e"), n(r, "A")),
        "defeq-eta",
        0,
    );
}

#[test]
fn reduction_and_equality_round_trip() {
    let (cert, _) = emit(PHASE, &["throughLet"]);
    let red = cert.rules.iter().find(|r| r.rule == "red-zeta").unwrap();
    round_trip(
        &cert,
        "red-zeta",
        fact(JudgmentKind::Red, n(red, "e"), n(red, "e_prime")),
        "defeq-red",
        0,
    );
    let eq = cert.rules.iter().find(|r| r.rule == "defeq-symm").unwrap();
    round_trip(
        &cert,
        "defeq-symm",
        fact(JudgmentKind::DefEq, n(eq, "a"), n(eq, "b")),
        "adm-def",
        3,
    );
}

#[test]
fn declared_only_legacy_and_extended_spellings() {
    let (mut cert, _) = emit(PHASE, &["throughDelta", "throughLet"]);
    let old = check(&cert).unwrap();
    mixed(&mut cert);
    for format in [Format::Bincode, Format::Json] {
        let mut bytes = Vec::new();
        cert.write(&mut bytes, format).unwrap();
        let decoded = Certificate::read(&bytes[..], format, bytes.len() as u64).unwrap();
        assert_eq!(check(&decoded).unwrap(), old);
    }
}

pub(super) fn sort_split() -> (Certificate, Certificate) {
    let (cert, _) = emit(PHASE, &["baseP"]);
    let r = cert.rules.iter().find(|r| r.rule == "check-sort").unwrap();
    split(
        &cert,
        "check-sort",
        fact(JudgmentKind::Check, n(r, "e"), n(r, "T")),
        "adm-axiom",
        0,
    )
}

fn import(cert: &mut Certificate) -> (&mut Judgment, &mut vlean_cert::Digest) {
    let ImportEntry::Judgment { opening, core } = &mut mixed(cert).imports[0] else {
        panic!()
    };
    (opening, core)
}

#[test]
fn exact_provider_kind_operands_and_rank() {
    let (producer, _) = sort_split();
    for variant in 0..4 {
        let mut c = producer.clone();
        let ExportEntry::Judgment {
            opening,
            provider_rank,
        } = &mut mixed(&mut c).exports[0]
        else {
            panic!()
        };
        match variant {
            0 => *provider_rank = 0,
            1 => *provider_rank += 1,
            2 => opening.kind = JudgmentKind::Infer,
            _ => std::mem::swap(&mut opening.left, &mut opening.right),
        }
        reject(
            &c,
            if variant == 0 {
                "judgment export requires a positive provider rank"
            } else {
                "missing exact judgment export provider"
            },
        );
    }
}

#[test]
fn import_header_and_domain_mismatches() {
    let (_, consumer) = sort_split();
    for variant in 0..5 {
        let mut c = consumer.clone();
        let (opening, core) = import(&mut c);
        match variant {
            0 => opening.kind = JudgmentKind::Infer,
            1 => std::mem::swap(&mut opening.left, &mut opening.right),
            2 => opening.kr = 1,
            3 => core[0] ^= 1,
            _ => core[0] = u32::MAX,
        }
        reject(
            &c,
            match variant {
                2 => "expression judgment has nonzero offsets",
                4 => "noncanonical digest limb",
                _ => "judgment import core mismatch",
            },
        );
    }
}

#[test]
fn mixed_order_and_repeated_occurrences() {
    let (cert, _) = emit(PHASE, &["throughDelta"]);
    let r = cert.rules.iter().find(|r| r.rule == "red-delta").unwrap();
    let (mut producer, mut consumer) = split(
        &cert,
        "red-delta",
        fact(JudgmentKind::Red, n(r, "e"), n(r, "e_prime")),
        "defeq-red",
        0,
    );
    let entry = mixed(&mut consumer).imports[0].clone();
    mixed(&mut consumer).imports.push(entry);
    let batch = check(&consumer).unwrap();
    assert_eq!(batch.imports.first(), batch.imports.last());
    assert_eq!(batch.imports.len(), 4);
    assert_eq!(
        batch.import_chain,
        hash::to_u32s(
            &hash::import_fold(&batch.imports.iter().map(|c| c.digest()).collect::<Vec<_>>())
                .unwrap()
        )
    );
    mixed(&mut consumer).imports.swap(0, 1);
    assert_ne!(check(&consumer).unwrap().import_chain, batch.import_chain);
    let entry = mixed(&mut producer).exports[0].clone();
    let mut both = cert;
    mixed(&mut both).exports.insert(0, entry.clone());
    mixed(&mut both).exports.push(entry);
    let result = check(&both).unwrap();
    assert_eq!(result.exports.len(), 3);
    assert_eq!(result.exports[0], result.exports[2]);
    assert!(matches!(
        result.export_openings[1],
        CheckedOpening::Declaration { .. }
    ));
    assert_eq!(
        result.export_root,
        hash::to_u32s(&hash::export_tree(
            &result
                .exports
                .iter()
                .map(|c| c.digest())
                .collect::<Vec<_>>()
        ))
    );
}

/// A ranked row with integer fields; a `DefEq` rule row is strict unless `fields` says otherwise.
pub(super) fn row(name: &str, fields: &[(&str, u64)], rank: u64) -> RuleInstance {
    let mut fields: vlean_cert::Fields = fields
        .iter()
        .map(|(k, v)| (k.to_string(), Field::Integer(*v)))
        .collect();
    if name.starts_with("defeq-") {
        fields
            .entry("strict".to_owned())
            .or_insert(Field::Integer(1));
    }
    RuleInstance {
        rule: name.to_owned(),
        rank: Some(rank),
        fields,
    }
}

pub(super) fn add_expr(
    c: &mut Certificate,
    node: ExprNode,
    lbr: u64,
    fvb: u64,
    lpb: u64,
    ax: Id,
) -> Id {
    let store = &mut c.stores.expressions;
    assert_eq!(store.providers, 1);
    let seq = store.rows.last().map_or(0, |r| r.seq + 1);
    store.rows.push(Row {
        seq,
        tag: 0,
        node: vlean_cert::Expression {
            node,
            lbr,
            fvb,
            lpb,
            ax,
        },
    });
    seq
}

// The carried Pi can use one variable twice, distinct IDs for the same variable,
// or two genuinely different variables at the same level.
pub(super) fn local_piece(
    consumer: bool,
    duplicate: bool,
    distinct: bool,
    level: Id,
) -> (Certificate, Judgment) {
    let (mut c, _) = emit(PHASE, &["baseP"]);
    let sort = row_mut(&mut c, "check-sort").clone();
    let (prop, univ) = (n(&sort, "e"), n(&sort, "T"));
    c.slots.rows.clear();
    c.rules.clear();
    c.exports.clear();
    let ax = c.stores.expressions.rows[prop as usize].node.ax;
    let mut second_ty = if distinct { prop } else { univ };
    if consumer || duplicate {
        let copy = c.stores.expressions.rows[second_ty as usize].node.clone();
        second_ty = add_expr(&mut c, copy.node, copy.lbr, copy.fvb, copy.lpb, copy.ax);
    }
    let left = add_expr(&mut c, ExprNode::Fvar { level: 0, ty: univ }, 0, 1, 0, ax);
    let right = if duplicate || distinct || consumer {
        add_expr(
            &mut c,
            ExprNode::Fvar {
                level,
                ty: second_ty,
            },
            0,
            level + 1,
            0,
            ax,
        )
    } else {
        left
    };
    let pi = add_expr(
        &mut c,
        ExprNode::Pi {
            domain: left,
            body: right,
        },
        0,
        level + 1,
        0,
        ax,
    );
    let x = add_expr(&mut c, ExprNode::Fvar { level: 2, ty: pi }, 0, 3, 0, ax);
    let j = fact(JudgmentKind::Check, x, pi);
    let kind = if consumer {
        c.rules.push(row(
            "infer-check",
            &[("e", x), ("T", pi), ("premise_0_rank", 0)],
            1,
        ));
        JudgmentKind::Infer
    } else {
        c.rules
            .push(row("check-fvar", &[("e", x), ("A", pi), ("d", 2)], 1));
        JudgmentKind::Check
    };
    mixed(&mut c).exports.push(ExportEntry::Judgment {
        opening: fact(kind, x, pi),
        provider_rank: 1,
    });
    (c, j)
}

#[test]
fn structural_locals_and_carried_types() {
    for (duplicate, distinct) in [(false, false), (true, false), (true, true)] {
        let (p, producer_j) = local_piece(false, duplicate, distinct, 0);
        let expected = check(&p).unwrap();
        let (mut c, j) = local_piece(true, duplicate, distinct, 0);
        mixed(&mut c).imports.push(ImportEntry::Judgment {
            opening: j,
            core: hash::to_u32s(&expected.exports[0].digest()),
        });
        let checked = check(&c).unwrap();
        assert_eq!(expected.exports, checked.imports);
        // Replay the producer's check-fvar in the consumer's store. Row 94
        // permits different local ids and different sharing inside the Pi.
        let mut glued = c.clone();
        mixed(&mut glued).imports.clear();
        let mut provider = p.rules[0].clone();
        assert_eq!(provider.rule, "check-fvar");
        set(&mut provider, "e", j.left);
        set(&mut provider, "A", j.right);
        glued.rules.push(provider);
        let consumer = row_mut(&mut glued, "infer-check");
        set(consumer, "premise_0_rank", 1);
        consumer.rank = Some(2);
        let ExportEntry::Judgment { provider_rank, .. } = &mut mixed(&mut glued).exports[0] else {
            panic!()
        };
        *provider_rank = 2;
        assert_eq!(check(&glued).unwrap().exports, checked.exports);
        if !duplicate && !distinct {
            assert_ne!(j.left, producer_j.left);
        }
        for (different_type, level) in [(!distinct, 0), (distinct, 1)] {
            let (mut altered, opening) = local_piece(true, true, different_type, level);
            mixed(&mut altered).imports.push(ImportEntry::Judgment {
                opening,
                core: hash::to_u32s(&expected.exports[0].digest()),
            });
            reject(&altered, "judgment import core mismatch");
        }
    }
}

#[test]
fn loose_index_and_level_offset() {
    let (_, mut c) = sort_split();
    let ax = c.stores.expressions.rows[0].node.ax;
    let loose = add_expr(&mut c, ExprNode::Bvar { index: 0 }, 1, 0, 0, ax);
    import(&mut c).0.right = loose;
    reject(&c, "judgment expression has loose bound variables");
    let (mut p, _) = level_producer();
    let core = hash::to_u32s(&check(&p).unwrap().exports[0].digest());
    let c = level_consumer(core, 1, 0);
    reject(&c, "judgment import core mismatch");
    let ExportEntry::Judgment { opening, .. } = &mut mixed(&mut p).exports[0] else {
        panic!()
    };
    opening.kr = 1;
    reject(&p, "missing exact judgment export provider");
}

#[test]
fn declaration_and_judgment_core_domains() {
    let (p, mut c) = sort_split();
    let (mut decl, _) = emit(PHASE, &["throughDelta"]);
    let declared = check(&decl).unwrap();
    *import(&mut c).1 = hash::to_u32s(&declared.imports[0].digest());
    reject(&c, "judgment import core mismatch");
    let judged = check(&p).unwrap().exports[0];
    let entry = &mut decl.imports[0];
    entry.info = judged.info;
    reject(&decl, "import info digest mismatch");
}

#[test]
fn both_boundary_directions_exclude_block_admissions() {
    let (cert, _) = emit(INDUCTIVES, &["NatBox", "NatBox.mk", "NatBox.rec"]);
    reject_block_boundary(&cert);
}

fn reject_block_boundary(cert: &Certificate) {
    let mut cert = cert.clone();
    assert_eq!(cert.stores.levels.providers, 1);
    let levels = &mut cert.stores.levels.rows;
    let lv = levels.last().map_or(0, |r| r.seq + 1);
    levels.push(Row {
        seq: lv,
        tag: 0,
        node: vlean_cert::Level {
            node: LevelNode::Zero,
            lpb: 0,
        },
    });
    let j = fact(JudgmentKind::LvlLeq, lv, lv);
    let core = equal_operand_core(j.kind, hash::level_zero());
    for imported in [true, false] {
        let mut batch = cert.clone();
        if imported {
            mixed(&mut batch)
                .imports
                .push(ImportEntry::Judgment { opening: j, core });
        } else {
            for (name, fields) in [
                ("loffset-base", vec![("l", lv)]),
                ("lnorm-atom", vec![("l", lv), ("r", lv), ("k", 0)]),
            ] {
                let mut structural = row(name, &fields, 0);
                structural.rank = None;
                batch.rules.push(structural);
            }
            batch
                .rules
                .push(row("geq-eq", &[("u", lv), ("v", lv), ("n", lv)], 1));
            mixed(&mut batch).exports.push(ExportEntry::Judgment {
                opening: j,
                provider_rank: 1,
            });
        }
        reject(&batch, "judgment boundary in an inductive block admission");
    }
}

pub(super) fn carried_slot_fixture() -> (Certificate, Certificate, u64, Id, Id) {
    let (mut cert, _) = emit(PHASE, &["baseP"]);
    let ax = cert.slots.rows[0].node.ax;
    let q = row_mut(&mut cert, "adm-axiom").rank.unwrap();
    let ty = add_expr(
        &mut cert,
        ExprNode::Const { slot: 0, levels: 0 },
        0,
        0,
        0,
        ax,
    );
    let prop = n(row_mut(&mut cert, "check-sort"), "e");
    let ty = add_expr(
        &mut cert,
        ExprNode::Pi {
            domain: ty,
            body: prop,
        },
        0,
        0,
        0,
        ax,
    );
    let x = add_expr(&mut cert, ExprNode::Fvar { level: 0, ty }, 0, 1, 0, ax);
    // The imported equality mentions the constant exclusively inside x's carried type.
    let opening = fact(JudgmentKind::DefEq, x, x);
    let addr = check(&cert).unwrap().exports[0].address;
    let hty = hash::expr_const(&hash::from_u32s(addr), &hash::level_list(&[]).unwrap());
    let hty = hash::expr_pi(&hty, &hash::expr_sort(&hash::level_zero()));
    let core = equal_operand_core(opening.kind, hash::expr_fvar(0, &hty).unwrap());
    let mut with_import = cert.clone();
    mixed(&mut with_import)
        .imports
        .push(ImportEntry::Judgment { opening, core });
    (cert, with_import, q, x, ty)
}

#[test]
fn slot_in_carried_type_needs_strictly_prior_admission() {
    let (cert, with_import, q, x, ty) = carried_slot_fixture();
    reject(
        &with_import,
        "judgment operand slot lacks a prior public declaration",
    );
    for r in [q - 1, q, q + 1] {
        let mut batch = cert.clone();
        batch
            .rules
            .push(row("check-fvar", &[("e", x), ("A", ty), ("d", 0)], r));
        mixed(&mut batch).exports.push(ExportEntry::Judgment {
            opening: fact(JudgmentKind::Check, x, ty),
            provider_rank: r,
        });
        if q < r {
            assert_eq!(check(&batch).unwrap().exports.len(), 2);
        } else {
            reject(
                &batch,
                "judgment operand slot lacks a prior public declaration",
            );
        }
    }
}

#[test]
fn assumption_alone_cannot_supply_positive_provider() {
    let (_, mut c) = sort_split();
    let opening = *import(&mut c).0;
    mixed(&mut c).exports.push(ExportEntry::Judgment {
        opening,
        provider_rank: 1,
    });
    reject(&c, "missing exact judgment export provider");
}

#[test]
fn infer_from_underivable_conditional_check() {
    let (mut c, _) = emit(PHASE, &["baseP"]);
    c.slots.rows.clear();
    c.rules.clear();
    c.exports.clear();
    let prop = 0;
    let x = add_expr(&mut c, ExprNode::Fvar { level: 0, ty: prop }, 0, 1, 0, 0);
    let opening = fact(JudgmentKind::Check, prop, x);
    let left = hash::expr_sort(&hash::level_zero());
    let right = hash::expr_fvar(0, &left).unwrap();
    let ai = hash::judgment(JudgmentKind::Check as u64, 0, 0, &left, &right).unwrap();
    let core = hash::to_u32s(&hash::core(
        &ai.address,
        &ai.info,
        &hash::axiom_set(&[]).unwrap(),
    ));
    mixed(&mut c)
        .imports
        .push(ImportEntry::Judgment { opening, core });
    c.rules.push(row(
        "infer-check",
        &[("e", prop), ("T", x), ("premise_0_rank", 0)],
        1,
    ));
    mixed(&mut c).exports.push(ExportEntry::Judgment {
        opening: fact(JudgmentKind::Infer, prop, x),
        provider_rank: 1,
    });
    let checked = check(&c).unwrap();
    assert_eq!(checked.imports.len(), 1);
    assert_eq!(checked.exports.len(), 1);
}

#[test]
fn cuts_in_polymorphic_and_theorem_statements() {
    for (name, admission) in [("polyId", "adm-def"), ("idProof", "adm-thm")] {
        let (mut cert, _) = emit(PHASE, &[name]);
        let adm = row_mut(&mut cert, admission).clone();
        let ty = n(&adm, "t");
        let idx = cert
            .rules
            .iter()
            .position(|r| r.rule == "check-pi" && n(r, "e") == ty)
            .unwrap();
        cert.rules.swap(0, idx);
        if name == "polyId" {
            assert_eq!(cert.stores.expressions.rows[ty as usize].node.lpb, 1);
        }
        round_trip(
            &cert,
            "check-pi",
            fact(JudgmentKind::Check, ty, n(&adm, "S")),
            admission,
            0,
        );
    }
}

#[test]
fn imported_proof_check_preserves_axioms_and_needs_value() {
    let (mut cert, _) = emit(PHASE, &["useAxiom"]);
    let adm = row_mut(&mut cert, "adm-thm").clone();
    let proof = n(&adm, "v");
    let idx = cert
        .rules
        .iter()
        .position(|r| r.rule == "check-const" && n(r, "e") == proof)
        .unwrap();
    cert.rules.swap(0, idx);
    let (p, c) = split(
        &cert,
        "check-const",
        fact(JudgmentKind::Check, proof, n(&adm, "V")),
        "adm-thm",
        2,
    );
    let old = check(&cert).unwrap();
    let checked = check(&c).unwrap();
    assert_eq!(check(&p).unwrap().exports, checked.imports[..1]);
    assert_eq!(old.exports, checked.exports);
    assert_ne!(
        old.exports[0].axioms,
        hash::to_u32s(&hash::axiom_set(&[]).unwrap())
    );
    let mut no_value = c.clone();
    no_value.slots.rows[0].node.value = None;
    reject(&no_value, "admitted slot needs a value");
    let mut empty_bound = c;
    empty_bound.slots.rows[0].node.ax = 0;
    set(row_mut(&mut empty_bound, "adm-thm"), "ax", 0);
    reject(&empty_bound, "admission axiom set mismatch");
}

#[test]
fn loose_export_and_out_of_scope_carried_type() {
    let (mut p, _) = sort_split();
    let loose = add_expr(&mut p, ExprNode::Bvar { index: 0 }, 1, 0, 0, 0);
    let ExportEntry::Judgment { opening, .. } = &mut mixed(&mut p).exports[0] else {
        panic!()
    };
    opening.left = loose;
    reject(&p, "judgment expression has loose bound variables");
    let (mut c, _) = local_piece(false, false, false, 0);
    let x = c.stores.expressions.rows.last_mut().unwrap();
    let ExprNode::Fvar { level, .. } = &mut x.node.node else {
        panic!()
    };
    *level = 0;
    x.node.fvb = 1;
    reject(&c, "free-variable carried type is open or out of scope");
}

#[test]
fn declaration_hash_uses_require_closed_operands() {
    let (cert, _) = emit(PHASE, &["throughDelta"]);
    check(&cert).unwrap();
    for (imported, value) in [(true, false), (true, true), (false, false), (false, true)] {
        let mut c = cert.clone();
        let id = if imported {
            c.imports
                .iter()
                .find(|i| if value { i.bind_value } else { i.bind_type })
                .unwrap()
                .slot
        } else {
            c.exports[0]
        };
        let ty = c.slots.rows[id as usize].node.ty;
        let attrs = c.stores.expressions.rows[ty as usize].node.clone();
        let open = add_expr(
            &mut c,
            ExprNode::Fvar { level: 0, ty },
            0,
            1,
            attrs.lpb,
            attrs.ax,
        );
        let slot = &mut c.slots.rows[id as usize].node;
        if value {
            slot.value = Some(open)
        } else {
            slot.ty = open
        }
        reject(
            &c,
            "declaration expression is open or uses undeclared universe parameters",
        );
    }
}

#[test]
fn plain_and_block_relative_digest_uses_exclude_free_variables() {
    let (p, _) = local_piece(false, true, false, 0);
    let ExportEntry::Judgment { opening, .. } = p.boundary.as_ref().unwrap().exports[0] else {
        panic!()
    };
    let checked = check(&p).unwrap();
    let CheckedOpening::Judgment { left_digest, .. } = checked.export_openings[0] else {
        panic!()
    };
    for name in ["digest", "bldigest"] {
        let mut c = p.clone();
        let mut r = row(name, &[("e", opening.left)], 1);
        r.rank = None;
        r.fields.insert("D".into(), Field::Digest(left_digest));
        if name == "bldigest" {
            r.fields.insert("block".into(), Field::Integer(0));
        }
        c.rules.push(r);
        reject(&c, "cannot digest a free variable");
    }
}

#[test]
fn recursor_rhs_uses_closed_domain() {
    let (mut c, _) = emit(INDUCTIVES, &["computedTruth"]);
    check(&c).unwrap();
    let open = c
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| r.node.fvb != 0)
        .unwrap()
        .seq;
    let r = c
        .rules
        .iter_mut()
        .find(|r| r.rule.starts_with("red-iota"))
        .unwrap();
    set(r, "rhs", open);
    reject(
        &c,
        "declaration expression is open or uses undeclared universe parameters",
    );
}

#[test]
fn nested_template_absence_and_matching_require_closed_operands() {
    let (cert, _) = emit(
        NESTED,
        &[
            "Layers",
            "Layers.node",
            "Layers.rec",
            "Layers.rec_1",
            "Layers.rec_2",
        ],
    );
    check(&cert).unwrap();
    let open = cert
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| r.node.fvb != 0)
        .unwrap()
        .seq;
    for (rule, field) in [
        ("nested-expand-new", "abstracted"),
        ("nested-expand-new", "matched"),
        ("template-absent-step", "tail"),
    ] {
        let mut c = cert.clone();
        set(row_mut(&mut c, rule), field, open);
        reject(&c, "free variable in a nested template digest");
    }
}

#[test]
fn empty_family_and_nested_seals_exclude_judgment_occurrences() {
    for (source, names) in [
        (INDUCTIVES, &["Empty", "Empty.rec"][..]),
        (
            INDUCTIVES,
            &["IndexedField", "IndexedField.intro", "IndexedField.rec"][..],
        ),
        (
            NESTED,
            &["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"][..],
        ),
    ] {
        let (cert, _) = emit(source, names);
        check(&cert).unwrap();
        reject_block_boundary(&cert);
    }
}

#[test]
fn imported_block_members_and_quotient_admissions_allow_judgments() {
    let package = include_str!("../../../../tests/lean/VectorAttach.ndjson");
    for (source, names) in [
        (INDUCTIVES, &["eliminateEmpty"][..]),
        (package, &["Quot"][..]),
    ] {
        let (mut cert, _) = emit(source, names);
        let expected = check(&cert).unwrap();
        let zero = cert
            .stores
            .levels
            .rows
            .iter()
            .find(|r| r.node.node == LevelNode::Zero)
            .unwrap()
            .seq;
        let opening = fact(JudgmentKind::LvlLeq, zero, zero);
        let z = hash::level_zero();
        let ai = hash::judgment(opening.kind as u64, 0, 0, &z, &z).unwrap();
        let core = hash::to_u32s(&hash::core(
            &ai.address,
            &ai.info,
            &hash::axiom_set(&[]).unwrap(),
        ));
        mixed(&mut cert)
            .imports
            .push(ImportEntry::Judgment { opening, core });
        assert_eq!(check(&cert).unwrap().exports, expected.exports);
    }
}

#[test]
fn seal_without_admitted_slot_data() {
    let (p, _) = sort_split();
    for name in ["adm-family-block", "adm-nested-block"] {
        let mut c = p.clone();
        c.rules.push(zero_row(name, 1));
        reject(&c, "judgment boundary in an inductive block admission");
    }
}

#[test]
fn missing_declaration_opening_for_projection_owner() {
    let (mut c, _) = emit(INDUCTIVES, &["eliminateEmpty"]);
    check(&c).unwrap();
    let owner = c
        .slots
        .rows
        .iter()
        .find(|r| r.node.kind == SlotKind::Inductive && r.node.role == SlotRole::Imported)
        .unwrap()
        .seq;
    let prop = c
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| r.node.lpb == 0 && r.node.ax == 0 && matches!(r.node.node, ExprNode::Sort { .. }))
        .unwrap()
        .seq;
    let projection = add_expr(
        &mut c,
        ExprNode::Proj {
            structure: owner,
            index: 0,
            target: prop,
        },
        0,
        0,
        0,
        0,
    );
    let x = add_expr(
        &mut c,
        ExprNode::Fvar {
            level: 0,
            ty: projection,
        },
        0,
        1,
        0,
        0,
    );
    let opening = fact(JudgmentKind::Check, x, projection);
    c.rules.push(row(
        "check-fvar",
        &[("e", x), ("A", projection), ("d", 0)],
        1,
    ));
    mixed(&mut c).exports.push(ExportEntry::Judgment {
        opening,
        provider_rank: 1,
    });
    let produced = check(&c).unwrap();
    let checked = *produced.exports.last().unwrap();
    mixed(&mut c).imports.push(ImportEntry::Judgment {
        opening,
        core: hash::to_u32s(&checked.digest()),
    });
    check(&c).unwrap();
    mixed(&mut c)
        .imports
        .retain(|e| !matches!(e,ImportEntry::Declaration(d) if d.slot==owner));
    reject(&c, "imported slot lacks a boundary opening");
}

fn equal_operand_core(kind: JudgmentKind, h: hash::Digest) -> vlean_cert::Digest {
    let j = hash::judgment(kind as u64, 0, 0, &h, &h).unwrap();
    hash::to_u32s(&hash::core(
        &j.address,
        &j.info,
        &hash::axiom_set(&[]).unwrap(),
    ))
}

#[test]
fn disjoint_delta_glues_without_producer_rows_in_the_consumer() {
    use vlean_cert::schema::{catalog, FieldType};
    let (original, _) = emit(PHASE, &["throughDelta"]);
    let expected = check(&original).unwrap();
    for cut_equality in [false, true] {
        let bytes = include_bytes!("disjoint-delta.json").as_slice();
        let mut p = Certificate::read(bytes, Format::Json, bytes.len() as u64).unwrap();
        let delta = p
            .rules
            .iter()
            .find(|r| r.rule == "red-delta")
            .unwrap()
            .clone();
        let (src, dst) = (n(&delta, "e"), n(&delta, "e_prime"));
        let mut c = original.clone();
        let use_rule = if cut_equality { "adm-def" } else { "defeq-red" };
        let edge = if cut_equality { 3 } else { 0 };
        let consumer_delta = row_mut(&mut c, "red-delta").clone();
        let (source, target) = (n(&consumer_delta, "e"), n(&consumer_delta, "e_prime"));
        let mut kind = JudgmentKind::Red;
        let (mut l, mut r) = (source, target);
        if cut_equality {
            p.rules.push(row(
                "defeq-red",
                &[
                    ("a", src),
                    ("a_prime", dst),
                    ("b", dst),
                    ("premise_0_rank", 7),
                ],
                8,
            ));
            p.rules.push(row(
                "defeq-symm",
                &[("a", dst), ("b", src), ("premise_0_rank", 8)],
                9,
            ));
            // The reduction ends at the sort, which `whnf_core` leaves unchanged.
            p.stores.expression_arrays.rows.push(Row {
                seq: 0,
                tag: 0,
                node: vlean_cert::ExpressionArray {
                    node: vlean_cert::ArrayNode::Nil,
                    len: 0,
                    lbr: 0,
                    fvb: 0,
                },
            });
            for (rule, fields) in [
                ("spine-head", &[("e", dst), ("as", 0)][..]),
                ("shape-other", &[("e", dst), ("head", dst), ("args", 0)]),
            ] {
                let mut r = row(rule, fields, 0);
                r.rank = None;
                p.rules.push(r);
            }
            kind = JudgmentKind::DefEq;
            mixed(&mut p).exports[0] = ExportEntry::Judgment {
                opening: fact(kind, dst, src),
                provider_rank: 9,
            };
            (l, r) = (target, source);
        }
        let provided = check(&p).unwrap();
        c.rules.retain(|x| {
            x.rule != "red-delta"
                && x.rule != "digest"
                && !(cut_equality && matches!(x.rule.as_str(), "defeq-symm" | "defeq-red"))
        });
        for imp in &mut c.imports {
            imp.bind_value = false;
        }
        // The consumer has its own declaration checks and no producer-only reductions.
        for rule in &mut c.rules {
            if let Some(rank) = &mut rule.rank {
                *rank += 12;
            }
            for (key, value) in &mut rule.fields {
                if key.ends_with("_rank") {
                    if let Field::Integer(v) = value {
                        if *v > 0 {
                            *v += 12;
                        }
                    }
                }
            }
        }
        for s in &mut c.slots.rows {
            if let SlotRole::Admitted { rank } = &mut s.node.role {
                *rank += 12;
            }
        }
        let edge_name = format!("premise_{edge}_rank");
        set(row_mut(&mut c, use_rule), &edge_name, 0);
        mixed(&mut c).imports.push(ImportEntry::Judgment {
            opening: fact(kind, l, r),
            core: hash::to_u32s(&provided.exports[0].digest()),
        });
        let received = check(&c).unwrap();
        assert_eq!(received.exports, expected.exports);
        assert_eq!(received.imports.last(), provided.exports.first());
        // Glue using only the pieces. Unify the constant slot via the opened
        // declaration triple, then bind type, value and levels in the target store.
        let mut glued = c.clone();
        let b = glued.boundary.take().unwrap();
        glued.imports = b
            .imports
            .into_iter()
            .filter_map(|i| match i {
                ImportEntry::Declaration(i) => Some(i),
                _ => None,
            })
            .collect();
        glued.exports = b
            .exports
            .into_iter()
            .map(|e| match e {
                ExportEntry::Declaration(c) => c,
                _ => panic!(),
            })
            .collect();
        let old = p.declaration_imports().next().unwrap();
        let new = glued
            .imports
            .iter_mut()
            .find(|i| (i.address, i.info, i.axioms) == (old.address, old.info, old.axioms))
            .unwrap();
        new.bind_value = old.bind_value;
        let new_slot = new.slot;
        assert_ne!(new_slot, old.slot);
        let slot = &glued.slots.rows[new_slot as usize].node;
        let (head, levels) = glued
            .stores
            .expressions
            .rows
            .iter()
            .find_map(|e| match e.node.node {
                ExprNode::Const { slot, levels } if slot == new_slot => Some((e.seq, levels)),
                _ => None,
            })
            .unwrap();
        let pslot = &p.slots.rows[0].node;
        let expr = std::collections::HashMap::from([
            (src, head),
            (pslot.ty, slot.ty),
            (pslot.value.unwrap(), slot.value.unwrap()),
        ]);
        for rule in &p.rules {
            let mut translated = rule.clone();
            let schema = catalog().rule(&rule.rule).unwrap();
            for (name, ty) in &schema.fields {
                let value = match ty {
                    FieldType::Slot => new_slot,
                    FieldType::Expression => expr[&n(rule, name)],
                    FieldType::LevelArray => levels,
                    // The empty argument list of the shape rows.
                    FieldType::ExpressionArray if n(rule, name) == 0 => 0,
                    FieldType::Natural => continue,
                    _ => panic!("unexpected delta fixture operand"),
                };
                set(&mut translated, name, value);
            }
            if !glued.rules.contains(&translated) {
                glued.rules.push(translated);
            }
        }
        let ExportEntry::Judgment { provider_rank, .. } = mixed(&mut p).exports[0] else {
            panic!()
        };
        set(row_mut(&mut glued, use_rule), &edge_name, provider_rank);
        assert_eq!(check(&glued).unwrap().exports, expected.exports);
    }
}

#[test]
fn open_reduction_cut_in_recorded_eta_derivation() {
    let (mut c, _) = emit(ETA_DOMAIN, &["witness"]);
    let provider = row_mut(&mut c, "red-app").clone();
    let (l, r) = (n(&provider, "e"), n(&provider, "e_prime"));
    assert!(c.stores.expressions.rows[l as usize].node.fvb > 0);
    let mut p = c.clone();
    p.rules
        .retain(|s| s.rank.is_none() || s.rank <= provider.rank);
    p.slots.rows.retain(|s| s.node.role == SlotRole::Imported);
    p.exports.clear();
    let opening = fact(JudgmentKind::Red, l, r);
    mixed(&mut p).exports.push(ExportEntry::Judgment {
        opening,
        provider_rank: provider.rank.unwrap(),
    });
    let export = check(&p).unwrap().exports[0];
    let expected = check(&c).unwrap();
    c.rules.retain(|s| s != &provider);
    let user = c
        .rules
        .iter_mut()
        .find(|s| s.rule == "defeq-red" && n(s, "a") == l && n(s, "a_prime") == r)
        .unwrap();
    set(user, "premise_0_rank", 0);
    mixed(&mut c).imports.push(ImportEntry::Judgment {
        opening,
        core: hash::to_u32s(&export.digest()),
    });
    assert_eq!(check(&c).unwrap().exports, expected.exports);
}

#[test]
fn carried_type_through_a_second_local() {
    let (mut c, _) = emit(PHASE, &["baseP"]);
    let sort = row_mut(&mut c, "check-sort").clone();
    let universe = n(&sort, "T");
    let ax = c.stores.expressions.rows[universe as usize].node.ax;
    c.rules.clear();
    c.slots.rows.clear();
    c.exports.clear();
    let x = add_expr(
        &mut c,
        ExprNode::Fvar {
            level: 0,
            ty: universe,
        },
        0,
        1,
        0,
        ax,
    );
    let y = add_expr(&mut c, ExprNode::Fvar { level: 1, ty: x }, 0, 2, 0, ax);
    c.rules
        .push(row("check-fvar", &[("e", y), ("A", x), ("d", 1)], 1));
    let opening = fact(JudgmentKind::Check, y, x);
    mixed(&mut c).exports.push(ExportEntry::Judgment {
        opening,
        provider_rank: 1,
    });
    let xh = hash::expr_fvar(0, &hash::expr_sort(&hash::level_succ(&hash::level_zero()))).unwrap();
    let yh = hash::expr_fvar(1, &xh).unwrap();
    let j = hash::judgment(opening.kind as u64, 0, 0, &yh, &xh).unwrap();
    let expected = hash::to_u32s(&hash::core(
        &j.address,
        &j.info,
        &hash::axiom_set(&[]).unwrap(),
    ));
    assert_eq!(
        hash::to_u32s(&check(&c).unwrap().exports[0].digest()),
        expected
    );
    c.rules.clear();
    mixed(&mut c).exports.clear();
    mixed(&mut c).imports.push(ImportEntry::Judgment {
        opening,
        core: expected,
    });
    check(&c).unwrap();
}
