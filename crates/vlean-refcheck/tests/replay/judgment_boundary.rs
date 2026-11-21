use super::*;
use vlean_cert::{ExportEntry, Id, ImportEntry, Judgment, JudgmentKind, MixedBoundary, SlotRole};
use vlean_refcheck::CheckedOpening;

fn mixed(cert: &mut Certificate) -> &mut MixedBoundary {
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

fn fact(kind: JudgmentKind, left: Id, right: Id) -> Judgment {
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
    (producer, consumer)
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

#[test]
fn check_and_level_round_trip() {
    let (cert, _) = emit(PHASE, &["idProof"]);
    let r = cert.rules.iter().find(|r| r.rule == "leq-imax-l0").unwrap();
    round_trip(
        &cert,
        "leq-imax-l0",
        fact(JudgmentKind::LvlLeq, n(r, "u"), n(r, "v")),
        "adm-thm",
        4,
    );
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

fn sort_split() -> (Certificate, Certificate) {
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
