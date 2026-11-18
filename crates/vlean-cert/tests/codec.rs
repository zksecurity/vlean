use std::collections::BTreeMap;
use vlean_cert::*;

fn store<T>(nodes: Vec<T>) -> Store<T> {
    Store {
        providers: 1,
        rows: nodes
            .into_iter()
            .enumerate()
            .map(|(seq, node)| Row {
                seq: seq as u64,
                tag: 0,
                node,
            })
            .collect(),
    }
}

// Transport fixture, not a typing derivation. Covers every v0 node and field variant.
fn fixture() -> Certificate {
    let expressions = vec![
        ExprNode::Bvar { index: 0 },
        ExprNode::Fvar { level: 1, ty: 0 },
        ExprNode::Sort { level: 0 },
        ExprNode::Const { slot: 0, levels: 0 },
        ExprNode::App {
            function: 2,
            argument: 3,
        },
        ExprNode::Lam { domain: 2, body: 0 },
        ExprNode::Pi { domain: 2, body: 0 },
        ExprNode::Let {
            ty: 2,
            value: 3,
            body: 0,
        },
    ]
    .into_iter()
    .map(|node| Expression {
        node,
        lbr: 1,
        fvb: 2,
        lpb: 3,
        ax: 0,
    })
    .collect();
    Certificate {
        version: VERSION,
        stores: Stores {
            expressions: store(expressions),
            levels: store(
                vec![
                    LevelNode::Zero,
                    LevelNode::Succ { level: 0 },
                    LevelNode::Max { left: 0, right: 1 },
                    LevelNode::Imax { left: 0, right: 2 },
                    LevelNode::Param { index: 0 },
                ]
                .into_iter()
                .map(|node| Level { node, lpb: 1 })
                .collect(),
            ),
            expression_arrays: store(vec![
                ExpressionArray {
                    node: ArrayNode::Nil,
                    len: 0,
                    lbr: 0,
                    fvb: 0,
                },
                ExpressionArray {
                    node: ArrayNode::Snoc {
                        prefix: 0,
                        entry: 0,
                    },
                    len: 1,
                    lbr: 1,
                    fvb: 0,
                },
            ]),
            level_arrays: store(vec![
                LevelArray {
                    node: ArrayNode::Nil,
                    len: 0,
                    lpb: 0,
                },
                LevelArray {
                    node: ArrayNode::Snoc {
                        prefix: 0,
                        entry: 1,
                    },
                    len: 1,
                    lpb: 0,
                },
            ]),
            axiom_sets: vec![
                AxiomSet {
                    id: 0,
                    digest: [0; 8],
                    addresses: Some(vec![]),
                },
                AxiomSet {
                    id: 1,
                    digest: [1; 8],
                    addresses: None,
                },
                AxiomSet {
                    id: 2,
                    digest: [2; 8],
                    addresses: Some(vec![[3; 8]]),
                },
            ],
        },
        slots: store(vec![
            Slot {
                kind: SlotKind::Axiom,
                u: 0,
                ty: 2,
                value: None,
                name: [1; 8],
                ax: 0,
                role: SlotRole::Imported,
            },
            Slot {
                kind: SlotKind::Definition,
                u: 1,
                ty: 2,
                value: Some(5),
                name: [2; 8],
                ax: 0,
                role: SlotRole::Imported,
            },
            Slot {
                kind: SlotKind::Theorem,
                u: 0,
                ty: 2,
                value: Some(5),
                name: [3; 8],
                ax: 1,
                role: SlotRole::Admitted { rank: 20 },
            },
            Slot {
                kind: SlotKind::Opaque,
                u: 1,
                ty: 2,
                value: Some(5),
                name: [4; 8],
                ax: 2,
                role: SlotRole::Admitted { rank: 30 },
            },
        ]),
        imports: vec![Import {
            slot: 1,
            address: [1; 8],
            info: [2; 8],
            axioms: [3; 8],
            info_fields: BTreeMap::from([
                ("u".into(), Field::Integer(1)),
                ("type".into(), Field::Digest([4; 8])),
            ]),
            recursor_rules: vec![],
            bind_type: true,
            bind_value: false,
        }],
        exports: vec![2, 3],
        prims: [5; 8],
        rules: vec![
            RuleInstance {
                rule: "inst-skip".into(),
                fields: BTreeMap::from([
                    ("e".into(), Field::Integer(2)),
                    ("k".into(), Field::Integer(0)),
                ]),
                rank: None,
            },
            RuleInstance {
                rule: "infer-check".into(),
                fields: BTreeMap::from([
                    ("e".into(), Field::Integer(2)),
                    ("T".into(), Field::Integer(3)),
                    ("premise_0_rank".into(), Field::Integer(1)),
                ]),
                rank: Some(2),
            },
        ],
    }
}
fn encode(cert: &Certificate, format: Format) -> Vec<u8> {
    let mut bytes = vec![];
    cert.write(&mut bytes, format).unwrap();
    bytes
}
#[test]
fn round_trip_and_stable_reencoding() {
    let cert = fixture();
    for format in [Format::Json, Format::Bincode] {
        let bytes = encode(&cert, format);
        let decoded = Certificate::read(bytes.as_slice(), format, bytes.len() as u64).unwrap();
        assert_eq!(decoded, cert);
        assert_eq!(encode(&decoded, format), bytes);
        assert!(matches!(
            Certificate::read(bytes.as_slice(), format, bytes.len() as u64 - 1),
            Err(Error::TooLarge { .. })
        ));
    }
}
#[test]
fn encoding_contract() {
    let mut cert = fixture();
    cert.stores.expressions.rows[0].seq = 0x0102030405060708;
    let bytes = encode(&cert, Format::Bincode);
    // version u32; expression provider count u32; vector length u64; first seq u64.
    assert_eq!(
        &bytes[..24],
        &[4, 0, 0, 0, 1, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 3, 2, 1]
    );
    let json = String::from_utf8(encode(&cert, Format::Json)).unwrap();
    assert!(json.contains("\"bvar\""));
    assert!(json.contains("\"imported\""));
    assert!(json.contains("\"integer\""));
}
#[test]
fn unsupported_versions_rejected_by_readers_and_writers() {
    // Version 1 carried the unconsumed `Tele` and `Positive` rules, version 2 the
    // reference-only `nested-native-copy-*` rules, and version 3 the reference-only nested
    // publication rules; their rule inventories differ.
    for old in [0, 1, 2, 3] {
        assert_ne!(old, VERSION);
        for format in [Format::Json, Format::Bincode] {
            let mut bytes = encode(&fixture(), format);
            match format {
                Format::Json => {
                    bytes = String::from_utf8(bytes)
                        .unwrap()
                        .replacen(
                            &format!("\"version\": {VERSION}"),
                            &format!("\"version\": {old}"),
                            1,
                        )
                        .into_bytes()
                }
                Format::Bincode => bytes[..4].copy_from_slice(&old.to_le_bytes()),
            }
            assert!(matches!(
                Certificate::read(bytes.as_slice(), format, 100_000),
                Err(Error::UnsupportedVersion(v)) if v == old
            ));
            let mut cert = fixture();
            cert.version = old;
            let mut out = vec![];
            assert!(matches!(
                cert.write(&mut out, format),
                Err(Error::UnsupportedVersion(v)) if v == old
            ));
            assert!(out.is_empty());
        }
    }
}
#[test]
fn reject_truncation_trailing_data_and_unknown_json_fields() {
    for format in [Format::Json, Format::Bincode] {
        let bytes = encode(&fixture(), format);
        for length in [0, 1, bytes.len() / 2, bytes.len() - 1] {
            assert!(Certificate::read(&bytes[..length], format, 100_000).is_err());
        }
        let mut trailing = bytes;
        trailing.push(b'!');
        assert!(Certificate::read(trailing.as_slice(), format, 100_000).is_err());
    }
    let bytes = encode(&fixture(), Format::Json);
    let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    value["stores"]["levels"]["rows"][0]["node"]["unexpected"] = true.into();
    let bytes = serde_json::to_vec(&value).unwrap();
    assert!(Certificate::read(bytes.as_slice(), Format::Json, 100_000).is_err());
}
#[test]
fn id_encoding_handles_tags_gaps_and_overflow() {
    let row = Row {
        seq: 10,
        tag: 2,
        node: (),
    };
    assert_eq!(row.id(4), Some(42));
    assert_eq!(row.id(0), None);
    assert_eq!(row.id(2), None);
    assert_eq!(
        Row {
            seq: u64::MAX,
            tag: 0,
            node: ()
        }
        .id(2),
        None
    );
    assert_eq!(
        Row {
            seq: 0,
            tag: 0,
            node: ()
        }
        .id(1),
        Some(0)
    );
}
#[test]
fn codecs_do_not_claim_derivation_validation() {
    let mut cert = fixture();
    cert.rules[0].rule = "unknown-rule".into();
    cert.rules[1].rank = Some(u64::MAX);
    cert.prims = [u32::MAX; 8];
    for format in [Format::Json, Format::Bincode] {
        let bytes = encode(&cert, format);
        assert_eq!(
            Certificate::read(bytes.as_slice(), format, 100_000).unwrap(),
            cert
        );
    }
}
#[test]
fn io_errors_propagate() {
    struct Broken;
    impl std::io::Read for Broken {
        fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("broken reader"))
        }
    }
    impl std::io::Write for Broken {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("broken writer"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    for format in [Format::Json, Format::Bincode] {
        assert!(Certificate::read(Broken, format, 100_000).is_err());
        assert!(fixture().write(Broken, format).is_err());
    }
}

#[test]
fn v1_preserves_explicit_member_kinds_and_recursor_payload() {
    for kind in [
        SlotKind::Inductive,
        SlotKind::Constructor,
        SlotKind::Recursor,
    ] {
        let mut cert = fixture();
        cert.slots.rows[1].node.kind = kind;
        cert.imports[0].recursor_rules = vec![[17; 8], [19; 8]];
        for format in [Format::Json, Format::Bincode] {
            let bytes = encode(&cert, format);
            assert_eq!(
                cert,
                Certificate::read(bytes.as_slice(), format, 100_000).unwrap()
            );
        }
    }
}
