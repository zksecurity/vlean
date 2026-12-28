use super::{
    encode::{encode, Shapes},
    intern::Interner,
    *,
};
use crate::Recorder;
use std::{collections::HashSet, path::PathBuf};
use vlean_cert::{
    ArrayNode, AxiomSet, ExprNode, Expression, ExpressionArray, Field, Fields, Import, Level,
    LevelArray, LevelNode, Row, RuleInstance, Slot as LocalSlot, SlotKind, SlotRole,
    Store as LocalStore, Stores,
};
use vlean_dag::Kind;
use vlean_refcheck::dependencies::Edge;

struct Output(PathBuf);

impl Output {
    fn new(name: &str) -> Self {
        let name = format!("vlean-graph-{name}-{}", std::process::id());
        Self(std::env::temp_dir().join(name))
    }
}

impl Drop for Output {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

type Observed = (Certificate, Vec<RowDependencies>);

fn copy(rows: &[RowDependencies]) -> Vec<RowDependencies> {
    let copy = |row: &RowDependencies| RowDependencies {
        premises: row.premises.clone(),
        imports: row.imports.clone(),
        ..Default::default()
    };
    rows.iter().map(copy).collect()
}

/// Write units with given premises, as the exporter does.
fn write(units: &[Observed], path: &Path) -> Result<Stats> {
    let interner = Interner::new(&std::env::temp_dir(), 1 << 20)?;
    let mut shapes = Shapes::default();
    let mut worker = interner.worker();
    for (i, (cert, premises)) in units.iter().enumerate() {
        let unit = encode(i, cert, copy(premises), &mut shapes)?;
        worker.unit(i, &[], &unit)?;
    }
    worker.finish()?;
    interner.finish(Writer::create(path)?, [7; 32], 2)
}

fn graph(name: &str, units: &[Observed]) -> Result<(Registry, Stats)> {
    let output = Output::new(name);
    let stats = write(units, &output.0)?;
    let registry = Registry::open(&output.0, 1 << 20)?;
    registry.partitions()[0].reader().check()?;
    assert_eq!(registry.stats(), &stats);
    Ok((registry, stats))
}

fn unconnected(cert: Certificate) -> Observed {
    let rows = cert
        .rules
        .iter()
        .map(|_| RowDependencies::default())
        .collect();
    (cert, rows)
}

fn store<T>(providers: u32, rows: Vec<(u64, u32, T)>) -> LocalStore<T> {
    let rows = rows.into_iter();
    LocalStore {
        providers,
        rows: rows
            .map(|(seq, tag, node)| Row { seq, tag, node })
            .collect(),
    }
}

/// Rows out of global order, equal nodes in every store, two private slots
/// with one name. Not a valid derivation.
fn irregular() -> Certificate {
    let level = |node| Level { node, lpb: 0 };
    let expression = |node| Expression {
        node,
        lbr: 0,
        fvb: 0,
        lpb: 0,
        ax: 7,
    };
    let array = |node| ExpressionArray {
        node,
        len: 0,
        lbr: 0,
        fvb: 0,
    };
    let levels = |node| LevelArray {
        node,
        len: 0,
        lpb: 0,
    };
    let slot = |name, role| LocalSlot {
        kind: SlotKind::Axiom,
        u: 0,
        ty: 1,
        value: None,
        name: [name; 8],
        name_components: vec![],
        ax: 3,
        role,
    };
    let constant = |slot| expression(ExprNode::Const { slot, levels: 1 });
    let private = SlotRole::Private { rank: 2 };
    let import = Import {
        slot: 0,
        address: [1; 8],
        info: [2; 8],
        axioms: [3; 8],
        info_fields: Fields::from_integers(&[("u", 0)], &[]),
        recursor_rules: vec![[4; 8]],
        bind_type: true,
        bind_value: false,
    };
    let row = |a: u64, p, e| RuleInstance {
        rule: "get-last".into(),
        fields: Fields::from_integers(&[("a", a), ("p", p), ("e", e), ("i", 0)], &[]),
        rank: None,
    };
    let set = |id| AxiomSet {
        id,
        digest: [9; 8],
        addresses: Some(vec![]),
    };
    Certificate {
        stores: Stores {
            // Ids 4, 6, 1, 3, 5, 7: the first row refers to a later one.
            expressions: store(
                2,
                vec![
                    (
                        2,
                        0,
                        expression(ExprNode::App {
                            function: 1,
                            argument: 3,
                        }),
                    ),
                    (3, 0, constant(2)),
                    (0, 1, expression(ExprNode::Sort { level: 1 })),
                    (1, 1, expression(ExprNode::Sort { level: 1 })),
                    (2, 1, constant(1)),
                    (3, 1, expression(ExprNode::Fvar { level: 0, ty: 3 })),
                ],
            ),
            levels: store(
                1,
                vec![
                    (0, 0, level(LevelNode::Zero)),
                    (1, 0, level(LevelNode::Zero)),
                ],
            ),
            expression_arrays: store(
                1,
                vec![
                    (0, 0, array(ArrayNode::Nil)),
                    (1, 0, array(ArrayNode::Nil)),
                    (
                        9,
                        0,
                        array(ArrayNode::Snoc {
                            prefix: 1,
                            entry: 3,
                        }),
                    ),
                ],
            ),
            level_arrays: store(
                1,
                vec![
                    (0, 0, levels(ArrayNode::Nil)),
                    (1, 0, levels(ArrayNode::Nil)),
                ],
            ),
            axiom_sets: vec![set(7), set(3)],
        },
        slots: store(
            1,
            vec![
                (0, 0, slot(1, SlotRole::Imported)),
                (1, 0, slot(2, private.clone())),
                (2, 0, slot(2, private)),
                (3, 0, slot(1, SlotRole::Imported)),
            ],
        ),
        imports: vec![import],
        exports: vec![3],
        rules: vec![row(9, 1, 3), row(9, 0, 1), row(9, 1, 3)],
        boundary: None,
    }
}

/// Force the last unit to win every first insertion. Revisit the common
/// records on both workers, including hits in a worker's own recent cache.
/// Numbering must still agree with an entirely serial traversal.
#[test]
fn first_insertion_does_not_determine_the_file() -> Result<()> {
    let mut units = Vec::new();
    for i in 0..8 {
        let mut unit = unconnected(irregular());
        unit.0.rules[1].rank = Some(i % 3 + 1);
        if i % 2 == 0 {
            unit.0.rules[1]
                .fields
                .insert("premise_0_rank".into(), Field::Integer(1));
        }
        // A shared mutually recursive pair, and an external consumer.
        for (row, provider) in [(0, 2), (2, 0), (1, 2)] {
            unit.1[row].premises.push(Edge {
                provider,
                premise: None,
            });
        }
        units.push(unit);
    }
    let serial = Output::new("earliest-serial");
    let parallel = Output::new("earliest-parallel");
    let stats = write(&units, &serial.0)?;
    let interner = Interner::new(&std::env::temp_dir(), 1 << 20)?;
    let mut a = (Shapes::default(), interner.worker());
    let mut b = (Shapes::default(), interner.worker());
    for (i, (cert, premises)) in units.iter().enumerate().rev() {
        let (shapes, worker) = if i % 3 == 0 { &mut a } else { &mut b };
        let unit = encode(i, cert, copy(premises), shapes)?;
        worker.unit(i, &[], &unit)?;
    }
    b.1.finish()?;
    a.1.finish()?;
    assert_eq!(
        interner.finish(Writer::create(&parallel.0)?, [7; 32], 3)?,
        stats
    );
    assert_eq!(std::fs::read(&serial.0)?, std::fs::read(&parallel.0)?);
    Ok(())
}

#[test]
fn equal_local_records_and_private_slots_stay_apart() -> Result<()> {
    let cert = irregular();
    let units = [unconnected(cert.clone()), unconnected(cert.clone())];
    let (mut registry, _) = graph("irregular", &units)?;
    let a = registry.read(0, u64::MAX)?;
    let b = registry.read(1, u64::MAX)?;
    assert_eq!(a.certificate, cert);
    assert_eq!(b.certificate, cert);
    assert_eq!(a.rules[0], a.rules[2]);
    assert_ne!(a.rules[0], a.rules[1]);
    assert_eq!((&a.rules, &a.nodes), (&b.rules, &b.nodes));
    // Only the constants of private slots depend on the unit.
    let differ: Vec<_> = (0..6)
        .filter(|&i| a.objects.expressions[i] != b.objects.expressions[i])
        .collect();
    assert_eq!(differ, [1, 4]);
    Ok(())
}

#[test]
fn ranks_and_shapes_separate_rows() -> Result<()> {
    let mut cert = irregular();
    cert.rules[1] = cert.rules[0].clone();
    cert.rules[1].rank = Some(1);
    // A field of another shape.
    let extra = ("premise_0_rank".into(), Field::Integer(1));
    cert.rules[2].fields.extend([extra]);
    let (mut registry, stats) = graph("ranks", &[unconnected(cert.clone())])?;
    assert_eq!(stats.unique_rules, 3);
    let term = registry.read(0, u64::MAX)?;
    assert_eq!(term.certificate, cert);
    assert_eq!(term.rules.iter().collect::<HashSet<_>>().len(), 3);
    let premise: Vec<_> = registry.partitions()[0]
        .shapes()
        .iter()
        .flat_map(|shape| &shape.fields)
        .filter_map(|field| field.premise)
        .collect();
    assert_eq!(premise, [0]);
    Ok(())
}

#[test]
fn equal_rows_with_other_providers_are_other_nodes() -> Result<()> {
    let mut cert = irregular();
    cert.rules[2] = cert.rules[0].clone();
    let edge = |provider| Edge {
        provider,
        premise: Some(1),
    };
    let connected = |provider: usize| {
        let mut rows = unconnected(cert.clone()).1;
        rows[2].premises = vec![
            Edge {
                provider: 1,
                premise: None,
            },
            edge(provider),
        ];
        rows[2].imports = vec![(0, 3)];
        (cert.clone(), rows)
    };
    let units = [connected(0), connected(1), connected(0)];
    let (mut registry, stats) = graph("providers", &units)?;
    let terms = (0..3)
        .map(|i| registry.read(i, u64::MAX))
        .collect::<Result<Vec<_>>>()?;
    assert_eq!((stats.unique_rules, stats.unique_nodes), (2, 4));
    assert_eq!(terms[0].rules, terms[1].rules);
    assert_eq!(terms[0].rules[0], terms[0].rules[2]);
    assert_ne!(terms[0].nodes[0], terms[0].nodes[2]);
    assert_ne!(terms[0].nodes[2], terms[1].nodes[2]);
    assert_eq!(terms[0].nodes, terms[2].nodes);
    let symbol = terms[1].objects.symbols[3];
    let expected = [
        (Slot::Ranked(0), Provider::Import { slot: 3, symbol }),
        (Slot::Ranked(1), Provider::Row(1)),
        (Slot::Structural, Provider::Row(1)),
    ];
    let expected = expected.map(|(slot, provider)| Premise { slot, provider });
    assert_eq!(terms[1].premises.row(2), expected);
    let mut reader = registry.partitions()[0].reader();
    assert_eq!(
        reader.unit_roots(1)?,
        [terms[1].nodes[0], terms[1].nodes[2]]
    );
    Ok(())
}

#[test]
fn rows_that_need_each_other_form_a_group() -> Result<()> {
    let mut cert = irregular();
    let row = cert.rules[0].clone();
    cert.rules = (0..5)
        .map(|rank| RuleInstance {
            rank: Some(rank),
            ..row.clone()
        })
        .collect();
    let mut unit = unconnected(cert);
    // Rows 1 and 3 use each other and row 4, and row 2 uses itself.
    for (row, provider) in [(1, 3), (3, 1), (3, 4), (2, 2), (0, 2)] {
        unit.1[row].premises.push(Edge {
            provider,
            premise: None,
        });
    }
    let again = (unit.0.clone(), copy(&unit.1));
    let (mut registry, stats) = graph("group", &[unit, again])?;
    assert_eq!((stats.unique_nodes, stats.premises), (5, 5));
    let term = registry.read(1, u64::MAX)?;
    let node = |row: usize| term.nodes[row];
    let mut reader = registry.partitions()[0].reader();
    assert_eq!(reader.group(node(1))?, Some(node(1)..node(3) + 1));
    assert_eq!(reader.group(node(2))?, Some(node(2)..node(2) + 1));
    assert_eq!(reader.group(node(0))?, None);
    assert_eq!(reader.unit_roots(0)?, [node(0), node(1)]);
    let providers = |row| {
        let premises = term.premises.row(row).iter();
        premises.map(|p| p.provider).collect::<Vec<_>>()
    };
    assert_eq!(providers(1), [Provider::Row(3)]);
    assert_eq!(providers(3), [Provider::Row(1), Provider::Row(4)]);
    assert_eq!(providers(2), [Provider::Row(2)]);
    Ok(())
}

#[test]
fn a_flag_selects_the_kind_of_other_operands() -> Result<()> {
    let mut cert = irregular();
    let schema = vlean_cert::schema::catalog()
        .rule("np-apps-phapp-step")
        .unwrap();
    let row = |ok: u64| RuleInstance {
        rule: schema.rule.clone(),
        fields: schema
            .fields
            .iter()
            .map(|(name, ty)| {
                use vlean_cert::schema::FieldType::*;
                let value = match (name.as_str(), ty) {
                    ("ok", _) => ok,
                    ("c", _) => 3 * ok,
                    ("us", _) => ok,
                    (_, Digest | Digests) => panic!("unexpected digest"),
                    (_, AxiomSet) => 7,
                    _ => 1,
                };
                (name.clone(), Field::Integer(value))
            })
            .collect(),
        rank: None,
    };
    cert.rules = vec![row(0), row(1)];
    let (mut registry, _) = graph("flag", &[unconnected(cert.clone())])?;
    assert_eq!(registry.read(0, u64::MAX)?.certificate, cert);
    let kinds: Vec<_> = registry.partitions()[0]
        .shapes()
        .iter()
        .map(|shape| {
            let kind = |name| shape.fields.iter().find(|f| f.name == name).unwrap().kind;
            [kind("c"), kind("us")]
        })
        .collect();
    assert_eq!(
        kinds,
        [
            [Kind::Natural, Kind::Natural],
            [Kind::Slot, Kind::LevelArray]
        ]
    );
    Ok(())
}

#[test]
fn malformed_input_is_an_error() {
    let edits: [fn(&mut Certificate); 7] = [
        |c| c.stores.expressions.rows[0].tag = 2,
        |c| c.stores.levels.rows[1].seq = 0,
        |c| c.stores.expressions.rows[5].node.node = ExprNode::Fvar { level: 0, ty: 7 },
        |c| c.slots.rows[0].node.ax = 8,
        |c| c.rules[0].rule = "unknown".into(),
        |c| {
            c.rules[0].fields.insert("e".into(), Field::Digest([0; 8]));
        },
        |c| {
            c.rules[0].fields.insert("extra".into(), Field::Integer(0));
        },
    ];
    let output = Output::new("malformed");
    for edit in edits {
        let mut cert = irregular();
        edit(&mut cert);
        assert!(write(&[unconnected(cert)], &output.0).is_err());
    }
    let mut unit = unconnected(irregular());
    unit.1[0].imports = vec![(0, 99)];
    assert!(write(&[unit], &output.0).is_err());
}

/// The rows reachable from the admission are enough to replay it, so the
/// recorded edges miss nothing that this kind of unit relies on.
#[test]
fn premises_of_a_declaration_are_complete() -> Result<()> {
    let input = include_bytes!("../../../../tests/lean/InitSelected.ndjson");
    let (recorder, _) = Recorder::load(&input[..])?;
    let output = Output::new("complete");
    recorder.export(&output.0, 2)?;
    let mut registry = Registry::open(&output.0, 1 << 24)?;
    let mut checked = 0;
    for i in 0..registry.roots().len() {
        let term = registry.read(i, u64::MAX)?;
        let mut cert = term.certificate;
        let is_root = |row: &RuleInstance| vlean_cert::schema::is_point_admission(&row.rule);
        let mut stack: Vec<_> = (0..cert.rules.len())
            .filter(|&row| is_root(&cert.rules[row]))
            .collect();
        if stack.len() != 1 {
            continue;
        }
        let mut needed = vec![false; cert.rules.len()];
        while let Some(row) = stack.pop() {
            if !std::mem::replace(&mut needed[row], true) {
                stack.extend(
                    term.premises
                        .row(row)
                        .iter()
                        .filter_map(|p| match p.provider {
                            Provider::Row(row) => Some(row),
                            Provider::Import { .. } => None,
                        }),
                );
            }
        }
        let expected = vlean_refcheck::check(&cert)?.exports;
        let mut keep = needed.iter();
        cert.rules.retain(|_| *keep.next().unwrap());
        assert_eq!(vlean_refcheck::check(&cert)?.exports, expected);
        checked += 1;
    }
    assert!(checked > 0);
    Ok(())
}
