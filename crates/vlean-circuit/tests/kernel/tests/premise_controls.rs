//! Replay honest rule witnesses and perturb their branch selections and authenticated reads.
use super::*;
use nested::{Expect, Mutations};
use quotient::set;
use vlean_circuit::air::{Bus, Cell, Column, E};

#[path = "../../../../vlean-trace/tests/support/string_axiom.rs"]
mod string_axiom;

const FAMILY_DOMAINS: &str =
    include_str!("../../../../vlean-trace/tests/inputs/family-domains.ndjson");

#[test]
fn opened_domains_require_their_own_sort_checks() {
    let m = Mutations::new();
    for (name, premise, condition) in [
        ("AnnotatedField.rec", 3, "X"),
        ("VecLike.rec", 5, "index_domain"),
        ("LeftIndex.rec", 5, "index_domain"),
    ] {
        let mut cert = control(&m, INDUCTIVES, name);
        let field = format!("premise_{premise}_rank");
        let step = with_field(&mut cert, "open-tele-snoc", &field);
        if condition == "X" {
            assert_ne!(number(step, "A"), number(step, "X"));
        } else {
            assert_eq!(number(step, condition), 1);
        }
        assert_ne!(number(step, &field), 0);
        set(step, &field, 0);
        reject(
            &m,
            &cert,
            &format!("premise {premise} Check"),
            Expect::Bus(Bus::Check),
            name,
        );
    }
}

#[test]
fn a_converted_shared_parameter_needs_its_own_sort_check() {
    let m = Mutations::new();
    let mut cert = control(&m, INDUCTIVES, "ConvRight.rec");
    let step = cert
        .rules
        .iter_mut()
        .find(|row| {
            row.rule == "open-tele-snoc"
                && number(row, "shared") == 1
                && number(row, "A") != number(row, "X")
        })
        .expect("converted shared parameter");
    assert_ne!(number(step, "premise_3_rank"), 0);
    set(step, "premise_3_rank", 0);
    reject(
        &m,
        &cert,
        "premise 3 Check",
        Expect::Bus(Bus::Check),
        "typing of the changed annotation on a shared binder",
    );
}

#[test]
fn former_index_checks_cannot_be_disabled_or_delayed() {
    let m = Mutations::new();
    let good = control(&m, INDUCTIVES, "VecLike.rec");
    for (field, advance, expected, buses) in [
        ("index_domain", 0, -1, &[Bus::Check][..]),
        ("index_start", 1, 1, &[Bus::OpenTele][..]),
    ] {
        let mut bad = good.clone();
        let step = bad
            .rules
            .iter_mut()
            .find(|row| row.rule == "open-tele-snoc" && number(row, "index_domain") == 1)
            .unwrap();
        let rank = step.rank.unwrap();
        set(step, field, advance * (number(step, field) + 1));
        if field == "index_domain" {
            step.fields.remove("premise_5_rank");
            step.fields.remove("premise_6_rank");
        }
        let traces = m.traces(&bad);
        assert_row_residuals(
            &m,
            &traces,
            "open-tele-snoc",
            &[("rank", rank)],
            &[F::from_i32(expected)],
        );
        let err = vlean_refcheck::check(&bad).unwrap_err().to_string();
        assert!(
            err.contains(if field == "index_domain" {
                "wrong former index position"
            } else {
                "premise 0 OpenTele"
            }),
            "{field}: {err}"
        );
        reject_exact(&m, &traces, &["group-telescope"], buses, field);
    }
}

#[test]
fn opened_domain_types_must_reduce_to_sorts() {
    let m = Mutations::new();
    for (name, premise) in [("AliasIndex.rec", 4), ("PlainAliasIndex.rec", 6)] {
        let mut cert = control(&m, FAMILY_DOMAINS, name);
        let field = format!("premise_{premise}_rank");
        let step = with_field(&mut cert, "open-tele-snoc", &field);
        assert_ne!(number(step, &field), 0);
        set(step, &field, 0);
        reject(
            &m,
            &cert,
            &format!("premise {premise} Red"),
            Expect::Bus(Bus::Red),
            "domain typing without its sort reduction",
        );
    }
}

#[test]
fn lift_admission_reads_the_constructor_type() {
    let m = Mutations::new();
    let mut cert = emit(quotient::PACKAGE, &["Quot", "Quot.mk", "Quot.lift"]);
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    let step = with_field(&mut cert, "adm-quot-lift", "premise_2_rank");
    assert_ne!(number(step, "premise_2_rank"), 0);
    set(step, "premise_2_rank", 0);
    reject(
        &m,
        &cert,
        "premise 2 ConstType",
        Expect::Bus(Bus::ConstType),
        "Quot.mk is present but its type was not read",
    );
}

#[test]
fn lift_admission_rejects_the_quotient_type_as_constructor() {
    let m = Mutations::new();
    let mut cert = emit(quotient::PACKAGE, &["Quot", "Quot.mk", "Quot.lift"]);
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    let quotient = nested::slot_named(&cert, "Quot") as u64;
    let rank = cert.slots.rows[quotient as usize]
        .node
        .role
        .admission_rank()
        .unwrap();
    let step = with_field(&mut cert, "adm-quot-lift", "k");
    set(step, "k", quotient);
    // Supply the genuine ConstType for the wrong slot. Only its kind and pin disagree.
    set(step, "premise_2_rank", rank);
    let traces = m.traces(&cert);
    assert_row_residuals(&m, &traces, "adm-quot-lift", &[], &[-F::ONE]);
    assert!(vlean_refcheck::check(&cert).is_err());
    reject_exact(
        &m,
        &traces,
        &[m.circuit
            .air_name(m.circuit.locate("adm-quot-lift").unwrap().0)
            .unwrap()],
        &[Bus::Address],
        "Quot.lift constructor kind and address",
    );
}

#[test]
fn generated_family_equations_require_closing_and_universe_instantiation() {
    let m = Mutations::new();
    let good = control(&m, INDUCTIVES, "BranchPair.rec");
    let ctor = good.rules.iter().find(|r| r.rule == "family-ctor").unwrap();
    let rhs = number(ctor, "rhs");
    let check = good
        .rules
        .iter()
        .find(|r| r.rule == "recursor-rule" && number(r, "rhs") == rhs && r.rank == ctor.rank)
        .unwrap();
    for (rule, fields, bus, reason) in [
        (
            "close-lam-snoc",
            [
                ("e", number(ctor, "rhs_tail")),
                ("xs", number(ctor, "rhs_binders")),
                ("out", rhs),
            ],
            Bus::CloseLam,
            "CloseLam",
        ),
        (
            "linsts-lam",
            [
                ("e", rhs),
                (
                    "us",
                    match good.stores.expressions.rows[number(check, "rec") as usize]
                        .node
                        .node
                    {
                        ExprNode::Const { levels, .. } => levels,
                        _ => panic!("recursor is not a constant"),
                    },
                ),
                ("e_prime", number(check, "rhs_shifted")),
            ],
            Bus::LInstS,
            "LInstS",
        ),
    ] {
        let mut cert = good.clone();
        cert.rules.retain(|r| {
            r.rule != rule || !fields.iter().all(|&(key, value)| number(r, key) == value)
        });
        assert_eq!(cert.rules.len() + 1, good.rules.len());
        reject(&m, &cert, reason, Expect::Bus(bus), rule);
    }
}

#[test]
fn recursive_fields_are_separated_from_later_domains_and_result_indices() {
    let m = Mutations::new();
    for (name, rule, fields, subject) in [
        (
            "BranchPair.rec",
            "family-hyps-rec",
            "previous_recursive_fields",
            "subject",
        ),
        (
            "VecLike.rec",
            "family-ctor",
            "recursive_fields",
            "result_indices",
        ),
    ] {
        let mut cert = control(&m, INDUCTIVES, name);
        let step = cert
            .rules
            .iter()
            .find(|row| row.rule == rule && number(row, fields) != 0 && number(row, subject) != 0)
            .unwrap();
        let (fields, subject) = (number(step, fields), number(step, subject));
        let len = cert.rules.len();
        cert.rules.retain(|row| {
            !(row.rule == "locals-array-absent"
                && number(row, "locals") == fields
                && number(row, "xs") == subject)
        });
        assert_eq!(cert.rules.len() + 1, len);
        reject(
            &m,
            &cert,
            "missing structural premise LocalsArrayAbsent",
            Expect::Bus(Bus::LocalsArrayAbsent),
            name,
        );
    }
}

#[test]
fn a_local_cannot_provide_its_own_absence() {
    let m = Mutations::new();
    let mut cert = control(&m, FAMILY_DOMAINS, "FieldOrder.rec");
    let (row, level) = cert
        .rules
        .iter()
        .enumerate()
        .find_map(|(i, r)| {
            if r.rule != "local-absent" {
                return None;
            }
            let e = &cert.stores.expressions.rows[number(r, "e") as usize].node;
            if let ExprNode::Fvar { level, .. } = e.node {
                assert_ne!(level, number(r, "d"));
                Some((i, level))
            } else {
                None
            }
        })
        .unwrap();
    set(&mut cert.rules[row], "d", level);
    let err = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        err.contains("recursive field occurs in walked telescope"),
        "{err}"
    );
    reject_exact(
        &m,
        &m.traces(&cert),
        &["group-local-absence"],
        &[Bus::LocalAbsent],
        "claiming a syntactic occurrence is absent",
    );
}

const CONVERSIONS: &str = include_str!("../../../../vlean-trace/tests/inputs/conversions.ndjson");
const AND: &str = include_str!("../../../../../tests/lean/InitRecorderFailures.ndjson");
const RESIDUAL: &str = include_str!("../../../../../tests/lean/NatGuardResidual.ndjson");
const ROUTES: &str = include_str!("../../../../vlean-trace/tests/inputs/premise-routes.ndjson");

const IOTA: &[(&str, &str, &str, usize)] = &[
    (INDUCTIVES, "computedValue", "red-iota", 2),
    (CONVERSIONS, "indexConversion", "red-iota-succ", 3),
    (string::SOURCE, "stringIota", "red-iota-string", 4),
    (INDUCTIVES, "computedFromPackage", "red-iota-eta", 4),
    (CONVERSIONS, "literalK", "red-iota-k", 5),
];
const IOTA_CERTIFICATE: &[(&str, &str, &str, usize)] = &[
    (CONVERSIONS, "orBeta", "red-iota", 2),
    (ROUTES, "certificateEta", "red-iota-eta", 4),
];

// These literal recursor certificates cover both constructor-certificate and
// former-positivity alternatives on NatGuards.lean/iotaSucc and
// Step6String.lean/stringIota. Each is replayed and checked by the production AIR.
struct LiteralCertificates {
    rule: &'static str,
    first: usize,
    certificate: Certificate,
    positive: Certificate,
}

fn literal_certificates() -> &'static [LiteralCertificates] {
    static CERTIFICATES: std::sync::OnceLock<Vec<LiteralCertificates>> = std::sync::OnceLock::new();
    CERTIFICATES.get_or_init(|| {
        [
            (
                "red-iota-succ",
                include_str!("../../../../../tests/lean/NatGuards.ndjson"),
                "iotaSucc",
                3,
            ),
            ("red-iota-string", string::SOURCE, "stringIota", 4),
        ]
        .into_iter()
        .map(|(rule, source, name, first)| {
            let (env, decls, mut importer) = env::load_with_import(Cursor::new(source)).unwrap();
            let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
            let certificate =
                vlean_trace::certificate::emit_selected_preferring_literal_iota_certificates(
                    env,
                    decls,
                    boundary,
                    &[name.to_owned()],
                )
                .unwrap();
            LiteralCertificates {
                rule,
                first,
                certificate,
                positive: emit(source, &[name]),
            }
        })
        .collect()
    })
}

#[test]
fn literal_recursor_alternatives_are_generated_from_kernel_inputs() {
    let m = Mutations::new();
    for case in literal_certificates() {
        for (route, cert) in [(1, &case.certificate), (0, &case.positive)] {
            vlean_refcheck::check(cert).unwrap();
            m.honest(cert);
            let row = cert.rules.iter().find(|r| r.rule == case.rule).unwrap();
            assert_eq!(number(row, "certificate"), route, "{}", case.rule);
            if route == 1 {
                let family = number(row, "family_slot");
                assert!(
                    !cert
                        .rules
                        .iter()
                        .any(|r| r.rule == "former-positive" && number(r, "c") == family),
                    "{}: the forced route must not leave an unused former proof",
                    case.rule
                );
            }
        }
    }
}

pub(super) fn reject_exact(
    m: &Mutations,
    traces: &Traces,
    airs: &[&str],
    buses: &[Bus],
    label: &str,
) {
    assert_eq!(
        m.failing_airs(traces),
        airs.iter().map(|name| name.to_string()).collect(),
        "{label}: AIR equations"
    );
    assert_eq!(
        m.unbalanced_buses(traces),
        buses.iter().map(|bus| bus.index()).collect(),
        "{label}: unbalanced buses"
    );
    reject_trace(&m.engine, &m.circuit, traces, label);
}

/// Inspect the active production row, separately from any failed bus interactions.
fn assert_row_residuals(
    m: &Mutations,
    traces: &Traces,
    rule: &str,
    inputs: &[(&str, u64)],
    expected: &[F],
) {
    use p3_field::PrimeField32;
    use vlean_prove::kernel::interactions::eval_all;

    let (air, rows) = rule_rows(&m.circuit, traces, rule);
    let matrix = &traces[air].as_ref().unwrap().matrix;
    let matching = rows
        .into_iter()
        .map(|i| &matrix.values[i * matrix.width..(i + 1) * matrix.width])
        .filter(|cells| {
            inputs
                .iter()
                .all(|&(key, n)| cells[witness_column(&m.circuit, rule, key)] == F::from_u64(n))
        })
        .collect::<Vec<_>>();
    let dag = &m.vk.inner.per_air[air].symbolic_constraints.constraints;
    let matching = matching
        .into_iter()
        .filter(|row| {
            let values = eval_all(&dag.nodes, row, row, &[], false, false);
            dag.constraint_idx.iter().any(|&i| values[i] != F::ZERO)
        })
        .collect::<Vec<_>>();
    let [row] = matching.as_slice() else {
        panic!(
            "{rule} {inputs:?}: expected one failing row, found {}",
            matching.len()
        );
    };
    let values = eval_all(&dag.nodes, row, row, &[], false, false);
    let mut failed = dag
        .constraint_idx
        .iter()
        .map(|&i| values[i])
        .filter(|&v| v != F::ZERO)
        .collect::<Vec<_>>();
    failed.sort_by_key(F::as_canonical_u32);
    let mut expected = expected.to_vec();
    expected.sort_by_key(F::as_canonical_u32);
    assert_eq!(failed, expected, "{rule} {inputs:?}: local equations");
}

fn assert_rule_inputs(circuit: &KernelCircuit, instance: &RuleInstance, cells: &[F]) {
    let get = |column| cells[witness_column(circuit, &instance.rule, column)];
    if let Some(rank) = instance.rank {
        assert_eq!(get("rank"), F::from_u64(rank), "{} rank", instance.rule);
    }
    for (field, value) in &instance.fields {
        let Field::Integer(value) = *value else {
            panic!("expected numeric rule input")
        };
        assert_eq!(get(field), F::from_u64(value), "{}.{field}", instance.rule);
    }
}

fn control(m: &Mutations, source: &str, name: &str) -> Certificate {
    let cert = emit(source, &[name]);
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    cert
}

fn with_field<'a>(cert: &'a mut Certificate, rule: &str, field: &str) -> &'a mut RuleInstance {
    cert.rules
        .iter_mut()
        .find(|r| r.rule == rule && r.fields.contains_key(field))
        .unwrap_or_else(|| panic!("missing {rule}.{field}"))
}

fn reject(m: &Mutations, cert: &Certificate, reason: &str, expected: Expect, label: &str) {
    let error = vlean_refcheck::check(cert).expect_err(label).to_string();
    assert!(error.contains(reason), "{label}: {error}");
    let traces = m.traces(cert);
    match expected {
        Expect::Bus(bus) => reject_exact(m, &traces, &[], &[bus], label),
        Expect::Air(air) => reject_exact(m, &traces, &[air], &[], label),
    }
}

fn relabel(row: &mut RuleInstance, name: &str, omitted: &[&str]) {
    row.rule = name.into();
    for field in omitted {
        row.fields.remove(*field);
    }
}

fn local(row: &[F], e: &E) -> F {
    e.eval(|cell| match cell {
        Cell::Local(i) => row[i],
        _ => panic!("expected row-local rule"),
    })
}

#[test]
fn lambda_compares_the_types_of_the_two_checked_bodies() {
    let m = Mutations::new();
    let cert = control(&m, CONVERSIONS, "lambdaConversion");
    let mut bad = cert.clone();
    let r = with_field(&mut bad, "defeq-lam", "premise_4_rank");
    let v = number(r, "V");
    assert_ne!(number(r, "U"), v);
    set(r, "U", v);
    r.fields.remove("premise_4_rank");
    reject(
        &m,
        &bad,
        "premise 2 Check",
        Expect::Bus(Bus::Check),
        "defeq-lam left body at V",
    );

    let mut bad = cert.clone();
    let r = with_field(&mut bad, "defeq-lam", "premise_4_rank");
    let left = number(r, "premise_2_rank");
    let right = number(r, "premise_3_rank");
    assert_ne!(left, right);
    set(r, "premise_2_rank", right);
    set(r, "premise_3_rank", left);
    reject(
        &m,
        &bad,
        "premise 2 Check",
        Expect::Bus(Bus::Check),
        "defeq-lam exchanged body checks",
    );

    // The certificate has no field for this selector. Change its zero-test witness
    // directly and fill the downstream product columns for the disabled branch.
    let mut traces = m.traces(&cert);
    force_equal(&m, &mut traces, "defeq-lam", "s_prime", "t_prime");
    reject_exact(
        &m,
        &traces,
        &["defeq-lam"],
        &[Bus::Check, Bus::DefEq, Bus::Range, Bus::Range12],
        "defeq-lam different bodies with equality gate set",
    );
}

fn force_equal(m: &Mutations, traces: &mut Traces, rule: &str, lhs: &str, rhs: &str) {
    use vlean_prove::kernel::GroupWitness;
    let (air, rows) = rule_rows(&m.circuit, traces, rule);
    let [index] = rows.as_slice() else {
        panic!("{rule}: expected one consumer row")
    };
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let cells = &mut matrix.values[index * matrix.width..(index + 1) * matrix.width];
    let (spec, group) = match &m.circuit.tables()[air - IMPORTS_AIR] {
        vlean_circuit::Table::Single(spec) => (spec.as_ref(), None),
        vlean_circuit::Table::Group(group) => {
            let member = m.circuit.locate(rule).unwrap().1.unwrap();
            (&group.members()[member], Some((group, member)))
        }
    };
    let mut row = match group {
        Some((group, member)) => group
            .member_columns(member)
            .iter()
            .map(|&i| cells[i])
            .collect::<Vec<_>>(),
        None => cells.to_vec(),
    };
    let mut layout = spec.clone();
    let difference = layout.input(lhs) - layout.input(rhs);
    let delta = local(&row, &difference);
    assert_ne!(delta, F::ZERO, "{rule}: subjects differ");
    let mut flipped = (0, 0);
    for (i, column) in spec.columns().iter().enumerate() {
        match column {
            Column::Zero(e) if e == &difference => {
                row[i] = F::ONE;
                flipped.0 += 1;
            }
            Column::Inverse(e) if e == &difference => {
                row[i] = F::ZERO;
                flipped.1 += 1;
            }
            Column::Product(a, b) => row[i] = local(&row, a) * local(&row, b),
            _ => (),
        }
    }
    assert_eq!(flipped, (1, 1), "{rule}");
    if let Some((group, member)) = group {
        cells.copy_from_slice(&group.place(member, &row));
    } else {
        cells.copy_from_slice(&row);
    }
    let dag = &m.vk.inner.per_air[air].symbolic_constraints.constraints;
    let values =
        vlean_prove::kernel::interactions::eval_all(&dag.nodes, cells, cells, &[], false, false);
    let failed: Vec<_> = dag
        .constraint_idx
        .iter()
        .map(|&i| values[i])
        .filter(|&v| v != F::ZERO)
        .collect();
    // The failed equation is (lhs - rhs) * zero = 0.
    assert_eq!(failed, [delta], "{rule} optional equality gate");
}

#[test]
fn constructor_walk_checks_each_argument_at_its_own_type() {
    let m = Mutations::new();
    let cert = control(&m, CONVERSIONS, "fieldConversion");
    for (all, change_start) in [(false, false), (true, false), (true, true)] {
        let mut bad = cert.clone();
        let omitted = ["T", "premise_1_rank", "premise_2_rank"];
        if all {
            for r in &mut bad.rules {
                if r.rule == "peel-checked" {
                    relabel(r, "peel-step", &omitted);
                }
                if change_start && r.rule == "peel-start" {
                    set(r, "checked", 0);
                }
            }
        } else {
            relabel(
                with_field(&mut bad, "peel-checked", "premise_2_rank"),
                "peel-step",
                &omitted,
            );
        }
        reject(
            &m,
            &bad,
            "PeelArgs(",
            Expect::Bus(Bus::PeelArgs),
            &format!("peel-checked relabel all={all}, start={change_start}"),
        );
    }
    let mut bad = cert;
    let r = with_field(&mut bad, "peel-checked", "premise_2_rank");
    let a = number(r, "A");
    assert_ne!(number(r, "T"), a);
    set(r, "T", a);
    r.fields.remove("premise_2_rank");
    reject(
        &m,
        &bad,
        "premise 1 Check",
        Expect::Bus(Bus::Check),
        "peel-checked argument typed at A",
    );
}

fn instance(name: &str, fields: &[(&str, u64)], rank: Option<u64>) -> RuleInstance {
    RuleInstance {
        rule: name.into(),
        fields: fields
            .iter()
            .map(|&(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank,
    }
}

/// Add valid PiTail rows for up to `limit` binders of this actual telescope.
fn supply_pi_tail(cert: &mut Certificate, start: u64, limit: u64) -> (u64, u64) {
    let mut tail = start;
    let mut binders = vec![];
    for _ in 0..limit {
        let ExprNode::Pi { body, .. } = cert.stores.expressions.rows[tail as usize].node.node
        else {
            break;
        };
        binders.push((tail, body));
        tail = body;
    }
    cert.rules
        .push(instance("pi-tail-nil", &[("t", tail)], None));
    for (i, &(t, body)) in binders.iter().rev().enumerate() {
        cert.rules.push(instance(
            "pi-tail-step",
            &[
                ("t", t),
                ("body", body),
                ("tail", tail),
                ("n", i as u64 + 1),
            ],
            None,
        ));
    }
    (binders.len() as u64, tail)
}

fn family_tail(cert: &mut Certificate, family: u64) -> [(&'static str, u64); 3] {
    let (depth, tail) = supply_pi_tail(cert, cert.slots.rows[family as usize].node.ty, u64::MAX);
    let ExprNode::Sort { level } = cert.stores.expressions.rows[tail as usize].node.node else {
        panic!("family telescope must end in a sort")
    };
    [("depth", depth), ("tail", tail), ("l", level)]
}

#[test]
fn iota_requires_the_pi_tail_through_the_major_binder() {
    let m = Mutations::new();
    for &(source, name, rule, _) in IOTA {
        let mut cert = control(&m, source, name);
        let i = cert.rules.iter().position(|r| r.rule == rule).unwrap();
        let r = &cert.rules[i];
        let ty = cert.slots.rows[number(r, "r") as usize].node.ty;
        let depth = cert.stores.expression_arrays.rows[number(r, "through_major") as usize]
            .node
            .len;
        let (short, tail) = supply_pi_tail(&mut cert, ty, depth - 1);
        assert_eq!(short + 1, depth);
        assert_ne!(number(&cert.rules[i], "rec_tail"), tail);
        vlean_refcheck::check(&cert).unwrap();
        m.honest(&cert);
        set(&mut cert.rules[i], "rec_tail", tail);
        let label = format!("{rule} tail stops before the major");
        let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(
            error.contains("missing structural premise PiTail"),
            "{label}: {error}"
        );
        reject_exact(&m, &m.traces(&cert), &[], &[Bus::PiTail], &label);
    }
}

#[test]
fn iota_selectors_require_the_provider_for_the_chosen_route() {
    let m = Mutations::new();
    for &(source, name, rule, first) in IOTA
        .iter()
        .filter(|case| case.2 != "red-iota-k")
        .chain(IOTA_CERTIFICATE)
    {
        let mut cert = control(&m, source, name);
        let r = with_field(&mut cert, rule, "certificate");
        let route = number(r, "certificate");
        set(r, "certificate", 1 - route);
        let (bus, premise) = if route == 0 {
            (Bus::IotaCertificate, "IotaCertificate")
        } else {
            (Bus::FormerPositive, "FormerPositive")
        };
        let label = format!("{rule} certificate {route} -> {}", 1 - route);
        let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(
            error.contains(&format!("premise {} {premise}", first + 2)),
            "{label}: {error}"
        );
        reject_exact(&m, &m.traces(&cert), &[], &[bus], &label);
    }
}

#[test]
fn prop_families_require_the_constructor_or_field_certificate() {
    let m = Mutations::new();
    let mut bad = control(&m, CONVERSIONS, "orBeta");
    let r = with_field(&mut bad, "red-iota", "certificate");
    assert_eq!(number(r, "certificate"), 1);
    let family = number(r, "family_slot");
    set(r, "certificate", 0);
    reject(
        &m,
        &bad,
        "premise 4 FormerPositive",
        Expect::Bus(Bus::FormerPositive),
        "red-iota positive route on Or",
    );
    let mut fields = family_tail(&mut bad, family).to_vec();
    fields.extend([("c", family), ("premise_0_rank", 0)]);
    bad.rules
        .push(instance("former-positive", &fields, Some(1)));
    set(
        with_field(&mut bad, "red-iota", "certificate"),
        "premise_4_rank",
        1,
    );
    reject(
        &m,
        &bad,
        "Pos(0)",
        Expect::Bus(Bus::Pos),
        "former-positive on Or",
    );

    let mut bad = control(&m, INDUCTIVES, "ProofPackage.identity");
    let i = bad
        .rules
        .iter()
        .position(|r| r.rule == "projection-guard-fields")
        .unwrap();
    let r = &bad.rules[i];
    let family = number(r, "c");
    let mut fields = ["c", "k", "us", "np", "i"]
        .map(|k| (k, number(r, k)))
        .to_vec();
    fields.extend(family_tail(&mut bad, family));
    bad.rules[i] = instance("projection-guard-former", &fields, bad.rules[i].rank);
    reject(
        &m,
        &bad,
        "declared family sort is zero",
        Expect::Air("projection-guard-former"),
        "projection-guard-former on ProofPackage",
    );
}

#[test]
fn quotient_at_prop_checks_the_representative() {
    let m = Mutations::new();
    let cert = control(&m, CONVERSIONS, "quotientConversion");
    for skip_check in [false, true] {
        let mut bad = cert.clone();
        let r = with_field(&mut bad, "red-quot-lift", "premise_7_rank");
        assert_eq!(number(r, "check_rep"), 1);
        let alpha = number(r, "alpha");
        assert_ne!(alpha, number(r, "rep_type"));
        set(r, "rep_type", alpha);
        r.fields.remove("premise_7_rank");
        let (reason, bus) = if skip_check {
            set(r, "check_rep", 0);
            r.fields.remove("premise_6_rank");
            ("Pos(0)", Bus::Pos)
        } else {
            ("premise 6 Check", Bus::Check)
        };
        reject(
            &m,
            &bad,
            reason,
            Expect::Bus(bus),
            &format!("red-quot-lift representative at alpha, skip check={skip_check}"),
        );
    }
}

#[test]
fn quotient_type_conversion_cannot_be_disabled_for_distinct_types() {
    let m = Mutations::new();
    let cert = control(&m, CONVERSIONS, "quotientConversion");
    let mut traces = m.traces(&cert);
    force_equal(&m, &mut traces, "red-quot-lift", "rep_type", "alpha");
    reject_exact(
        &m,
        &traces,
        &["group-quotient"],
        &[Bus::DefEq, Bus::Range, Bus::Range12],
        "red-quot-lift unequal representative and carrier",
    );
}

#[test]
fn a_string_literal_requires_an_axiom_free_local_char_of_nat() {
    let m = Mutations::new();
    let source = string_axiom::string_export_with_axiom(string::SOURCE);
    let admitted = ["charProofAxiom", "Char.ofNat._proof_1", "Char.ofNat"];
    let cert = emit(&source, &admitted);
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    let honest = emit(
        string::SOURCE,
        &["Char.ofNat._proof_1", "Char.ofNat", "stringEmptyEq"],
    );
    let local = honest
        .rules
        .iter()
        .find(|r| r.rule == "check-string")
        .unwrap();
    let rank = number(local, "premise_6_rank");
    let slot = &honest.slots.rows[number(local, "char_of_nat") as usize].node;
    assert!(rank > 0);
    assert_eq!(slot.role.admission_rank(), Some(rank));
    assert_eq!(
        honest
            .stores
            .axiom_sets
            .iter()
            .find(|set| set.id == slot.ax)
            .unwrap()
            .digest,
        hash::to_u32s(&vlean_circuit::axiom::empty())
    );
    vlean_refcheck::check(&honest).unwrap();
    m.honest(&honest);
    let mut names = admitted.to_vec();
    names.push("stringEmptyEq");
    let cert = emit(&source, &names);
    let r = cert
        .rules
        .iter()
        .find(|r| r.rule == "check-string")
        .unwrap();
    let q = number(r, "premise_6_rank");
    let slot = &cert.slots.rows[number(r, "char_of_nat") as usize].node;
    assert!(q > 0);
    assert_eq!(slot.role.admission_rank(), Some(q));
    reject(
        &m,
        &cert,
        "implicit literal pin has a nonempty axiom set",
        Expect::Air("check-string"),
        "check-string locally admitted Char.ofNat",
    );
}

#[test]
fn indexed_results_and_dependent_fields_select_their_required_rows() {
    let m = Mutations::new();
    for (source, name, from, to, omitted, reason, airs, buses) in [
        (
            CONVERSIONS,
            "indexConversion",
            "iota-certificate-indexed",
            "iota-certificate",
            &[
                "residual_head",
                "residual_args",
                "residual_params",
                "residual_indices",
                "premise_5_rank",
            ][..],
            "index comparison presence",
            &["iota-certificate"][..],
            &[][..],
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "field-prefix-proof",
            "field-prefix-independent",
            &["S", "sort", "l", "premise_1_rank", "premise_2_rank"],
            "later field depends",
            &["field-prefix-independent"],
            &[],
        ),
        (
            AND,
            "And.right",
            "field-prefix-independent",
            "field-prefix-param",
            &[],
            "expected a parameter binder",
            &[],
            &[Bus::Range12],
        ),
    ] {
        let mut bad = control(&m, source, name);
        relabel(
            bad.rules.iter_mut().find(|r| r.rule == from).unwrap(),
            to,
            omitted,
        );
        let label = format!("{name}: {from} as {to}");
        let error = vlean_refcheck::check(&bad).unwrap_err().to_string();
        assert!(error.contains(reason), "{label}: {error}");
        reject_exact(&m, &m.traces(&bad), airs, buses, &label);
    }
}

#[test]
fn an_unused_parameter_cannot_be_walked_as_a_field() {
    let m = Mutations::new();
    let mut cert = control(&m, AND, "And.right");
    let prop = cert
        .stores
        .expressions
        .rows
        .iter()
        .find(|row| {
            matches!(row.node.node, ExprNode::Sort { level }
            if cert.stores.levels.rows[level as usize].node.node == LevelNode::Zero)
        })
        .unwrap()
        .seq;
    let template = cert.stores.expressions.rows[prop as usize].node.clone();
    let raw = cert.stores.expressions.rows.len() as u64;
    let z = raw + 1;
    // An actual constructor parameter occurs in the result family. Use an
    // unused binder here so independence holds and only the depth check fails.
    assert_eq!(cert.stores.expressions.providers, 1);
    for (node, fvb) in [
        (
            ExprNode::Pi {
                domain: prop,
                body: prop,
            },
            0,
        ),
        (ExprNode::Fvar { level: 0, ty: prop }, 1),
    ] {
        let seq = cert.stores.expressions.rows.len() as u64;
        cert.stores.expressions.rows.push(Row {
            seq,
            tag: 0,
            node: vlean_cert::Expression {
                node,
                fvb,
                ..template.clone()
            },
        });
    }
    let args = quotient::snoc(&mut cert, 0, z);
    let rank = cert.rules.iter().filter_map(|r| r.rank).max().unwrap() + 1;
    cert.rules.push(instance(
        "field-prefix-start",
        &[("raw", raw), ("np", 1)],
        Some(rank),
    ));
    cert.rules.push(instance(
        "inst-skip",
        &[("e", prop), ("s", args), ("k", 0)],
        None,
    ));
    cert.rules.push(instance(
        "field-prefix-param",
        &[
            ("raw", raw),
            ("np", 1),
            ("d", 0),
            ("cursor", raw),
            ("A", prop),
            ("body", prop),
            ("z", z),
            ("args", args),
            ("nil", 0),
            ("opened", prop),
            ("premise_0_rank", rank),
        ],
        Some(rank + 1),
    ));
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    relabel(
        cert.rules.last_mut().unwrap(),
        "field-prefix-independent",
        &[],
    );
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(error.contains("expected a field binder"), "{error}");
    reject_exact(
        &m,
        &m.traces(&cert),
        &[],
        &[Bus::Range12],
        "unused parameter walked as a field",
    );
}

#[test]
fn projection_checks_constructor_metadata_and_iota_checks_the_provider_rank() {
    let m = Mutations::new();
    let cert = control(&m, INDUCTIVES, "computedProjection");
    let mut bad = cert.clone();
    let r = with_field(&mut bad, "red-proj", "j");
    assert_eq!(number(r, "j"), 0);
    set(r, "j", 1);
    let error = vlean_refcheck::check(&bad).unwrap_err().to_string();
    assert!(
        error.contains("ordinal or arity"),
        "red-proj ordinal: {error}"
    );
    reject_exact(
        &m,
        &m.traces(&bad),
        &["red-proj"],
        &[Bus::CtorOf],
        "red-proj ordinal zero",
    );
    for &(source, name, rule, first) in IOTA {
        let mut bad = control(&m, source, name);
        let field = format!("premise_{}_rank", first + 1);
        let r = with_field(&mut bad, rule, &field);
        let provider = number(r, "premise_0_rank");
        assert_eq!(number(r, &field), provider);
        assert!(provider + 1 < r.rank.unwrap());
        set(r, &field, provider + 1);
        let label = format!("{rule} recursor type provider equality");
        let error = vlean_refcheck::check(&bad).unwrap_err().to_string();
        assert!(
            error.contains(&format!("premise {} ConstType", first + 1)),
            "{label}: {error}"
        );
        let air = m
            .circuit
            .air_name(m.circuit.locate(rule).unwrap().0)
            .unwrap();
        reject_exact(&m, &m.traces(&bad), &[air], &[Bus::ConstType], &label);
    }
}

#[test]
fn projection_requires_exactly_the_constructor_argument_count() {
    // Rebuild a saturated constructor with one extra argument. The tested
    // projection keeps the original constructor metadata and field index.
    let m = Mutations::new();
    let mut cert = control(&m, INDUCTIVES, "computedProjection");
    let mut bad = with_field(&mut cert, "red-proj", "args").clone();
    let n = |key| number(&bad, key);
    let (head, index, field, slot) = (n("head"), n("i"), n("np") + n("i"), n("c"));
    let mut args = quotient::entries(&cert, n("args"));
    args.push(n("e_prime"));
    let (target, array) = quotient::spine(&mut cert, head, &args);
    quotient::get(&mut cert, array, field as usize);
    let store = &mut cert.stores.expressions;
    assert_eq!(store.providers, 1);
    let mut expression = store.rows[target as usize].node.clone();
    expression.node = ExprNode::Proj {
        structure: slot,
        index,
        target,
    };
    let projection = store.rows.len() as u64;
    store.rows.push(Row {
        seq: projection,
        tag: 0,
        node: expression,
    });
    // The added store records and structural facts hold in the control too.
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    for (f, v) in [
        ("e", projection),
        ("x", target),
        ("major", target),
        ("args", array),
    ] {
        set(&mut bad, f, v);
    }
    bad.fields.remove("premise_0_rank");
    cert.rules.push(bad);
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("projection constructor ordinal or arity differs"),
        "red-proj np + nf: {error}"
    );
    reject_exact(
        &m,
        &m.traces(&cert),
        &["red-proj"],
        &[],
        "red-proj argument count equals np + nf",
    );
}

mod corpus;
mod lookups;
mod records;

mod admission_scope;

mod separation_inputs;
