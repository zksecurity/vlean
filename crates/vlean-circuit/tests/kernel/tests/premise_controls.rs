//! Replay honest rule witnesses and perturb their branch selections and authenticated reads.
use super::*;
use nested::{Expect, Mutations};
use quotient::set;
use vlean_circuit::air::{Bus, Cell, Column, E};

#[path = "../../../../vlean-trace/tests/support/string_axiom.rs"]
mod string_axiom;

const CONVERSIONS: &str = include_str!("../../../../vlean-trace/tests/inputs/conversions.ndjson");
const AND: &str = include_str!("../../../../../tests/lean/InitRecorderFailures.ndjson");
const RESIDUAL: &str = include_str!("../../../../../tests/lean/NatGuardResidual.ndjson");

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
    m.reject(&m.traces(cert), expected, label);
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
    let (air, rows) = rule_rows(&m.circuit, &traces, "defeq-lam");
    let vlean_circuit::Table::Single(spec) = &m.circuit.tables()[air - 2] else {
        panic!()
    };
    let mut layout = (**spec).clone();
    let difference = layout.input("s_prime") - layout.input("t_prime");
    let [index] = rows.as_slice() else {
        panic!("expected one lambda conversion")
    };
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let cells = &mut matrix.values[index * matrix.width..(index + 1) * matrix.width];
    assert_ne!(local(cells, &difference), F::ZERO);
    let mut flipped = (0, 0);
    for (i, column) in spec.columns().iter().enumerate() {
        match column {
            Column::Zero(e) if e == &difference => {
                cells[i] = F::ONE;
                flipped.0 += 1;
            }
            Column::Inverse(e) if e == &difference => {
                cells[i] = F::ZERO;
                flipped.1 += 1;
            }
            Column::Product(a, b) => cells[i] = local(cells, a) * local(cells, b),
            _ => (),
        }
    }
    assert_eq!(flipped, (1, 1));
    let dag = &m.vk.inner.per_air[air].symbolic_constraints.constraints;
    let values =
        vlean_prove::kernel::interactions::eval_all(&dag.nodes, cells, cells, &[], false, false);
    let residuals: Vec<_> = dag
        .constraint_idx
        .iter()
        .map(|&i| values[i])
        .filter(|&v| v != F::ZERO)
        .collect();
    // The failed equation is (s_prime - t_prime) * zero = 0.
    assert_eq!(residuals, [local(cells, &difference)]);

    m.reject(
        &traces,
        Expect::Air("defeq-lam"),
        "defeq-lam different bodies with equality gate set",
    );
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
    let mut cert = control(&m, INDUCTIVES, "computedValue");
    let i = cert
        .rules
        .iter()
        .position(|r| r.rule == "red-iota")
        .unwrap();
    let r = &cert.rules[i];
    let ty = cert.slots.rows[number(r, "r") as usize].node.ty;
    let depth = cert.stores.expression_arrays.rows[number(r, "through_major") as usize]
        .node
        .len;
    let (short, tail) = supply_pi_tail(&mut cert, ty, depth - 1);
    assert_eq!(short + 1, depth);
    assert_ne!(number(&cert.rules[i], "rec_tail"), tail);
    // The short tail has a real provider, and adding it preserves the original certificate.
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    set(&mut cert.rules[i], "rec_tail", tail);
    reject(
        &m,
        &cert,
        "missing structural premise PiTail",
        Expect::Bus(Bus::PiTail),
        "red-iota tail stops before the major",
    );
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
    for (source, name, from, to, omitted, reason, expect) in [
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
            Expect::Air("iota-certificate"),
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "field-prefix-proof",
            "field-prefix-independent",
            &["S", "sort", "l", "premise_1_rank", "premise_2_rank"],
            "later field depends",
            Expect::Air("field-prefix-independent"),
        ),
        (
            AND,
            "And.right",
            "field-prefix-param",
            "field-prefix-independent",
            &[],
            "expected a field binder",
            Expect::Bus(Bus::Range12),
        ),
        (
            AND,
            "And.right",
            "field-prefix-independent",
            "field-prefix-param",
            &[],
            "expected a parameter binder",
            Expect::Bus(Bus::Range12),
        ),
    ] {
        let mut bad = control(&m, source, name);
        relabel(
            bad.rules.iter_mut().find(|r| r.rule == from).unwrap(),
            to,
            omitted,
        );
        reject(&m, &bad, reason, expect, &format!("{name}: {from} as {to}"));
    }
}

#[test]
fn projection_checks_constructor_metadata_and_iota_checks_the_provider_rank() {
    let m = Mutations::new();
    let cert = control(&m, INDUCTIVES, "computedProjection");
    for f in ["j", "np", "nf"] {
        let mut bad = cert.clone();
        let r = with_field(&mut bad, "red-proj", f);
        let v = number(r, f);
        set(r, f, if v == 0 { 1 } else { v - 1 });
        let reason = if f == "j" {
            "ordinal or arity"
        } else {
            "CtorData("
        };
        reject(
            &m,
            &bad,
            reason,
            Expect::Air("red-proj"),
            &format!("red-proj {f}"),
        );
    }
    let mut bad = control(&m, CONVERSIONS, "orBeta");
    let r = with_field(&mut bad, "red-iota", "premise_3_rank");
    let provider = number(r, "premise_0_rank");
    assert_eq!(number(r, "premise_3_rank"), provider);
    set(r, "premise_3_rank", provider + 1);
    reject(
        &m,
        &bad,
        "premise 3 ConstType",
        Expect::Air("red-iota"),
        "red-iota recursor type provider equality",
    );
}

mod corpus;
mod lookups;
mod records;
