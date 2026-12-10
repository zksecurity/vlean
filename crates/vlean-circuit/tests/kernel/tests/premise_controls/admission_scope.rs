//! Malformed equation bodies at the direct and private auxiliary admission sites.
use super::*;

fn append_expression(cert: &mut Certificate, node: ExprNode, lbr: u64, fvb: u64, lpb: u64) -> u64 {
    let ax = cert
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| r.node.ax == 0)
        .unwrap()
        .node
        .ax;
    let id = cert.stores.expressions.rows.len() as u64;
    cert.stores.expressions.rows.push(Row {
        seq: id,
        tag: 0,
        node: vlean_cert::Expression {
            node,
            lbr,
            fvb,
            lpb,
            ax,
        },
    });
    id
}

fn malformed_body(nested_path: bool, condition: &str) {
    let m = Mutations::new();
    let mut cert = if nested_path {
        control(&m, nested::NESTED, "Rose.rec_1")
    } else {
        control(&m, INDUCTIVES, "Nat.rec")
    };
    let target = if nested_path {
        cert.rules
            .iter()
            .rev()
            .find_map(|r| {
                if r.rule != "recursor-rule" {
                    return None;
                }
                match cert.stores.expressions.rows[number(r, "rec") as usize]
                    .node
                    .node
                {
                    ExprNode::Const { slot, .. }
                        if cert.slots.rows[slot as usize].node.role.is_private() =>
                    {
                        Some(slot)
                    }
                    _ => None,
                }
            })
            .expect("private auxiliary recursor")
    } else {
        nested::slot_named(&cert, "Nat.rec") as u64
    };
    let check = cert
        .rules
        .iter()
        .position(|r| {
            r.rule == "recursor-rule"
                && matches!(cert.stores.expressions.rows[number(r, "rec") as usize].node.node,
            ExprNode::Const { slot, .. } if slot == target)
        })
        .expect("equation check for selected recursor");
    assert!(cert.rules.iter().any(|r| r.rule
        == if nested_path {
            "adm-nested-block"
        } else {
            "adm-direct"
        }));
    let ExprNode::Const { levels, .. } = cert.stores.expressions.rows
        [number(&cert.rules[check], "rec") as usize]
        .node
        .node
    else {
        unreachable!()
    };
    let (body, expected) = match condition {
        "loose" => {
            let body = append_expression(&mut cert, ExprNode::Bvar { index: 0 }, 1, 0, 0);
            cert.rules
                .push(instance("close-lam-nil", &[("e", body), ("xs", 0)], None));
            (body, Expect::Air("group-close-lam"))
        }
        "local" => {
            let level = cert.stores.levels.rows.len() as u64;
            cert.stores.levels.rows.push(Row {
                seq: level,
                tag: 0,
                node: Level {
                    node: LevelNode::Zero,
                    lpb: 0,
                },
            });
            let ty = append_expression(&mut cert, ExprNode::Sort { level }, 0, 0, 0);
            let body = append_expression(&mut cert, ExprNode::Fvar { level: 0, ty }, 0, 1, 0);
            cert.rules.push(instance(
                "linsts-skip",
                &[("e", body), ("us", levels)],
                None,
            ));
            (body, Expect::Air("group-linsts"))
        }
        "universe" => {
            let index = cert.stores.level_arrays.rows[levels as usize].node.len;
            assert_eq!(index, cert.slots.rows[target as usize].node.u);
            let level = cert.stores.levels.rows.len() as u64;
            cert.stores.levels.rows.push(Row {
                seq: level,
                tag: 0,
                node: Level {
                    node: LevelNode::Param { index },
                    lpb: index + 1,
                },
            });
            let body = append_expression(&mut cert, ExprNode::Sort { level }, 0, 0, index + 1);
            cert.rules.push(instance(
                "linsts-sort",
                &[
                    ("e", body),
                    ("us", levels),
                    ("l", level),
                    ("l_prime", level),
                    ("e_prime", body),
                ],
                None,
            ));
            cert.rules.push(instance(
                "linstls-param",
                &[("l", level), ("us", levels), ("i", index), ("u", level)],
                None,
            ));
            (body, Expect::Bus(Bus::LGet))
        }
        _ => unreachable!(),
    };
    set(&mut cert.rules[check], "rhs", body);
    // These are actual store attributes of the supplied body, not forged metadata.
    let node = &cert.stores.expressions.rows[body as usize].node;
    assert!(match condition {
        "loose" => node.lbr > 0,
        "local" => node.fvb > 0,
        _ => node.lpb > cert.slots.rows[target as usize].node.u,
    });
    let traces = m.traces(&cert);
    let expected = match expected {
        Expect::Air(_) => {
            let rule = if condition == "loose" {
                "close-lam-nil"
            } else {
                "linsts-skip"
            };
            assert_row_residuals(&m, &traces, rule, &[], &[F::ONE]);
            let air = m
                .circuit
                .air_name(m.circuit.locate(rule).unwrap().0)
                .unwrap();
            assert!(m.failing_airs(&traces).contains(air), "{condition}: {air}");
            reject_trace(&m.engine, &m.circuit, &traces, condition);
            return;
        }
        other => other,
    };
    m.reject(&traces, expected, condition);
}

#[test]
fn direct_equation_rejects_a_loose_bound_variable() {
    malformed_body(false, "loose");
}
#[test]
fn direct_equation_rejects_a_free_local() {
    malformed_body(false, "local");
}
#[test]
fn direct_equation_rejects_an_out_of_range_universe() {
    malformed_body(false, "universe");
}
#[test]
fn auxiliary_equation_rejects_a_loose_bound_variable() {
    malformed_body(true, "loose");
}
#[test]
fn auxiliary_equation_rejects_a_free_local() {
    malformed_body(true, "local");
}
#[test]
fn auxiliary_equation_rejects_an_out_of_range_universe() {
    malformed_body(true, "universe");
}

#[test]
fn direct_and_private_equations_require_their_scope_reads() {
    let m = Mutations::new();
    for (source, name) in [(INDUCTIVES, "Nat.rec"), (nested::NESTED, "Rose.rec_1")] {
        let good = control(&m, source, name);
        let row = good
            .rules
            .iter()
            .find(|r| r.rule == "recursor-rule")
            .unwrap();
        let rhs = number(row, "rhs");
        for (rule, field, bus) in [
            ("close-lam-snoc", "out", Bus::CloseLam),
            ("linsts-lam", "e", Bus::LInstS),
        ] {
            let mut bad = good.clone();
            bad.rules
                .retain(|r| !(r.rule == rule && number(r, field) == rhs));
            assert!(bad.rules.len() < good.rules.len());
            m.reject(&m.traces(&bad), Expect::Bus(bus), name);
        }
    }
}
