//! Universe levels are compared by the kernel's normal forms (`docs/rules.md` section 5).
//!
//! `def f.{u,v} : Sort (max u (imax u v)) → Sort (max u v) := fun a => a` is valid for every
//! assignment of `u` and `v`, but Lean 4.36.0 rejects it ("declaration type mismatch"):
//! `is_equivalent` compares `normalize(max u (imax u v)) = max (imax u v) u` with
//! `normalize(max u v) = max u v`. The inductive counterpart is the lenient case
//! `field_universe_imax_parameter` (`tests/adversarial.rs`). The controls are definitions
//! Lean accepts. The last test is the universe congruence of a definition, which the kernel
//! never compares before unfolding it.
use super::nested::{Expect, Mutations};
use super::*;
use crate::air::Bus;
use vlean_trace::lenient::{export, Check};

const LEFT: &str = "max u (imax u v)";

/// `def <name>.{u,v} : Sort (<domain>) → Sort (<codomain>) := fun a => a` appended to PhaseA.
fn export_text(name: &str, domain: &str, codomain: &str) -> String {
    let mut x = export::Export::new(PHASE);
    x.def(
        name,
        &["u", "v"],
        &format!("Sort ({domain}) → Sort ({codomain})"),
        &format!("fun (a : Sort ({domain})) => a"),
    );
    x.text()
}

/// Accepted by the reference checker and the AIR debugger, exporting the importer's core.
fn accept(cert: &Certificate, text: &str, name: &str) {
    let expected = export::importer_cores(text, &[name.to_owned()])[0].1;
    let batch = vlean_refcheck::check(cert).unwrap();
    let traces = Mutations::new().honest(cert);
    assert_eq!(
        traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        hash::from_u32s(expected).to_vec(),
        "{name}"
    );
    assert_eq!(batch.export_root, expected, "{name}");
}

fn rule_count(cert: &Certificate, rule: &str) -> usize {
    cert.rules.iter().filter(|r| r.rule == rule).count()
}

fn level_id(cert: &Certificate, node: &LevelNode) -> u64 {
    let levels = &cert.stores.levels;
    let row = levels.rows.iter().find(|r| r.node.node == *node).unwrap();
    row.id(levels.providers).unwrap()
}

#[test]
fn kernel_accepted_universe_equalities_are_certified() {
    // Syntactically equal sorts, and `max u v` against `max v u` (one normal form).
    for (name, domain, codomain) in [("g", LEFT, LEFT), ("h", "max u v", "max v u")] {
        let text = export_text(name, domain, codomain);
        let cert = export::certify_default(&text, &[name.to_owned()]).unwrap();
        accept(&cert, &text, name);
        if name == "h" {
            assert!(rule_count(&cert, "defeq-sort") > 0);
            assert!(rule_count(&cert, "lnorm-max") > 0);
            assert!(rule_count(&cert, "llt-param") > 0);
        }
    }
}

#[test]
fn kernel_rejected_universe_equality_is_refused_by_the_recorder() {
    let text = export_text("f", LEFT, "max u v");
    export::certify_default(&text, &["f".to_owned()])
        .expect_err("the kernel port refuses the definition");
}

/// The certificate a prover writes for `f` when it asserts that both sorts have the normal form
/// of the left one (the port's sort comparison is switched off to let the recorder try).
fn forged() -> (Certificate, RuleInstance) {
    let text = export_text("f", LEFT, "max u v");
    let cert = export::certify(
        &text,
        &["f".to_owned()],
        &[Check::LevelEquivalence, Check::ForgeLevelLeq],
    )
    .unwrap();
    let sort = cert
        .rules
        .iter()
        .find(|r| r.rule == "defeq-sort")
        .unwrap()
        .clone();
    (cert, sort)
}

#[test]
fn forged_universe_equality_fails_the_normal_form_lookup() {
    let (cert, sort) = forged();
    let (u, v, n) = (number(&sort, "u"), number(&sort, "v"), number(&sort, "n"));
    let max = |left, right| LevelNode::Max { left, right };
    let [pu, pv] = [0, 1].map(|index| level_id(&cert, &LevelNode::Param { index }));
    assert_eq!(v, level_id(&cert, &max(pu, pv)));
    assert_ne!(n, v, "the normal form of `max u v` is itself");
    // The only missing fact is `LNorm(max u v) = normalize(max u (imax u v))`.
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains(&format!("missing structural premise LNorm({v}, {n})")),
        "{error}"
    );
    let m = Mutations::new();
    let traces = m.traces(&cert);
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(
        m.unbalanced_buses(&traces),
        [Bus::LNorm.index()].into_iter().collect()
    );
    m.reject(&traces, Expect::Bus(Bus::LNorm), "forged universe equality");
    assert_ne!(u, v);
}

/// A prover that also writes `LNorm(max u v) = normalize(max u (imax u v))`, by the rows of the
/// left side's normal form with the subject replaced, cannot show that `imax u v` is an argument
/// of `max u v`, nor that `v` is below the claimed arguments.
#[test]
fn forged_normal_form_fails_the_argument_and_domination_checks() {
    let (mut cert, sort) = forged();
    let (left, right, n) = (number(&sort, "u"), number(&sort, "v"), number(&sort, "n"));
    let [pu, pv] = [0, 1].map(|index| level_id(&cert, &LevelNode::Param { index }));
    let normal = cert
        .rules
        .iter()
        .find(|r| r.rule == "lnorm-max" && number(r, "l") == left)
        .unwrap()
        .clone();
    assert_eq!(number(&normal, "n"), n);
    let args = number(&normal, "args");
    let mut forged = vec![];
    let mut retarget = |row: &RuleInstance, keys: &[&str]| {
        let mut row = row.clone();
        for key in keys {
            row.fields.insert((*key).into(), Field::Integer(right));
        }
        forged.push(row);
    };
    retarget(&normal, &["l", "r"]);
    for row in cert
        .rules
        .iter()
        .filter(|r| r.rule.starts_with("lnlist-") && number(r, "r") == left)
    {
        retarget(row, &["r"]);
    }
    let structural = |rule: &str, fields: &[(&str, u64)]| RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|&(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank: None,
    };
    // `u` is an argument of `max u v`; the subject's leaves are `u` and `v`.
    forged.extend([
        structural("lflat-l", &[("m", right), ("a", pu), ("b", pv), ("t", pu)]),
        structural(
            "lnorm-arg",
            &[("r", right), ("t", pu), ("nt", pu), ("x", pu)],
        ),
        structural(
            "ldom-max",
            &[("m", right), ("a", pu), ("b", pv), ("args", args)],
        ),
        structural("ldom-leaf", &[("t", pu), ("nt", pu), ("args", args)]),
        structural("ldom-leaf", &[("t", pv), ("nt", pv), ("args", args)]),
    ]);
    cert.rules.extend(forged);
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("missing structural premise LArg") || error.contains("LDomN"),
        "{error}"
    );
    let m = Mutations::new();
    let traces = m.traces(&cert);
    let unbalanced = m.unbalanced_buses(&traces);
    for bus in [Bus::LArg, Bus::LDomN] {
        assert!(unbalanced.contains(&bus.index()), "{bus:?}: {unbalanced:?}");
    }
    assert!(!unbalanced.contains(&Bus::LNorm.index()), "{unbalanced:?}");
    m.reject(&traces, Expect::Bus(Bus::LArg), "forged normal form");
}

fn push<T>(store: &mut vlean_cert::Store<T>, node: T) -> u64 {
    assert_eq!(store.providers, 1);
    let seq = store.rows.len() as u64;
    store.rows.push(Row { seq, tag: 0, node });
    seq
}

fn ranked(rule: &str, fields: &[(&str, u64)], rank: u64) -> RuleInstance {
    RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|&(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank: Some(rank),
    }
}

/// `F.{t} : Sort (t+2) := Sort (t+1)` and a use of `F.{max u (v+1)}`. Lean 4.36.0 rejects
/// `F.{max u (v+1)} → F.{imax u (v+1)}` against its identity although the two universes are
/// `is_equivalent`: lazy delta unfolds both sides, and `u < v` normalizes `max (u+1) (v+2)`
/// and `succ (max u (v+1))` differently. K compares the universes of a definition only when
/// they are identical, the kernel's structural `t == s`.
#[test]
fn defeq_const_compares_a_definitions_universes_only_when_identical() {
    let mut x = export::Export::new(PHASE);
    x.def("F", &["t"], "Sort (t+2)", "Sort (t+1)");
    x.def(
        "k",
        &["u", "v"],
        "F.{max u (v+1)} → F.{max u (v+1)}",
        "fun (x : F.{max u (v+1)}) => x",
    );
    let text = x.text();
    let honest = export::certify_default(&text, &["F".to_owned(), "k".to_owned()]).unwrap();
    accept_all(&honest);
    let (f, use_f, us) = honest
        .stores
        .expressions
        .rows
        .iter()
        .find_map(|r| match r.node.node {
            ExprNode::Const { slot, levels } if levels != 0 => {
                let kind = &honest.slots.rows[slot as usize].node.kind;
                (*kind == SlotKind::Definition).then_some((slot, r.seq, levels))
            }
            _ => None,
        })
        .unwrap();
    let use_row = honest.stores.expressions.rows[use_f as usize].node.clone();
    let vlean_cert::ArrayNode::Snoc { entry: b, prefix } =
        honest.stores.level_arrays.rows[us as usize].node.node
    else {
        unreachable!()
    };
    let LevelNode::Max {
        left: pu,
        right: sv,
    } = honest.stores.levels.rows[b as usize].node.node
    else {
        panic!("the universe argument is `max u (v+1)`")
    };

    // `F.{imax u (v+1)}`, and `F.{max u (v+1)}` stored a second time.
    let mut cert = honest.clone();
    let a = push(
        &mut cert.stores.levels,
        Level {
            node: LevelNode::Imax {
                left: pu,
                right: sv,
            },
            lpb: 2,
        },
    );
    let vs = push(
        &mut cert.stores.level_arrays,
        vlean_cert::LevelArray {
            node: vlean_cert::ArrayNode::Snoc { prefix, entry: a },
            len: 1,
            lpb: 2,
        },
    );
    let mut expression = |levels| {
        let mut row = use_row.clone();
        row.node = ExprNode::Const { slot: f, levels };
        push(&mut cert.stores.expressions, row)
    };
    let (other, again) = (expression(vs), expression(us));
    let top = cert.rules.iter().filter_map(|r| r.rank).max().unwrap();
    let equal = |us, vs, u, v, rank| {
        [
            ranked("lvleqa-nil", &[("us", prefix), ("vs", prefix)], rank),
            ranked(
                "lvleqa-snoc",
                &[
                    ("us", us),
                    ("vs", vs),
                    ("p", prefix),
                    ("p_prime", prefix),
                    ("u", u),
                    ("v", v),
                    ("n", u),
                    ("premise_0_rank", rank),
                ],
                rank + 1,
            ),
        ]
    };
    let congruence = |b, vs, rank| {
        ranked(
            "defeq-const",
            &[
                ("a", use_f),
                ("b", b),
                ("c", f),
                ("us", us),
                ("vs", vs),
                ("premise_0_rank", rank),
            ],
            rank + 1,
        )
    };

    // Identical universes: accepted, as the kernel's `quick_is_def_eq` accepts them.
    let mut same = cert.clone();
    same.rules.extend(equal(us, us, b, b, top + 1));
    same.rules.push(congruence(again, us, top + 2));
    accept_all(&same);

    // Different universes of a definition: the row's own constraint fails, whatever proves
    // their equivalence.
    let mut different = cert;
    different.rules.push(congruence(other, vs, top + 2));
    let error = vlean_refcheck::check(&different).unwrap_err().to_string();
    assert!(
        error.contains("universe congruence of a constant the kernel unfolds"),
        "{error}"
    );
    let m = Mutations::new();
    let traces = m.traces(&different);
    assert!(
        m.failing_airs(&traces).contains("defeq-const"),
        "{:?}",
        m.failing_airs(&traces)
    );
}

fn accept_all(cert: &Certificate) {
    vlean_refcheck::check(cert).unwrap();
    Mutations::new().honest(cert);
}
