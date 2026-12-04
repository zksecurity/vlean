//! The kernel's universe instantiation and level constructors (`docs/rules.md` section 3.10):
//! the honest rows of the nested fixtures, and every combination case with its side condition,
//! in both the reference checker and the AIR debugger.

use vlean_cert::{Certificate, Field, Level, LevelNode, Row, RuleInstance};
use vlean_prove::KernelTraces;
use vlean_spike::kernel::circuit::proving_ctx;

use super::{emit, engine, reject_trace};
use openvm_stark_backend::{keygen::types::MultiStarkVerifyingKey, StarkEngine};
use vlean_circuit::KernelCircuit;
use vlean_spike::{Engine, SC};

const NESTED: &str = include_str!("../../../../../tests/lean/NestedAdmission.ndjson");

/// Rule families of the simplifying instantiation and the array lookups and level order it uses.
const FAMILIES: &[&str] = &[
    "linsts", "linstls", "linstas", "loffset", "lmax", "limax", "lget", "llt",
];

struct Checker {
    circuit: KernelCircuit,
    engine: Engine,
    vk: MultiStarkVerifyingKey<SC>,
}

impl Checker {
    fn new() -> Self {
        let circuit = KernelCircuit::new();
        let engine = engine();
        let (_, vk) = circuit.keygen(&engine);
        Self {
            circuit,
            engine,
            vk,
        }
    }

    fn accept(&self, cert: &Certificate) {
        vlean_refcheck::check(cert).unwrap();
        let traces = self.circuit.traces(cert, &self.vk).unwrap();
        self.engine
            .debug(&self.circuit.airs(), &proving_ctx(&traces));
    }

    fn reject(&self, cert: &Certificate, reason: &str) {
        let error = vlean_refcheck::check(cert).unwrap_err().to_string();
        assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
        let (traces, _) =
            vlean_prove::kernel::witness::build(&self.circuit, cert, &self.vk).unwrap();
        reject_trace(&self.engine, &self.circuit, &traces, reason);
    }
}

fn row(rule: &str, fields: &[(&str, u64)]) -> RuleInstance {
    RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|&(key, value)| (key.into(), Field::Integer(value)))
            .collect(),
        rank: None,
    }
}

fn base() -> Certificate {
    emit(super::PHASE, &["baseP"])
}

/// Copy the level and level-array stores of `source` into `target` after its own entries, and
/// the rows of the level-side simplification relations of `source` with their identifiers
/// moved accordingly. The expression-side rows (`linsts-*`) are left out because they refer to
/// slots, which are only meaningful with their admissions.
fn transplant_levels(target: &mut Certificate, source: &Certificate) {
    use vlean_cert::{schema::FieldType, ArrayNode};
    let (levels, arrays) = (
        target.stores.levels.rows.len() as u64,
        target.stores.level_arrays.rows.len() as u64,
    );
    for store in [
        &target.stores.levels.providers,
        &source.stores.levels.providers,
    ] {
        assert_eq!(*store, 1);
    }
    for store in [
        &target.stores.level_arrays.providers,
        &source.stores.level_arrays.providers,
    ] {
        assert_eq!(*store, 1);
    }
    for row in &source.stores.levels.rows {
        let node = match row.node.node.clone() {
            LevelNode::Succ { level } => LevelNode::Succ {
                level: level + levels,
            },
            LevelNode::Max { left, right } => LevelNode::Max {
                left: left + levels,
                right: right + levels,
            },
            LevelNode::Imax { left, right } => LevelNode::Imax {
                left: left + levels,
                right: right + levels,
            },
            node => node,
        };
        target.stores.levels.rows.push(Row {
            seq: row.seq + levels,
            tag: 0,
            node: Level { node, ..row.node },
        });
    }
    for row in &source.stores.level_arrays.rows {
        let mut node = row.node.clone();
        if let ArrayNode::Snoc { prefix, entry } = node.node {
            node.node = ArrayNode::Snoc {
                prefix: prefix + arrays,
                entry: entry + levels,
            };
        }
        target.stores.level_arrays.rows.push(Row {
            seq: row.seq + arrays,
            tag: 0,
            node,
        });
    }
    let catalog = vlean_cert::schema::catalog();
    for row in &source.rules {
        let family = row.rule.split_once('-').map_or("", |(family, _)| family);
        if !FAMILIES.contains(&family) || family == "linsts" {
            continue;
        }
        let mut row = row.clone();
        for (name, kind) in &catalog.rule(&row.rule).unwrap().fields {
            let shift = match kind {
                FieldType::Level => levels,
                FieldType::LevelArray => arrays,
                _ => continue,
            };
            let Field::Integer(id) = row.fields[name] else {
                unreachable!()
            };
            row.fields.insert(name.clone(), Field::Integer(id + shift));
        }
        target.rules.push(row);
    }
}

fn push_level(cert: &mut Certificate, node: LevelNode) -> u64 {
    let levels = &mut cert.stores.levels;
    assert_eq!(levels.providers, 1);
    let lpb = |id: u64| levels.rows[id as usize].node.lpb;
    let lpb = match node {
        LevelNode::Zero => 0,
        LevelNode::Param { index } => index + 1,
        LevelNode::Succ { level } => lpb(level),
        LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
            lpb(left).max(lpb(right))
        }
    };
    let seq = levels.rows.len() as u64;
    assert!(levels
        .rows
        .iter()
        .enumerate()
        .all(|(i, r)| r.seq == i as u64));
    levels.rows.push(Row {
        seq,
        tag: 0,
        node: Level { node, lpb },
    });
    seq
}

#[test]
fn honest_nested_specializations_simplify_universes_in_the_airs() {
    let names = [
        "TwoParameters",
        "NestedAxiom",
        "LevelZero",
        "LevelSame",
        "LevelUnit",
        "LevelAbsorb",
        "LevelOffset",
        "LevelZeroMax",
        "LevelZeroRight",
    ];
    let mut cert = base();
    transplant_levels(&mut cert, &emit(NESTED, &names));
    let cases: std::collections::BTreeSet<_> = cert
        .rules
        .iter()
        .map(|row| row.rule.as_str())
        .filter(|rule| rule.starts_with("lmax-") || rule.starts_with("limax-"))
        .collect();
    // Every branch of `mk_max` and `mk_imax`: the typing premises of the restored members reach
    // the `mk_imax` branches that specialization does not.
    assert_eq!(cases.len(), 14, "{cases:?}");
    let checker = Checker::new();
    checker.accept(&cert);

    // Each honest simplification, with its conclusion changed to the other argument.
    for case in [
        "lmax-absorb-l",
        "lmax-absorb-r",
        "lmax-offset",
        "lmax-explicit",
    ] {
        let mut bad = cert.clone();
        let row = bad
            .rules
            .iter_mut()
            .find(|row| row.rule == case && row.fields["a"] != row.fields["b"])
            .unwrap();
        let swapped = match case {
            "lmax-absorb-l" => "lmax-absorb-r",
            "lmax-absorb-r" => "lmax-absorb-l",
            _ => "",
        };
        if swapped.is_empty() {
            let [a, b, out] = ["a", "b", "out"].map(|key| row.fields[key].clone());
            row.fields
                .insert("out".into(), if out == a { b } else { a });
            checker.reject(&bad, "maximum of offsets must be the larger offset");
        } else {
            row.rule = swapped.into();
            checker.reject(
                &bad,
                "absorbed argument is not a child of the other maximum",
            );
        }
    }
}

#[test]
fn every_combination_case_checks_its_side_condition() {
    use LevelNode::*;
    let checker = Checker::new();
    let mut cert = base();
    let mut level = |node| push_level(&mut cert, node);
    let zero = level(Zero);
    let zero2 = level(Zero);
    let one = level(Succ { level: zero });
    let two = level(Succ { level: one });
    let one2 = level(Succ { level: zero2 });
    let u = level(Param { index: 0 });
    let v = level(Param { index: 1 });
    let su = level(Succ { level: u });
    let ssu = level(Succ { level: su });
    let sv = level(Succ { level: v });
    let max_uv = level(Max { left: u, right: v });
    let max_two_one = level(Max {
        left: two,
        right: one,
    });
    let imax_uv = level(Imax { left: u, right: v });
    let imax_one_u = level(Imax {
        left: one,
        right: u,
    });
    let imax_vsu = level(Imax { left: v, right: su });
    let max_sv_u = level(Max { left: sv, right: u });
    let max_v_su = level(Max { left: v, right: su });
    let offsets = [
        row("loffset-base", &[("l", zero)]),
        row("loffset-base", &[("l", zero2)]),
        row("loffset-base", &[("l", u)]),
        row("loffset-base", &[("l", v)]),
        row(
            "loffset-succ",
            &[("l", one), ("a", zero), ("base", zero), ("k", 0)],
        ),
        row(
            "loffset-succ",
            &[("l", two), ("a", one), ("base", zero), ("k", 1)],
        ),
        row(
            "loffset-succ",
            &[("l", one2), ("a", zero2), ("base", zero2), ("k", 0)],
        ),
        row(
            "loffset-succ",
            &[("l", su), ("a", u), ("base", u), ("k", 0)],
        ),
        row(
            "loffset-succ",
            &[("l", ssu), ("a", su), ("base", u), ("k", 1)],
        ),
        row(
            "loffset-succ",
            &[("l", sv), ("a", v), ("base", v), ("k", 0)],
        ),
    ];
    let explicit = |a, b, out, base_a, base_b, ka, kb| {
        row(
            "lmax-explicit",
            &[
                ("a", a),
                ("b", b),
                ("out", out),
                ("base_a", base_a),
                ("base_b", base_b),
                ("ka", ka),
                ("kb", kb),
            ],
        )
    };
    let offset = |a, b, out, base, ka, kb| {
        row(
            "lmax-offset",
            &[
                ("a", a),
                ("b", b),
                ("out", out),
                ("base", base),
                ("ka", ka),
                ("kb", kb),
            ],
        )
    };
    let pair = |rule: &str, a, b| row(rule, &[("a", a), ("b", b)]);
    let absorb = |rule: &str, a, b, x, y| row(rule, &[("a", a), ("b", b), ("x", x), ("y", y)]);
    let triple = |rule: &str, a, b, out| row(rule, &[("a", a), ("b", b), ("out", out)]);
    // `limax-plain` names the order of its arguments, which shows that they differ.
    let imax_plain =
        |a, b, out, d| row("limax-plain", &[("a", a), ("b", b), ("out", out), ("d", d)]);
    // `lmax-plain` with the bases, offsets and order bits of `docs/rules.md` section 3.10.
    let max_plain = |a, b, out, (base_a, ka): (u64, u64), (base_b, kb): (u64, u64), d_base| {
        row(
            "lmax-plain",
            &[
                ("a", a),
                ("b", b),
                ("out", out),
                ("base_a", base_a),
                ("base_b", base_b),
                ("ka", ka),
                ("kb", kb),
                ("d_base", d_base),
                ("d_al", 0),
                ("d_ar", 0),
                ("d_bl", 0),
                ("d_br", 0),
            ],
        )
    };
    // The kernel's parameter order: `u < v`.
    let order = row(
        "llt-param",
        &[
            ("a", u),
            ("b", v),
            ("x", u),
            ("y", v),
            ("ka", 0),
            ("kb", 0),
            ("i", 0),
            ("j", 1),
        ],
    );
    // Every case, with side conditions that hold. `max 1 1'` with two identifiers for zero is a
    // numeral comparison; the other cases compare identifiers.
    let accepted = [
        explicit(two, one2, two, zero, zero2, 2, 1),
        explicit(one, one2, one, zero, zero2, 1, 1),
        row("lmax-same", &[("a", max_uv)]),
        pair("lmax-zero-l", zero, su),
        pair("lmax-zero-r", su, zero2),
        absorb("lmax-absorb-r", u, max_uv, u, v),
        absorb("lmax-absorb-l", max_uv, v, u, v),
        offset(su, ssu, ssu, u, 1, 2),
        offset(ssu, su, ssu, u, 2, 1),
        max_plain(u, v, max_uv, (u, 0), (v, 0), 0),
        max_plain(v, su, max_v_su, (v, 0), (u, 1), 1),
        triple("limax-pos", v, su, max_v_su),
        triple("limax-pos", one, one, one),
        pair("limax-zero-r", u, zero),
        pair("limax-zero-l", zero2, u),
        row("limax-one-l", &[("a", one), ("b", u), ("z", zero)]),
        row("limax-same", &[("a", imax_uv)]),
        imax_plain(u, v, imax_uv, 0),
    ];
    // `limax-pos` uses the `LMaxS` facts of `lmax-plain` (v, su) and `lmax-same` (one).
    cert.rules.extend(offsets);
    cert.rules.push(order);
    cert.rules.push(row("lmax-same", &[("a", one)]));
    let mut good = cert.clone();
    good.rules.extend(accepted);
    checker.accept(&good);

    let reject = |bad: RuleInstance, reason: &str| {
        let mut cert = good.clone();
        cert.rules.push(bad);
        checker.reject(&cert, reason);
    };
    // Numerals: a base that is not zero, and the smaller numeral as the result.
    reject(
        explicit(su, one, su, u, zero, 1, 1),
        "explicit maximum requires two numerals",
    );
    reject(
        explicit(two, one2, one2, zero, zero2, 2, 1),
        "maximum of offsets must be the larger offset",
    );
    // Offsets: different bases (no `LOffset(su) = (v, 1)`), and the smaller offset.
    reject(offset(su, sv, sv, v, 1, 1), "missing structural premise");
    reject(
        offset(su, ssu, su, u, 1, 2),
        "maximum of offsets must be the larger offset",
    );
    // max a b = a or b only when the other argument is zero.
    reject(pair("lmax-zero-l", one, su), "left argument is not zero");
    reject(pair("lmax-zero-r", su, u), "right argument is not zero");
    // Absorption needs the absorbed argument to be a child of the other maximum.
    reject(
        absorb("lmax-absorb-r", su, max_uv, u, v),
        "absorbed argument is not a child of the other maximum",
    );
    reject(
        absorb("lmax-absorb-l", max_uv, su, u, v),
        "absorbed argument is not a child of the other maximum",
    );
    reject(
        absorb("lmax-absorb-l", max_two_one, v, u, v),
        "absorbed argument is not a child of the other maximum",
    );
    // A plain result must be the maximum node itself, of arguments with distinct bases.
    reject(
        max_plain(u, v, imax_uv, (u, 0), (v, 0), 0),
        "maximum result is not the maximum node",
    );
    reject(
        max_plain(v, u, max_uv, (v, 0), (u, 0), 0),
        "maximum result is not the maximum node",
    );
    reject(
        max_plain(v, su, max_v_su, (v, 0), (u, 1), 0),
        "missing structural premise LLt",
    );
    // `max a b = b` with a different `a`: no rule provides it, so a consumer fails.
    reject(
        triple("limax-pos", v, one, one),
        "missing structural premise",
    );
    reject(
        triple("limax-pos", v, su, max_sv_u),
        "missing structural premise",
    );
    // imax a b = max a b needs b nonzero: a parameter, and a maximum of parameters, can be zero.
    reject(
        triple("limax-pos", u, v, max_uv),
        "imax right argument is not syntactically nonzero",
    );
    reject(
        triple("limax-pos", u, max_uv, max_uv),
        "imax right argument is not syntactically nonzero",
    );
    reject(
        triple("limax-pos", u, imax_one_u, imax_one_u),
        "imax right argument is not syntactically nonzero",
    );
    // imax a 0 = 0, imax 0 b = b, imax 1 b = b need the stated zero and one.
    reject(pair("limax-zero-r", u, one), "right argument is not zero");
    reject(pair("limax-zero-l", one, u), "left argument is not zero");
    reject(
        row("limax-one-l", &[("a", two), ("b", u), ("z", one)]),
        "left argument is not one, or the right one is positive",
    );
    reject(
        row("limax-one-l", &[("a", su), ("b", v), ("z", u)]),
        "left argument is not one, or the right one is positive",
    );
    reject(
        imax_plain(u, v, max_uv, 0),
        "imax result is not the imax node",
    );
    // `mk_imax` simplifies `imax 1 u` to `u` and `imax v (u+1)` to `max v (u+1)`, and a
    // positive right argument makes `imax 1 b` the maximum `max 1 b`.
    reject(imax_plain(one, u, imax_one_u, 0), "imax simplifies");
    reject(imax_plain(v, su, imax_vsu, 1), "imax simplifies");
    reject(
        imax_plain(u, v, imax_uv, 1),
        "missing structural premise LLt",
    );
    reject(
        row("limax-one-l", &[("a", one), ("b", su), ("z", zero)]),
        "left argument is not one, or the right one is positive",
    );
    // Offsets are a function: a successor is not a base, and a step adds exactly one.
    reject(
        row("loffset-base", &[("l", su)]),
        "level offset base is a successor",
    );
    reject(
        row(
            "loffset-succ",
            &[("l", ssu), ("a", su), ("base", u), ("k", 0)],
        ),
        "missing structural premise",
    );
}
