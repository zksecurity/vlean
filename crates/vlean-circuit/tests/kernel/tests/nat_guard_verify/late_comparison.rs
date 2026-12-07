use super::*;
use vlean_cert::{
    ArrayNode, ExportEntry, Expression, ExpressionArray, ImportEntry, Judgment, JudgmentKind,
    MixedBoundary, Store,
};
use vlean_prove::kernel::hash_witness::{Hashes, Node};

const ADMISSION: &str = include_str!("../../../../../../tests/lean/InductiveAdmission.ndjson");

fn append<T>(store: &mut Store<T>, node: T) -> u64 {
    assert_eq!(store.providers, 1);
    let seq = store.rows.len() as u64;
    store.rows.push(Row { tag: 0, seq, node });
    seq
}

struct Comparison {
    cert: Certificate,
    prop: u64,
    zero: u64,
    var: u64,
    nil: u64,
}

impl Comparison {
    fn new() -> Self {
        Self::from_certificate(emit(ADMISSION, &["ProofPackage.identity"]))
    }

    fn from_certificate(cert: Certificate) -> Self {
        let store = &cert.stores;
        let zero = store
            .levels
            .rows
            .iter()
            .find(|row| row.node.node == LevelNode::Zero)
            .unwrap()
            .seq;
        let prop = store
            .expressions
            .rows
            .iter()
            .find(|row| row.node.node == ExprNode::Sort { level: zero })
            .unwrap()
            .seq;
        let nil = store
            .expression_arrays
            .rows
            .iter()
            .find(|row| row.node.node == ArrayNode::Nil)
            .unwrap()
            .seq;
        let mut comparison = Self {
            cert,
            prop,
            zero,
            var: 0,
            nil,
        };
        comparison.var = comparison.expr(ExprNode::Bvar { index: 0 }, 1, 0);
        comparison
    }

    fn expr(&mut self, node: ExprNode, lbr: u64, fvb: u64) -> u64 {
        let ax = self.cert.stores.expressions.rows[self.prop as usize]
            .node
            .ax;
        append(
            &mut self.cert.stores.expressions,
            Expression {
                node,
                lbr,
                fvb,
                lpb: 0,
                ax,
            },
        )
    }

    fn fvar(&mut self, level: u64, ty: u64) -> u64 {
        self.expr(ExprNode::Fvar { level, ty }, 0, level + 1)
    }

    fn rule(&mut self, kind: &str, fields: &[(&str, u64)], ranked: bool) -> u64 {
        let rank = ranked.then(|| {
            self.cert
                .rules
                .iter()
                .filter_map(|r| r.rank)
                .max()
                .unwrap_or(0)
                + 1
        });
        let row = RuleInstance {
            rule: kind.into(),
            fields: fields
                .iter()
                .map(|&(k, v)| (k.into(), Field::Integer(v)))
                .collect(),
            rank,
        };
        if ranked || !self.cert.rules.contains(&row) {
            self.cert.rules.push(row);
        }
        rank.unwrap_or(0)
    }

    fn normal(&mut self, e: u64, mode: u64) -> u64 {
        let spine = [("e", e), ("as", self.nil)];
        self.rule("spine-head", &spine, false);
        let mut shape = vec![("e", e), ("head", e), ("args", self.nil)];
        let kind = match expression(&self.cert, e) {
            &ExprNode::Const { slot, levels } => {
                shape.extend([("c", slot), ("us", levels)]);
                "shape-const"
            }
            _ => "shape-other",
        };
        self.rule(kind, &shape, false);
        self.rule("normal-shape", &[("e", e), ("l", mode)], true)
    }

    // Import Infer facts explicitly so the rule is tested under the same premises as in a
    // cut proof. In the pi test the assumptions deliberately ascribe a proof type to a pi.
    fn finish(
        self,
        assumptions: &[(JudgmentKind, u64, u64)],
        a: u64,
        b: u64,
        rank: u64,
    ) -> Certificate {
        self.finish_judgment(assumptions, JudgmentKind::DefEq, a, b, rank)
    }

    fn finish_judgment(
        mut self,
        assumptions: &[(JudgmentKind, u64, u64)],
        kind: JudgmentKind,
        a: u64,
        b: u64,
        rank: u64,
    ) -> Certificate {
        let mut boundary = MixedBoundary {
            imports: std::mem::take(&mut self.cert.imports)
                .into_iter()
                .map(ImportEntry::Declaration)
                .collect(),
            exports: std::mem::take(&mut self.cert.exports)
                .into_iter()
                .map(ExportEntry::Declaration)
                .collect(),
        };
        let judgment = |kind, left, right| Judgment {
            kind,
            left,
            right,
            kl: 0,
            kr: 0,
        };
        let start = boundary.imports.len();
        for &(kind, e, ty) in assumptions {
            boundary.imports.push(ImportEntry::Judgment {
                opening: judgment(kind, e, ty),
                core: hash::to_u32s(&hash::ZERO),
            });
        }
        boundary.exports.push(ExportEntry::Judgment {
            opening: judgment(kind, a, b),
            provider_rank: rank,
        });
        self.cert.boundary = Some(boundary);
        let packed = vlean_prove::kernel::normalize::certificate(self.cert.clone()).unwrap();
        let hashes = Hashes::build(&packed).unwrap();
        let packed_inputs = &packed.boundary.as_ref().unwrap().imports[start..];
        let inputs = &mut self.cert.boundary.as_mut().unwrap().imports[start..];
        for (packed, input) in packed_inputs.iter().zip(inputs) {
            let ImportEntry::Judgment { opening, .. } = packed else {
                unreachable!()
            };
            let ImportEntry::Judgment { core, .. } = input else {
                unreachable!()
            };
            let digest = |id| &hashes.values[&Node::Open(id)];
            let j = hash::judgment(
                opening.kind as u64,
                0,
                0,
                digest(opening.left),
                digest(opening.right),
            )
            .unwrap();
            *core = hash::to_u32s(&hash::core(
                &j.address,
                &j.info,
                &vlean_circuit::axiom::empty(),
            ));
        }
        self.cert
    }

    fn eta(mut self, f: u64, pi: u64) -> Certificate {
        let ExprNode::Pi { domain, body } = *expression(&self.cert, pi) else {
            panic!("expected function type")
        };
        // The left side is fun x => f x, so instantiating its body produces f z syntactically.
        let fvb = self.cert.stores.expressions.rows[f as usize].node.fvb;
        let s = self.expr(
            ExprNode::App {
                function: f,
                argument: self.var,
            },
            1,
            fvb,
        );
        let a = self.expr(ExprNode::Lam { domain, body: s }, 0, fvb);
        let d = fvb;
        let z = self.fvar(d, domain);
        let y = self.expr(
            ExprNode::App {
                function: f,
                argument: z,
            },
            0,
            d + 1,
        );
        let args = append(
            &mut self.cert.stores.expression_arrays,
            ExpressionArray {
                node: ArrayNode::Snoc {
                    prefix: self.nil,
                    entry: z,
                },
                len: 1,
                lbr: 0,
                fvb: d + 1,
            },
        );
        self.rule(
            "get-last",
            &[("a", args), ("p", self.nil), ("i", 0), ("e", z)],
            false,
        );
        self.rule("inst-skip", &[("e", f), ("s", args), ("k", 0)], false);
        self.rule(
            "inst-var",
            &[("e", self.var), ("s", args), ("k", 0), ("i", 0), ("x", z)],
            false,
        );
        self.rule(
            "inst-app",
            &[
                ("e", s),
                ("f", f),
                ("a", self.var),
                ("f_prime", f),
                ("a_prime", z),
                ("e_prime", y),
                ("s", args),
                ("k", 0),
            ],
            false,
        );
        // The codomains of both control function types are closed.
        self.rule("inst-skip", &[("e", body), ("s", args), ("k", 0)], false);
        let normal = self.normal(f, 2);
        let rank = self.rule(
            "defeq-eta",
            &[
                ("f_head", f),
                ("f_args", self.nil),
                ("a", a),
                ("A", domain),
                ("s", s),
                ("f", f),
                ("F", pi),
                ("P", pi),
                ("A_prime", domain),
                ("B", body),
                ("z", z),
                ("y", y),
                ("s_prime", y),
                ("args", args),
                ("nil", self.nil),
                ("d", d),
                ("strict", 1),
                ("premise_0_rank", 0),
                ("premise_4_rank", normal),
                ("U", body),
                ("V", body),
                ("premise_5_rank", 0),
            ],
            true,
        );
        self.finish(
            &[(JudgmentKind::Infer, f, pi), (JudgmentKind::Check, y, body)],
            a,
            f,
            rank,
        )
    }
}

fn assert_guard(
    m: &Mutations,
    control: Certificate,
    variant: Certificate,
    air: &str,
    reason: &str,
) {
    let control = verdict(m, &control);
    assert!(
        control.admitted(),
        "{:?} {:?} {:?}",
        control.reference,
        control.failing,
        control.unbalanced
    );
    let rejected = verdict(m, &variant);
    assert_eq!(rejected.failing, BTreeSet::from([air.into()]));
    assert!(rejected.unbalanced.is_empty(), "{:?}", rejected.unbalanced);
    let error = rejected.reference.unwrap_err();
    assert!(error.contains(reason), "{error}");
}

#[test]
fn eta_expansion_requires_a_non_lambda_side() {
    let m = Mutations::new();
    let eta = |lambda| {
        let mut t = Comparison::new();
        let domain = t.prop;
        let pi = t.expr(
            ExprNode::Pi {
                domain,
                body: domain,
            },
            0,
            0,
        );
        let f = if lambda {
            t.expr(
                ExprNode::Lam {
                    domain,
                    body: t.var,
                },
                0,
                0,
            )
        } else {
            t.fvar(0, pi)
        };
        t.eta(f, pi)
    };
    assert_guard(
        &m,
        eta(false),
        eta(true),
        "defeq-eta",
        "eta expansion needs a non-lambda side",
    );
}

#[test]
fn proof_irrelevance_cannot_skip_comparison_of_two_pi_types() {
    let m = Mutations::new();
    let irrel = |both_pi| {
        let mut t = Comparison::new();
        let prop = t.prop;
        let ty = t.expr(
            ExprNode::Pi {
                domain: prop,
                body: t.var,
            },
            0,
            0,
        );
        let a = t.expr(
            ExprNode::Pi {
                domain: prop,
                body: prop,
            },
            0,
            0,
        );
        let b = if both_pi {
            t.expr(
                ExprNode::Pi {
                    domain: prop,
                    body: a,
                },
                0,
                0,
            )
        } else {
            t.fvar(0, ty)
        };
        let left = t.normal(a, 1);
        let right = t.normal(b, 1);
        let rank = t.rule(
            "defeq-irrel",
            &[
                ("a", a),
                ("b", b),
                ("P", ty),
                ("Q", ty),
                ("S", prop),
                ("sort_l", prop),
                ("l", t.zero),
                ("strict", 1),
                ("premise_0_rank", 0),
                ("premise_1_rank", 0),
                ("premise_3_rank", 0),
                ("premise_5_rank", left),
                ("premise_6_rank", right),
            ],
            true,
        );
        t.finish(
            &[
                (JudgmentKind::Infer, a, ty),
                (JudgmentKind::Infer, b, ty),
                (JudgmentKind::Infer, ty, prop),
            ],
            a,
            b,
            rank,
        )
    };
    assert_guard(
        &m,
        irrel(false),
        irrel(true),
        "defeq-irrel",
        "proof irrelevance cannot precede comparison of matching binders",
    );
}

// The control is a constant of the same type whose slot is not unfoldable, so the two
// certificates differ only in the kind of the head's slot.
#[test]
fn eta_expansion_rejects_a_theorem_head() {
    let m = Mutations::new();
    let eta = |theorem| {
        let mut t = Comparison::new();
        let imported = |kinds: &[SlotKind]| {
            t.cert
                .slots
                .rows
                .iter()
                .find(|r| {
                    r.node.role == vlean_cert::SlotRole::Imported
                        && r.node.u == 0
                        && kinds.contains(&r.node.kind)
                })
                .map(|r| (r.seq, r.node.ty))
                .unwrap()
        };
        // ProofPackage.identity imports the theorem ProofPackage.witness, whose type is the
        // function type of the comparison, and the structure ProofPackage.
        let (witness, pi) = imported(&[SlotKind::Theorem]);
        let (slot, _) = if theorem {
            (witness, pi)
        } else {
            imported(&[SlotKind::Inductive, SlotKind::Constructor])
        };
        let levels = t
            .cert
            .stores
            .level_arrays
            .rows
            .iter()
            .find(|r| r.node.len == 0)
            .unwrap()
            .seq;
        let f = t.expr(ExprNode::Const { slot, levels }, 0, 0);
        t.eta(f, pi)
    };
    assert_guard(
        &m,
        eta(false),
        eta(true),
        "defeq-eta",
        "late equality has an unfoldable head",
    );
}

// The assumptions isolate branches whose syntactic shapes need not occur in a
// homogeneous kernel derivation. Both controls must replay and satisfy the AIR.
#[test]
fn guarded_lambda_check_and_k_sort_reduction_require_the_exact_provider() {
    let m = Mutations::new();
    for unit in [true, false] {
        let (source, name, rule) = if unit {
            (VERIFY, "verUnitApp", "defeq-unit")
        } else {
            (ADMISSION, "computedTruth", "red-iota-k")
        };
        let mut t = Comparison::from_certificate(emit(source, &[name]));
        let mut row = t
            .cert
            .rules
            .iter()
            .find(|r| r.rule == rule)
            .unwrap()
            .clone();
        if unit {
            assert_eq!(number(&row, "check_lambda"), 0, "verUnitApp ordinary route");
        }
        let domain = t.prop;
        let pi = t.expr(
            ExprNode::Pi {
                domain,
                body: domain,
            },
            0,
            0,
        );
        let mut assumptions = vec![];
        let (kind, a, b) = if unit {
            let b = t.expr(
                ExprNode::Lam {
                    domain,
                    body: t.var,
                },
                0,
                0,
            );
            assumptions.extend([
                (JudgmentKind::Infer, b, pi),
                (JudgmentKind::Check, b, pi),
                (JudgmentKind::DefEq, number(&row, "T"), pi),
            ]);
            let normal = t.normal(b, 2);
            for (field, val) in [
                ("b", b),
                ("B", pi),
                ("b_head", b),
                ("b_args", t.nil),
                ("check_lambda", 1),
                ("strict", 1),
                ("premise_4_rank", 0),
                ("premise_5_rank", 0),
                ("premise_7_rank", normal),
                ("premise_8_rank", 0),
            ] {
                row.fields.insert(field.into(), Field::Integer(val));
            }
            (JudgmentKind::DefEq, number(&row, "a"), b)
        } else {
            assumptions.extend([
                (JudgmentKind::Infer, number(&row, "major_type"), pi),
                (JudgmentKind::Red, pi, number(&row, "major_sort")),
            ]);
            for (field, val) in [
                ("major_sort_ty", pi),
                ("premise_7_rank", 0),
                ("premise_8_rank", 0),
            ] {
                row.fields.insert(field.into(), Field::Integer(val));
            }
            (
                JudgmentKind::Red,
                number(&row, "e"),
                number(&row, "e_prime"),
            )
        };
        let rank = t.cert.rules.iter().filter_map(|r| r.rank).max().unwrap() + 1;
        row.rank = Some(rank);
        t.cert.rules.push(row);
        let mut cert = t.finish_judgment(&assumptions, kind, a, b, rank);
        let control = verdict(&m, &cert);
        assert!(
            control.reference.is_ok()
                && control.failing.is_empty()
                && control.unbalanced.is_empty(),
            "{rule}: {:?} {:?} {:?}",
            control.reference,
            control.failing,
            control.unbalanced
        );
        if unit {
            assert_eq!(number(cert.rules.last().unwrap(), "check_lambda"), 1);
            let mut bypass = cert.clone();
            let row = bypass.rules.last_mut().unwrap();
            row.fields.insert("check_lambda".into(), Field::Integer(0));
            row.fields.remove("premise_8_rank");
            let refusal = verdict(&m, &bypass);
            assert!(refusal
                .reference
                .unwrap_err()
                .contains("incorrect unit typing guard"));
            assert_eq!(refusal.failing, ["defeq-unit".to_owned()].into());
            assert!(refusal.unbalanced.is_empty());

            // Suppress either derived tag test as well as the serialized gate.
            // Keep the genuine authenticated expression kinds.
            use vlean_circuit::air::{Bus, Cell, Column};
            for guard in ["b", "B"] {
                let mut traces = m.traces(&cert);
                let (air, rows) = rule_rows(&m.circuit, &traces, "defeq-unit");
                let vlean_circuit::Table::Single(spec) = &m.circuit.tables()[air - IMPORTS_AIR]
                else {
                    unreachable!()
                };
                let matrix = &mut traces[air].as_mut().unwrap().matrix;
                let check = spec.input_column("check_lambda").unwrap();
                let index = *rows
                    .iter()
                    .find(|&&i| matrix.values[i * matrix.width + check] == F::ONE)
                    .unwrap();
                let cells = &mut matrix.values[index * matrix.width..(index + 1) * matrix.width];
                let mut layout = (**spec).clone();
                let b = layout.input(guard);
                let kind = spec
                    .columns()
                    .iter()
                    .position(|c| matches!(c,Column::Record(Bus::Expr,e,0) if e==&b))
                    .unwrap();
                let zero=spec.columns().iter().position(|c|matches!(c,Column::Zero(e) if {
                e.eval(|cell|match cell {Cell::Local(i) if i==kind=>F::ONE,_=>F::ZERO}) -
                e.eval(|_|F::ZERO)==F::ONE
                && e.eval(|cell| match cell { Cell::Local(i)=>cells[i], _=>unreachable!()})==F::ZERO
            })).unwrap();
                assert_eq!(cells[zero], F::ONE);
                cells[zero] = F::ZERO;
                cells[check] = F::ZERO;
                use p3_field::PrimeField32;
                for (i, column) in spec.columns().iter().enumerate() {
                    let eval = |e: &vlean_circuit::air::E| {
                        e.eval(|cell| match cell {
                            Cell::Local(i) => cells[i],
                            _ => unreachable!(),
                        })
                    };
                    cells[i] = match column {
                        Column::Product(a, b) => eval(a) * eval(b),
                        Column::Low(e) => F::from_u32(eval(e).as_canonical_u32() & 0xffff),
                        Column::High(e) => F::from_u32(eval(e).as_canonical_u32() >> 16),
                        _ => cells[i],
                    };
                }
                let dag = &m.vk.inner.per_air[air].symbolic_constraints.constraints;
                let values = vlean_prove::kernel::interactions::eval_all(
                    &dag.nodes,
                    cells,
                    cells,
                    &[],
                    false,
                    false,
                );
                let residuals: Vec<_> = dag
                    .constraint_idx
                    .iter()
                    .map(|&i| values[i])
                    .filter(|&v| v != F::ZERO)
                    .collect();
                // The authenticated tag matches LAM (b) or PI (B).
                // In either half, inv * diff = 1 - zero is violated.
                assert_eq!(
                    residuals,
                    [-F::ONE],
                    "defeq-unit forged non-lambda tag test"
                );
                super::super::premise_controls::reject_exact(
                    &m,
                    &traces,
                    &["defeq-unit"],
                    &[Bus::Check, Bus::Range, Bus::Range12],
                    &format!("defeq-unit {guard} check gate"),
                );
            }
        }
        cert.rules
            .last_mut()
            .unwrap()
            .fields
            .insert("premise_8_rank".into(), Field::Integer(rank - 1));
        assert!(rejected(&m, rule, &cert).contains("premise 8"));
    }
}

#[test]
fn unit_lambda_with_a_non_pi_type_skips_the_guarded_check() {
    let m = Mutations::new();
    let mut t = Comparison::from_certificate(emit(VERIFY, &["verUnitApp"]));
    let mut row = t
        .cert
        .rules
        .iter()
        .find(|r| r.rule == "defeq-unit")
        .unwrap()
        .clone();
    let non_pi = t.prop;
    let b = t.expr(
        ExprNode::Lam {
            domain: t.prop,
            body: t.var,
        },
        0,
        0,
    );
    let normal = t.normal(b, 2);
    let a = number(&row, "a");
    let target_type = number(&row, "T");
    for (field, value) in [
        ("b", b),
        ("B", non_pi),
        ("b_head", b),
        ("b_args", t.nil),
        ("check_lambda", 0),
        ("strict", 1),
        ("premise_4_rank", 0),
        ("premise_5_rank", 0),
        ("premise_7_rank", normal),
    ] {
        row.fields.insert(field.into(), Field::Integer(value));
    }
    row.fields.remove("premise_8_rank");
    let rank = t.cert.rules.iter().filter_map(|r| r.rank).max().unwrap() + 1;
    row.rank = Some(rank);
    t.cert.rules.push(row);
    // As in the neighbouring controls, the judgment boundary supplies the type
    // assumptions. There is deliberately no Check(b, B) provider.
    let cert = t.finish_judgment(
        &[
            (JudgmentKind::Infer, b, non_pi),
            (JudgmentKind::DefEq, target_type, non_pi),
        ],
        JudgmentKind::DefEq,
        a,
        b,
        rank,
    );
    assert!(matches!(
        cert.stores.expressions.rows[b as usize].node.node,
        ExprNode::Lam { .. }
    ));
    assert!(!matches!(
        cert.stores.expressions.rows[non_pi as usize].node.node,
        ExprNode::Pi { .. }
    ));
    assert_eq!(number(cert.rules.last().unwrap(), "check_lambda"), 0);
    let control = verdict(&m, &cert);
    assert!(
        control.reference.is_ok() && control.failing.is_empty() && control.unbalanced.is_empty(),
        "lambda with non-Pi type: {:?} {:?} {:?}",
        control.reference,
        control.failing,
        control.unbalanced
    );
}
