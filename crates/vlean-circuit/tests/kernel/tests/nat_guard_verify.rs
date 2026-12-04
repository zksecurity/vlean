//! Independent verification of the evaluation-guard follow-up (`docs/rules.md` section 7.4).
//!
//! `tests/lean/NatGuardVerify.lean` states declarations with opaque stand-ins: `P` for
//! `Nat.pow`, `Uq` and `Fq` for the definitions `Ug` and `Fg`. The honest recorder records a
//! derivation that never evaluates the power; `genuine` then replaces each stand-in's import
//! by the genuine leaf. Nothing else changes, so the result is a certificate a prover could
//! submit for the genuine declaration. `tests/lean/NatGuardVerifyKernel.lean` gives the verdict
//! of Lean 4.36.0 on each genuine declaration: refused for every choice of hints.
//!
//! The tests pin the surviving differences and check that the restricted rules reject
//! late eta on reducible heads and proof irrelevance on two lambdas.
mod late_comparison;

use super::*;
use nested::Mutations;
use std::collections::{BTreeMap, BTreeSet};

const VERIFY: &str = include_str!("../../../../../tests/lean/NatGuardVerify.ndjson");

fn histogram(cert: &Certificate) -> BTreeMap<&str, usize> {
    let mut rules = BTreeMap::new();
    for row in &cert.rules {
        *rules.entry(row.rule.as_str()).or_insert(0) += 1;
    }
    rules
}

/// Replace the import of the opaque stand-in `stand_in` in `cert` by the leaf of the genuine
/// definition `genuine`, which `donor` imports.
fn swap(
    cert: &mut Certificate,
    importer: &mut vlean_import::Import,
    donor: &Certificate,
    stand_in: &str,
    genuine: &str,
) {
    let digest = |importer: &mut vlean_import::Import, wanted: &str| {
        let name = importer
            .decls
            .iter()
            .find(|d| importer.name_string(d.name) == wanted)
            .unwrap_or_else(|| panic!("no declaration {wanted}"))
            .name;
        hash::to_u32s(&importer.name_digest(name))
    };
    let genuine_name = digest(importer, genuine);
    let donor_index = donor
        .slots
        .rows
        .iter()
        .position(|r| r.node.name == genuine_name)
        .unwrap_or_else(|| panic!("the donor does not use {genuine}"));
    let leaf = donor
        .imports
        .iter()
        .find(|i| i.slot == donor_index as u64)
        .unwrap_or_else(|| panic!("the donor does not import {genuine}"))
        .clone();
    let donor_slot = donor.slots.rows[donor_index].node.clone();
    assert_eq!(donor_slot.kind, SlotKind::Definition);

    let stand_in_name = digest(importer, stand_in);
    let index = cert
        .slots
        .rows
        .iter()
        .position(|r| r.node.name == stand_in_name)
        .unwrap_or_else(|| panic!("the certificate does not use {stand_in}"));
    let entry = cert
        .imports
        .iter_mut()
        .find(|i| i.slot == index as u64)
        .unwrap_or_else(|| panic!("{stand_in} is not imported"));
    // Same type expression and axioms, so every typing row stays as recorded.
    assert_eq!(entry.info_fields["type"], leaf.info_fields["type"]);
    assert_eq!(entry.axioms, leaf.axioms);
    entry.address = leaf.address;
    entry.info = leaf.info;
    entry.info_fields = leaf.info_fields.clone();
    entry.recursor_rules = leaf.recursor_rules.clone();
    entry.bind_type = true;
    entry.bind_value = false;
    let slot = &mut cert.slots.rows[index].node;
    assert_eq!(slot.kind, SlotKind::Opaque);
    slot.kind = SlotKind::Definition;
    slot.name = donor_slot.name;
    slot.name_components = donor_slot.name_components.clone();
    slot.value = None;
    cert.rules.retain(|r| r.rule != "digest");
}

/// The certificate of `names` with every stand-in of `swaps` (stand-in, genuine, donor
/// declaration) replaced by its genuine leaf.
fn genuine(names: &[&str], swaps: &[Swap]) -> Certificate {
    let (mut cert, mut importer) = emit_with_importer(VERIFY, names);
    for &(stand_in, genuine, donor) in swaps {
        let donor = emit(VERIFY, &[donor]);
        swap(&mut cert, &mut importer, &donor, stand_in, genuine);
    }
    cert
}

struct Verdict {
    reference: Result<(), String>,
    failing: BTreeSet<String>,
    unbalanced: BTreeSet<u16>,
}

impl Verdict {
    fn admitted(&self) -> bool {
        self.reference.is_ok() && self.failing.is_empty() && self.unbalanced.is_empty()
    }
    fn rejected_by_both(&self) -> bool {
        self.reference.is_err() && !(self.failing.is_empty() && self.unbalanced.is_empty())
    }
}

fn verdict(m: &Mutations, cert: &Certificate) -> Verdict {
    let reference = vlean_refcheck::check(cert)
        .map(|_| ())
        .map_err(|e| e.to_string());
    let traces = m.traces(cert);
    Verdict {
        reference,
        failing: m.failing_airs(&traces),
        unbalanced: m.unbalanced_buses(&traces),
    }
}

/// A stand-in, the genuine definition, and a declaration of the corpus that uses the latter.
type Swap = (&'static str, &'static str, &'static str);
/// A target, the declarations of its certificate, its stand-ins, and a rule it uses.
type Target = (
    &'static str,
    &'static [&'static str],
    &'static [Swap],
    &'static str,
);
const POW: Swap = ("P", "Nat.pow", "verPowDecl");

/// Declarations that Lean 4.36.0 refuses for every choice of hints and K admits. Each entry:
/// the target, the declarations of its certificate, the stand-ins to replace, and a rule its
/// derivation uses.
const ADMITTED_AND_REFUSED: &[Target] = &[
    // `is_def_eq_app` evaluates the arguments before the unit-like test.
    ("verUnitApp", &["verUnitApp"], &[POW], "defeq-unit"),
    // `to_cnstr_when_K` succeeds with the genuine power and the kernel reduces what
    // `stuck-rec-opaque` calls stuck.
    ("verKReduces", &["verKReduces"], &[POW], "stuck-rec-opaque"),
    // The kernel compares a let variable with a copy of its value through `whnf_core`.
    ("verLet", &["verLet"], &[POW], "check-let"),
];

#[test]
fn open_gap_unit_argument_comparison_k_recursor_and_let_remain_admitted() {
    let m = Mutations::new();
    for &(name, names, swaps, rule) in ADMITTED_AND_REFUSED {
        let standin = emit(VERIFY, names);
        vlean_refcheck::check(&standin).unwrap_or_else(|e| panic!("{name}: {e}"));
        m.honest(&standin);
        let rules = histogram(&standin);
        assert!(
            rules.contains_key(rule),
            "{name} does not use {rule}: {rules:?}"
        );
        let cert = genuine(names, swaps);
        let v = verdict(&m, &cert);
        eprintln!(
            "{name}: reference {:?}, failing {:?}, unbalanced {:?}",
            v.reference, v.failing, v.unbalanced
        );
        assert!(
            v.admitted(),
            "{name}: {:?} {:?} {:?}",
            v.reference,
            v.failing,
            v.unbalanced
        );
        m.honest(&cert);
    }
}

#[test]
fn late_equality_rules_reject_unfoldable_heads() {
    let m = Mutations::new();
    let cases: &[Target] = &[
        // Lazy delta unfolds `Ug` before structure eta.
        (
            "verUnitDelta",
            &["verUnitDelta"],
            &[POW, ("Uq", "Ug", "verUgDecl")],
            "defeq-struct",
        ),
        // With neither side a constructor, the comparison uses the unit-like test.
        (
            "verUnitDeltaOpaque",
            &["verUnitDeltaOpaque"],
            &[POW, ("Uq", "Ug", "verUgDecl")],
            "defeq-unit",
        ),
        // Lazy delta unfolds `Fg` before eta expansion.
        (
            "verEtaDelta",
            &["verEtaDelta"],
            &[POW, ("Fq", "Fg", "verFgDecl")],
            "defeq-eta",
        ),
    ];
    for &(name, names, swaps, rule) in cases {
        let standin = emit(VERIFY, names);
        assert!(histogram(&standin).contains_key(rule), "{name}");
        m.honest(&standin);
        let v = verdict(&m, &genuine(names, swaps));
        let (air, _) = m.circuit.locate(rule).unwrap();
        let air = m.circuit.air_name(air).unwrap();
        assert_eq!(v.failing, BTreeSet::from([air.to_owned()]), "{name}");
        assert!(v.unbalanced.is_empty(), "{name}: {:?}", v.unbalanced);
        assert!(
            v.reference
                .unwrap_err()
                .contains("late equality has an unfoldable head"),
            "{name}",
        );
    }
}

fn expression(cert: &Certificate, id: u64) -> &ExprNode {
    let store = &cert.stores.expressions;
    &store
        .rows
        .iter()
        .find(|r| r.id(store.providers) == Some(id))
        .unwrap()
        .node
        .node
}

fn is_lambda(cert: &Certificate, id: u64) -> bool {
    matches!(expression(cert, id), ExprNode::Lam { .. })
}

/// Two lambda proofs, `fun h => Nat.rec trivial s big` and `fun h => trivial`. Lean 4.36.0
/// refuses `verLam` with the genuine power for every choice of hints: `quick_is_def_eq` compares
/// two lambdas binder by binder and takes the bodies through `whnf_core`, which evaluates the
/// major premise, before proof irrelevance. The recorded derivation follows that order
/// (`defeq-lam`, then `defeq-irrel` on the bodies with `Normal` of the recursor application),
/// so it fails with the genuine power. `defeq-irrel` on the two lambdas themselves needs only
/// `Normal(lambda, 1)`, which `shape-other` gives, and the types of the lambdas. The two control
/// declarations, which Lean accepts, provide every premise. K rejects the rule on matching binders.
#[test]
fn proof_irrelevance_cannot_skip_the_kernels_lambda_comparison() {
    let m = Mutations::new();
    let names = ["verLamA", "verLamB", "verLam"];
    let base = genuine(&names, &[POW]);
    let v = verdict(&m, &base);
    assert!(v.rejected_by_both(), "{:?} {:?}", v.reference, v.failing);
    assert!(v
        .reference
        .as_ref()
        .unwrap_err()
        .contains("stuck constant must be an axiom or opaque"));

    // The comparison of the two lambdas, as recorded.
    let target = base
        .rules
        .iter()
        .position(|r| {
            r.rule == "defeq-lam"
                && is_lambda(&base, number(r, "a"))
                && is_lambda(&base, number(r, "b"))
                && r.fields.contains_key("premise_1_rank")
        })
        .expect("the lambda comparison");
    let (big, trivial, rank) = (
        number(&base.rules[target], "a"),
        number(&base.rules[target], "b"),
        base.rules[target].rank.unwrap(),
    );
    // The controls: each lambda against the opaque `cT` by proof irrelevance.
    let control = |lambda: u64| {
        base.rules
            .iter()
            .find(|r| r.rule == "defeq-irrel" && number(r, "a") == lambda)
            .expect("the control comparison")
    };
    let (left, right) = (control(big), control(trivial));
    assert_eq!(number(left, "Q"), number(right, "P"));
    assert_eq!(number(left, "b"), number(right, "b"));
    let mut cert = base.clone();
    let row = &mut cert.rules[target];
    row.rule = "defeq-irrel".into();
    row.fields.clear();
    for (key, value) in [
        ("a", big),
        ("b", trivial),
        ("P", number(left, "P")),
        ("Q", number(left, "Q")),
        ("S", number(left, "S")),
        ("sort_l", number(left, "sort_l")),
        ("l", number(left, "l")),
        ("strict", 1),
        ("premise_0_rank", number(left, "premise_0_rank")),
        ("premise_1_rank", number(left, "premise_1_rank")),
        ("premise_3_rank", number(right, "premise_0_rank")),
        ("premise_4_rank", number(left, "premise_4_rank")),
        ("premise_5_rank", number(left, "premise_5_rank")),
        ("premise_6_rank", number(right, "premise_5_rank")),
    ] {
        row.fields.insert(key.into(), Field::Integer(value));
    }
    assert!(!left.fields.contains_key("premise_2_rank"));
    for key in [
        "premise_0_rank",
        "premise_1_rank",
        "premise_3_rank",
        "premise_4_rank",
        "premise_5_rank",
        "premise_6_rank",
    ] {
        assert!(number(&cert.rules[target], key) < rank, "{key}");
    }
    // Drop the recorded comparison of the bodies and its evidence about the power.
    let body = number(&base.rules[target], "s_prime");
    let power: Vec<u64> = base
        .rules
        .iter()
        .filter(|r| r.rule == "stuck-const")
        .map(|r| number(r, "w"))
        .collect();
    cert.rules.retain(|r| {
        !(r.rule == "stuck-const"
            || (r.rule == "stuck-rec" && power.contains(&number(r, "m")))
            || (r.rule == "normal-stuck" && number(r, "e") == body)
            || (r.rule == "defeq-irrel" && number(r, "a") == body))
    });
    assert_eq!(cert.rules.len() + 4, base.rules.len());
    let v = verdict(&m, &cert);
    assert_eq!(v.failing, BTreeSet::from(["defeq-irrel".into()]));
    assert!(v.unbalanced.is_empty(), "{:?}", v.unbalanced);
    assert!(v
        .reference
        .unwrap_err()
        .contains("proof irrelevance cannot precede comparison of matching binders"));
}

const RESIDUAL: &str = include_str!("../../../../../tests/lean/NatGuardResidual.ndjson");
const ORDER: &str = include_str!("../../../../../tests/lean/NatGuardOrder.ndjson");

/// `names` of `source` with its stand-in `P` replaced by the genuine `Nat.pow` leaf.
fn genuine_pow(source: &str, donor: &str, names: &[&str]) -> Certificate {
    let (mut cert, mut importer) = emit_with_importer(source, names);
    let donor = emit(source, &[donor]);
    swap(&mut cert, &mut importer, &donor, "P", "Nat.pow");
    cert
}

/// Turn row `i` into a row of `rule`. A field of the new schema takes its value from
/// `values`, else from the old row, else 0. A premise rank is present as the schema says,
/// with the old rank or one below the row's.
fn retarget(cert: &mut Certificate, i: usize, rule: &str, values: &[(&str, u64)]) {
    let schema = vlean_cert::schema::catalog().rule(rule).unwrap();
    let old = cert.rules[i].clone();
    let rank = old.rank.unwrap_or(1);
    let pick = |key: &str, default: u64| {
        values
            .iter()
            .find(|(k, _)| *k == key)
            .map(|(_, v)| *v)
            .or(match old.fields.get(key) {
                Some(Field::Integer(n)) => Some(*n),
                _ => None,
            })
            .unwrap_or(default)
    };
    let mut fields = vlean_cert::Fields::new();
    for key in schema.fields.keys() {
        fields.insert(key.clone(), Field::Integer(pick(key, 0)));
    }
    for (index, premise) in schema.premises.iter().enumerate() {
        let required = match (&premise.optional_equal, &premise.present_if) {
            (Some([l, r]), _) => fields[l] != fields[r],
            (None, Some(flag)) => fields[flag] == Field::Integer(1),
            (None, None) => true,
        };
        if required {
            let key = format!("premise_{index}_rank");
            let value = pick(&key, rank.saturating_sub(1));
            fields.insert(key, Field::Integer(value));
        }
    }
    cert.rules[i].rule = rule.into();
    cert.rules[i].fields = fields;
    if !schema.ranked {
        cert.rules[i].rank = None;
    }
}

/// Whether both checkers reject, with the reference checker's reason. A certificate the
/// witness builder cannot lay out counts as rejected by the circuit path.
fn rejected(m: &Mutations, label: &str, cert: &Certificate) -> String {
    let reference = vlean_refcheck::check(cert)
        .map(|_| ())
        .map_err(|e| e.to_string());
    let reason = reference
        .as_ref()
        .err()
        .cloned()
        .unwrap_or_else(|| panic!("{label}: the reference checker accepts"));
    let circuit = catch_unwind(AssertUnwindSafe(|| {
        let traces = m.traces(cert);
        (m.failing_airs(&traces), m.unbalanced_buses(&traces))
    }));
    match circuit {
        Ok((failing, unbalanced)) => {
            assert!(
                !(failing.is_empty() && unbalanced.is_empty()),
                "{label}: the circuit accepts"
            );
            eprintln!("{label}: {reason}; failing {failing:?}, unbalanced {unbalanced:?}");
        }
        Err(_) => eprintln!("{label}: {reason}; no witness layout"),
    }
    reason
}

/// Attempts to repair `revIIa` (`Nat.rec 0 s big = Nat.rec (0 + 0) s big`, refused by Lean for
/// every choice of hints) with the genuine power. The recorded certificate fails at
/// `stuck-const` for the power. Each attempt replaces the evidence that the recursor
/// application is unchanged under `whnf_core` by another rule's.
#[test]
fn the_recursor_major_cannot_be_called_normal_another_way() {
    let m = Mutations::new();
    let base = genuine_pow(RESIDUAL, "revPowDecl", &["revIIa"]);
    let power = base
        .rules
        .iter()
        .position(|r| r.rule == "stuck-const")
        .expect("the power's stuck row");
    let (w, head, args) = (
        number(&base.rules[power], "w"),
        number(&base.rules[power], "head"),
        number(&base.rules[power], "args"),
    );
    let recursor = base
        .rules
        .iter()
        .position(|r| r.rule == "stuck-rec" && number(r, "m") == w)
        .expect("the recursor's stuck row");
    let subject = number(&base.rules[recursor], "w");
    let normal = base
        .rules
        .iter()
        .position(|r| r.rule == "normal-stuck" && number(r, "e") == subject)
        .expect("the recursor's normal row");
    let without = |cert: &mut Certificate, rules: &[&str]| {
        cert.rules.retain(|r| {
            !(rules.contains(&r.rule.as_str())
                && [w, subject]
                    .contains(&number(r, if r.rule == "normal-stuck" { "e" } else { "w" })))
        });
    };

    // The power's head is a theorem: `stuck-rec-opaque` for a theorem-headed major.
    let mut cert = base.clone();
    retarget(
        &mut cert,
        recursor,
        "stuck-rec-opaque",
        &[
            ("k", 0),
            ("thm", 1),
            ("m_stuck", 0),
            ("m_head", head),
            ("m_args", args),
        ],
    );
    without(&mut cert, &["stuck-const"]);
    rejected(&m, "theorem-headed major", &cert);

    // `Nat.rec` is K-like.
    let mut cert = base.clone();
    retarget(
        &mut cert,
        recursor,
        "stuck-rec-opaque",
        &[
            ("k", 1),
            ("thm", 0),
            ("m_stuck", 1),
            ("m_head", head),
            ("m_args", args),
        ],
    );
    rejected(&m, "K-like Nat.rec", &cert);

    // The power is a free-variable, projection, quotient or successor head.
    for rule in [
        "stuck-fvar",
        "stuck-proj",
        "stuck-quot",
        "stuck-rec",
        "stuck-rec-one",
    ] {
        let mut cert = base.clone();
        retarget(
            &mut cert,
            power,
            rule,
            &[("m", w), ("x", w), ("major", w), ("n", 1)],
        );
        rejected(&m, rule, &cert);
    }

    // The application stops before its major premise. Both sides' rows are replaced, so the
    // only claims left are the forged ones.
    let recursors: Vec<usize> = base
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.rule == "stuck-rec")
        .map(|(i, _)| i)
        .collect();
    assert_eq!(recursors.len(), 2);
    for (np, ni) in [(3, 0), (4, 0), (3, 1)] {
        let mut cert = base.clone();
        for &i in &recursors {
            let row = base.rules[i].clone();
            let normal = base
                .rules
                .iter()
                .position(|r| r.rule == "normal-stuck" && number(r, "e") == number(&row, "w"))
                .expect("a normal row");
            retarget(
                &mut cert,
                normal,
                "normal-partial-rec",
                &[
                    ("head", number(&row, "head")),
                    ("args", number(&row, "args")),
                    ("c", number(&row, "r")),
                    ("us", number(&row, "us")),
                    ("np", np),
                    ("ni", ni),
                    ("premise_0_rank", number(&row, "premise_0_rank")),
                ],
            );
        }
        cert.rules
            .retain(|r| r.rule != "stuck-const" && r.rule != "stuck-rec");
        let reason = rejected(&m, &format!("partial recursor {np}+{ni}"), &cert);
        assert!(reason.contains("normal-partial-rec"), "{reason}");
    }
    let (rec, us) = (
        number(&base.rules[recursor], "r"),
        number(&base.rules[recursor], "us"),
    );
    let (rec_head, rec_args) = (
        number(&base.rules[recursor], "head"),
        number(&base.rules[recursor], "args"),
    );

    // The application has a shape.
    for rule in ["shape-const", "shape-other"] {
        let mut cert = base.clone();
        retarget(&mut cert, normal, "normal-shape", &[]);
        retarget(
            &mut cert,
            recursor,
            rule,
            &[
                ("e", subject),
                ("head", rec_head),
                ("args", rec_args),
                ("c", rec),
                ("us", us),
            ],
        );
        without(&mut cert, &["stuck-const"]);
        rejected(&m, rule, &cert);
    }

    // The application is a primitive application and needs no `Normal`.
    let mut cert = base.clone();
    let congruence = base
        .rules
        .iter()
        .position(|r| r.rule == "defeq-app-ev" && number(r, "a") == subject)
        .expect("the congruence row");
    for key in ["a_normal", "b_normal"] {
        cert.rules[congruence]
            .fields
            .insert(key.into(), Field::Integer(0));
    }
    for key in ["premise_4_rank", "premise_5_rank"] {
        cert.rules[congruence].fields.remove(key);
    }
    without(&mut cert, &["stuck-const", "stuck-rec", "normal-stuck"]);
    rejected(&m, "no Normal", &cert);
}

/// The free-variable exemption cannot serve a strict consumer whatever the rows claim:
/// with every row of `ordOpenArg` marked strict and its consumer `check-app`, the
/// `defeq-delta-nat` row that unfolds the power beside a free variable fails.
#[test]
fn an_exempt_comparison_cannot_be_marked_strict() {
    let m = Mutations::new();
    let base = emit(ORDER, &["ordOpenArg"]);
    vlean_refcheck::check(&base).unwrap();
    let exempt: Vec<usize> = base
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.fields.get("strict") == Some(&Field::Integer(0)))
        .map(|(i, _)| i)
        .collect();
    assert!(!exempt.is_empty());
    eprintln!(
        "exempt rows: {:?}",
        exempt
            .iter()
            .map(|&i| base.rules[i].rule.as_str())
            .collect::<Vec<_>>()
    );
    let mut cert = base.clone();
    for &i in &exempt {
        cert.rules[i]
            .fields
            .insert("strict".into(), Field::Integer(1));
    }
    let open = cert
        .rules
        .iter()
        .position(|r| r.rule == "check-app-open" && r.fields.contains_key("premise_3_rank"))
        .expect("the open consumer");
    retarget(&mut cert, open, "check-app", &[]);
    let reason = rejected(&m, "all strict", &cert);
    assert!(reason.contains("lazy delta evaluates"), "{reason}");
}

/// What a single-cell change does to an honest row.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Effect {
    /// A constraint of the row (or of the previous row) fails.
    Constraint,
    /// Constraints hold and some lookup of the row changes: it needs another provider.
    Lookup,
    /// Constraints hold and only a provider multiplicity changes.
    Multiplicity,
    /// Nothing observable changes.
    Free,
    /// Constraints hold, no lookup changes, and a provided message changes.
    ProvidedMessage(Vec<u16>),
}

fn cell_effects(
    m: &Mutations,
    traces: &vlean_prove::kernel::interactions::Traces,
    air: usize,
    r: usize,
) -> Vec<(usize, Effect)> {
    use vlean_prove::kernel::interactions::eval_all;
    let trace = traces[air].as_ref().unwrap();
    let width = trace.matrix.width;
    let height = trace.matrix.values.len() / width;
    let row = |i: usize| &trace.matrix.values[i * width..(i + 1) * width];
    let dag = &m.vk.inner.per_air[air].symbolic_constraints;
    let eval = |i: usize, local: &[F], next: &[F]| {
        eval_all(
            &dag.constraints.nodes,
            local,
            next,
            &trace.public_values,
            i == 0,
            i + 1 == height,
        )
    };
    let prev = (r + height - 1) % height;
    let next = (r + 1) % height;
    let before = [eval(prev, row(prev), row(r)), eval(r, row(r), row(next))];
    let mut out = Vec::new();
    for col in 0..width {
        let mut worst = Effect::Constraint;
        for value in [row(r)[col] + F::ONE, F::ZERO, F::from_u32((1 << 30) + 7)] {
            if value == row(r)[col] {
                continue;
            }
            let mut mutated = row(r).to_vec();
            mutated[col] = value;
            let after = [
                eval(prev, row(prev), &mutated),
                eval(r, &mutated, row(next)),
            ];
            let local_ok = after.iter().all(|v| {
                dag.constraints
                    .constraint_idx
                    .iter()
                    .all(|&k| v[k] == F::ZERO)
            });
            if !local_ok {
                continue;
            }
            let (mut lookup, mut count, mut provided) = (false, false, Vec::new());
            for (b, a) in before.iter().zip(&after) {
                for ix in &dag.interactions {
                    let message = |v: &[F]| ix.message.iter().map(|&k| v[k]).collect::<Vec<_>>();
                    let (cb, ca) = (b[ix.count], a[ix.count]);
                    if cb == F::ZERO && ca == F::ZERO {
                        continue;
                    }
                    let same = message(b) == message(a);
                    if same && cb == ca {
                        continue;
                    }
                    // Lookups count 0 or 1. Providers count minus their multiplicity.
                    if [cb, ca].iter().all(|&c| c == F::ZERO || c == F::ONE) {
                        lookup = true;
                    } else if same {
                        count = true;
                    } else {
                        provided.push(ix.bus_index);
                    }
                }
            }
            let effect = if lookup {
                Effect::Lookup
            } else if !provided.is_empty() {
                provided.sort_unstable();
                provided.dedup();
                Effect::ProvidedMessage(provided)
            } else if count {
                Effect::Multiplicity
            } else {
                Effect::Free
            };
            worst = worst.max(effect);
        }
        out.push((col, worst));
    }
    out
}

/// Single-cell changes to honest rows of the rules the follow-up adds or widens and that the
/// existing sweep does not cover. No change may leave every constraint and lookup of the row
/// intact while the row provides a different fact.
#[test]
fn further_guard_rule_cells_cannot_change_a_provided_fact() {
    const RULES: &[&str] = &[
        "stuck-rec-one",
        "stuck-rec-opaque",
        "stuck-quot",
        "normal-partial-rec",
        "check-app",
        "check-app-open",
        "check-let",
        "red-iota-eta",
        "defeq-irrel",
        "defeq-proj",
        "defeq-eta",
        "defeq-struct",
        "defeq-unit",
        "defeq-symm",
        "defeq-lam",
        "defeq-pi",
        "eta-fields-snoc",
    ];
    let m = Mutations::new();
    let mut swept = BTreeSet::new();
    let certs = [
        emit(ORDER, &["ordAndRec"]),
        emit(ORDER, &["ordAccRec"]),
        emit(ORDER, &["ordQuotLift"]),
        emit(ORDER, &["ordPartialRec"]),
        emit(ORDER, &["ordEqRec"]),
        emit(ORDER, &["ordOpenArg"]),
        emit(ORDER, &["ordEager"]),
        emit(RESIDUAL, &["revIrrel"]),
        emit(RESIDUAL, &["revProj"]),
        emit(RESIDUAL, &["revEta"]),
        emit(VERIFY, &["verUnitApp"]),
        emit(VERIFY, &["verUnitDelta"]),
        emit(VERIFY, &["verEtaDelta"]),
        emit(VERIFY, &["verLet"]),
        emit(VERIFY, &["verLamA", "verLamB", "verLam"]),
    ];
    for cert in &certs {
        let traces = m.honest(cert);
        for &rule in RULES {
            let (air, _) = m.circuit.locate(rule).unwrap();
            if traces[air].is_none() {
                continue;
            }
            let (_, rows) = rule_rows(&m.circuit, &traces, rule);
            for &r in rows.iter().take(2) {
                swept.insert(rule);
                for (col, effect) in cell_effects(&m, &traces, air, r) {
                    assert!(
                        !matches!(effect, Effect::ProvidedMessage(_)),
                        "{rule} row {r} column {col}: {effect:?}"
                    );
                }
            }
        }
    }
    let missing: Vec<_> = RULES.iter().filter(|r| !swept.contains(*r)).collect();
    assert!(missing.is_empty(), "not swept: {missing:?}");
}

/// The slot of the declaration `name`.
fn slot_of(cert: &Certificate, importer: &mut vlean_import::Import, name: &str) -> u64 {
    let id = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == name)
        .unwrap_or_else(|| panic!("no declaration {name}"))
        .name;
    let digest = hash::to_u32s(&importer.name_digest(id));
    cert.slots
        .rows
        .iter()
        .position(|r| r.node.name == digest)
        .unwrap_or_else(|| panic!("the certificate does not use {name}")) as u64
}

/// Whether `id` is the constant of `slot` applied to `count` arguments.
fn applies(cert: &Certificate, mut id: u64, slot: u64, count: usize) -> bool {
    let mut seen = 0;
    while let ExprNode::App { function, .. } = expression(cert, id) {
        id = *function;
        seen += 1;
    }
    seen == count && matches!(expression(cert, id), ExprNode::Const { slot: s, .. } if *s == slot)
}

/// (prefix) `Dg 0 big = Eg (0 + 0) big` for two definitions `Dg`, `Eg` with the body
/// `fun x => Nat.rec x step`. Lean 4.36.0 refuses it with the genuine power for all sixteen
/// pairs of hint kinds (`NatGuardVerifyKernel.lean`): lazy delta unfolds a whole application and
/// `whnf_core` evaluates the major premise. The recorded derivation follows that and fails with
/// the genuine power. K's plain `defeq-app` needs `Shape` of the two applications, which a
/// definition head gives, and `DefEq(Dg 0, Eg (0 + 0))`, which never meets the major premise.
/// The three controls, which Lean accepts, provide those facts. K admits the result.
#[test]
fn open_gap_congruence_on_two_definitions_skips_the_kernels_unfolding() {
    let m = Mutations::new();
    let names = ["verPrefixCtl", "verPrefixL", "verPrefixR", "verPrefix"];
    let (mut base, mut importer) = emit_with_importer(VERIFY, &names);
    let donor = emit(VERIFY, &["verPowDecl"]);
    swap(&mut base, &mut importer, &donor, "P", "Nat.pow");
    let v = verdict(&m, &base);
    assert!(v.rejected_by_both(), "{:?} {:?}", v.reference, v.failing);
    let (dg, eg) = (
        slot_of(&base, &mut importer, "Dg"),
        slot_of(&base, &mut importer, "Eg"),
    );
    let congruence = |slot: u64| {
        base.rules
            .iter()
            .find(|r| {
                r.rule == "defeq-app"
                    && applies(&base, number(r, "a"), slot, 2)
                    && applies(&base, number(r, "b"), slot, 2)
            })
            .expect("a control congruence")
    };
    let (left, right) = (congruence(dg), congruence(eg));
    let (t, f, x) = (number(left, "a"), number(left, "f"), number(left, "x"));
    let (s, g, y) = (number(right, "b"), number(right, "g"), number(right, "y"));
    assert_eq!(x, y);
    // `DefEq(Dg 0, Eg (0 + 0))` from the first control.
    let prefix = base
        .rules
        .iter()
        .find(|r| {
            r.rule.starts_with("defeq-")
                && r.fields.get("a") == Some(&Field::Integer(f))
                && r.fields.get("b") == Some(&Field::Integer(g))
                && number(r, "strict") == 1
        })
        .expect("the function parts' comparison");
    let prefix_rank = prefix.rank.unwrap();
    // The recorded comparison of the two applications.
    let target = base
        .rules
        .iter()
        .position(|r| {
            r.rule.starts_with("defeq-")
                && r.fields.get("a") == Some(&Field::Integer(t))
                && r.fields.get("b") == Some(&Field::Integer(s))
        })
        .expect("the applications' comparison");
    let rank = base.rules[target].rank.unwrap();
    eprintln!(
        "recorded {} at rank {rank}; prefix comparison {} at rank {prefix_rank}",
        base.rules[target].rule, prefix.rule
    );
    assert!(prefix_rank < rank);
    let mut cert = base.clone();
    let row = &mut cert.rules[target];
    row.rule = "defeq-app".into();
    row.fields.clear();
    for (key, value) in [
        ("a", t),
        ("b", s),
        ("f", f),
        ("x", x),
        ("g", g),
        ("y", y),
        ("strict", 1),
        ("premise_0_rank", prefix_rank),
    ] {
        row.fields.insert(key.into(), Field::Integer(value));
    }
    // Drop the rows of the recorded derivation that the genuine power breaks.
    let mut target = target;
    let mut dropped = Vec::new();
    while let Err(error) = vlean_refcheck::check(&cert) {
        let error = error.to_string();
        let index: usize = error
            .strip_prefix("rule row ")
            .and_then(|rest| rest.split(' ').next())
            .and_then(|n| n.parse().ok())
            .unwrap_or_else(|| panic!("{error}"));
        assert_ne!(index, target, "{error}");
        assert!(!cert.rules[index].rule.starts_with("adm-"), "{error}");
        dropped.push(cert.rules.remove(index).rule);
        if index < target {
            target -= 1;
        }
        assert!(dropped.len() < 40, "{dropped:?}");
    }
    eprintln!("dropped {dropped:?}");
    let v = verdict(&m, &cert);
    assert!(
        v.admitted(),
        "{:?} {:?} {:?}",
        v.reference,
        v.failing,
        v.unbalanced
    );
    m.honest(&cert);
}

/// The head that a late equality rule excludes cannot be misreported. On each of the three
/// certificates that the restricted rules refuse, the row's head field is replaced by: the
/// subject itself with an empty argument array (with and without a forged `spine-head` row
/// for that application), another constant whose slot is not a definition or theorem, and an
/// expression that is not a constant. Every attempt is refused by the constraints or buses,
/// with a witness, and by the reference checker. The control: the stand-in certificate is
/// admitted, and the genuine one is refused by the unfoldable-head guard alone.
#[test]
fn late_equality_rules_require_the_authenticated_spine_head() {
    let m = Mutations::new();
    type Case = (
        &'static [&'static str],
        &'static [Swap],
        &'static str,
        [&'static str; 3],
    );
    let cases: &[Case] = &[
        (
            &["verUnitDelta"],
            &[POW, ("Uq", "Ug", "verUgDecl")],
            "defeq-struct",
            ["a", "a_head", "a_args"],
        ),
        (
            &["verUnitDeltaOpaque"],
            &[POW, ("Uq", "Ug", "verUgDecl")],
            "defeq-unit",
            ["a", "a_head", "a_args"],
        ),
        (
            &["verEtaDelta"],
            &[POW, ("Fq", "Fg", "verFgDecl")],
            "defeq-eta",
            ["f", "f_head", "f_args"],
        ),
    ];
    for &(names, swaps, rule, [subject_key, head_key, args_key]) in cases {
        let standin = verdict(&m, &emit(VERIFY, names));
        assert!(standin.admitted(), "{rule}: {:?}", standin.reference);
        let base = genuine(names, swaps);
        let v = verdict(&m, &base);
        let (air, _) = m.circuit.locate(rule).unwrap();
        assert_eq!(
            v.failing,
            BTreeSet::from([m.circuit.air_name(air).unwrap().into()])
        );
        assert!(v.unbalanced.is_empty(), "{rule}: {:?}", v.unbalanced);
        assert!(
            v.reference.unwrap_err().contains("unfoldable head"),
            "{rule}"
        );
        let unfoldable = |cert: &Certificate, id: u64| match expression(cert, id) {
            ExprNode::Const { slot, .. } => matches!(
                cert.slots.rows[*slot as usize].node.kind,
                SlotKind::Definition | SlotKind::Theorem
            ),
            _ => false,
        };
        let target = base
            .rules
            .iter()
            .position(|r| r.rule == rule && unfoldable(&base, number(r, head_key)))
            .unwrap_or_else(|| panic!("{rule}: no row with an unfoldable head"));
        let subject = number(&base.rules[target], subject_key);
        assert!(matches!(expression(&base, subject), ExprNode::App { .. }));
        let nil = base
            .stores
            .expression_arrays
            .rows
            .iter()
            .position(|row| row.node.len == 0)
            .unwrap() as u64;
        let ids = || 0..base.stores.expressions.rows.len() as u64;
        let other_constant = ids()
            .find(|&id| {
                matches!(expression(&base, id), ExprNode::Const { .. }) && !unfoldable(&base, id)
            })
            .unwrap();
        let not_constant = ids()
            .find(|&id| {
                !matches!(
                    expression(&base, id),
                    ExprNode::Const { .. } | ExprNode::App { .. }
                )
            })
            .unwrap();
        let mut attempts: Vec<(&str, Certificate)> = Vec::new();
        for (label, head, args, forge_spine) in [
            ("own head", subject, Some(nil), false),
            ("own head with a forged spine row", subject, Some(nil), true),
            ("another constant", other_constant, None, false),
            ("a non-constant head", not_constant, None, false),
        ] {
            let mut cert = base.clone();
            let row = &mut cert.rules[target];
            *row.fields.get_mut(head_key).unwrap() = Field::Integer(head);
            if let Some(args) = args {
                *row.fields.get_mut(args_key).unwrap() = Field::Integer(args);
            }
            if forge_spine {
                cert.rules.push(RuleInstance {
                    rule: "spine-head".into(),
                    fields: [
                        ("e".to_string(), Field::Integer(subject)),
                        ("as".to_string(), Field::Integer(nil)),
                    ]
                    .into_iter()
                    .collect(),
                    rank: None,
                });
            }
            attempts.push((label, cert));
        }
        // Every attempt escapes the unfoldable-head guard, so only the spine binding refuses it:
        // the forged row fails its own shape check, and every other attempt leaves the `Spine`
        // lookup of the late rule unmatched.
        for (label, cert) in attempts {
            let v = verdict(&m, &cert);
            let reason = v.reference.unwrap_err();
            eprintln!(
                "{rule}: {label}: {reason}; {:?} {:?}",
                v.failing, v.unbalanced
            );
            assert!(!reason.contains("unfoldable head"), "{rule}: {label}");
            if label.contains("forged") {
                assert!(
                    reason.contains("spine-head shape mismatch"),
                    "{rule}: {label}"
                );
                assert_eq!(v.failing, BTreeSet::from(["spine-head".into()]), "{rule}");
                assert!(v.unbalanced.is_empty(), "{rule}: {label}");
            } else {
                assert!(
                    reason.contains("missing structural premise Spine"),
                    "{rule}"
                );
                assert!(v.failing.is_empty(), "{rule}: {label}: {:?}", v.failing);
                assert_eq!(
                    v.unbalanced,
                    BTreeSet::from([vlean_circuit::air::Bus::Spine.index()]),
                    "{rule}"
                );
            }
        }
    }
}
