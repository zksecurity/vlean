//! What the kernel's reduction order and evaluation guards (`docs/rules.md` section 7.4)
//! require of a certificate.
//!
//! `tests/lean/NatGuardResidual.lean` and `tests/lean/NatGuardOrder.lean` state declarations
//! with an opaque stand-in `P` for `Nat.pow`, so the honest recorder (a port of the kernel)
//! records a derivation that never evaluates the power. `with_genuine_pow` then replaces the
//! import of `P` by the genuine `Nat.pow` leaf. Nothing else changes: the result is the
//! certificate a prover would submit for the `Nat.pow` declaration.
//! `tests/lean/NatGuardKernel.lean` gives the verdict of Lean 4.36.0 on each of those
//! declarations.
use super::*;
use nested::Mutations;
use std::collections::{BTreeMap, BTreeSet};
use vlean_circuit::air::Bus;

const RESIDUAL: &str = include_str!("../../../../../tests/lean/NatGuardResidual.ndjson");
const OPEN: &str = include_str!("../../../../../tests/lean/NatGuardOpen.ndjson");
const GUARDS: &str = include_str!("../../../../../tests/lean/NatGuards.ndjson");
const ORDER: &str = include_str!("../../../../../tests/lean/NatGuardOrder.ndjson");

fn histogram(cert: &Certificate) -> BTreeMap<&str, usize> {
    let mut rules = BTreeMap::new();
    for row in &cert.rules {
        *rules.entry(row.rule.as_str()).or_insert(0) += 1;
    }
    rules
}

/// The certificate of `names` from a stand-in corpus whose declaration `donor` uses the genuine
/// `Nat.pow`, with that leaf imported in place of `P`.
fn with_genuine_pow(source: &str, donor: &str, names: &[&str]) -> Certificate {
    let pow = hash::to_u32s(&hash::nat_pow_address());
    let donor = emit(source, &[donor]);
    let leaf = donor
        .imports
        .iter()
        .find(|i| i.address == pow)
        .expect("the donor imports Nat.pow")
        .clone();
    let donor_slot = donor.slots.rows[leaf.slot as usize].node.clone();
    assert_eq!(donor_slot.kind, SlotKind::Definition);

    let (mut cert, mut importer) = emit_with_importer(source, names);
    let stand_in = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "P")
        .unwrap()
        .name;
    let name = hash::to_u32s(&importer.name_digest(stand_in));
    let index = cert
        .slots
        .rows
        .iter()
        .position(|r| r.node.name == name)
        .expect("the certificate uses P");
    let entry = cert
        .imports
        .iter_mut()
        .find(|i| i.slot == index as u64)
        .expect("P is imported");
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
    assert_eq!(
        hash::reserved::nat_primitive_class(&hash::from_u32s(leaf.address)),
        7
    );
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
    /// Both checkers reject, the reference checker for `reason`.
    fn refused(&self, label: &str, reason: &str) {
        assert!(
            self.rejected_by_both(),
            "{label}: reference {:?}, failing AIRs {:?}, unbalanced buses {:?}",
            self.reference,
            self.failing,
            self.unbalanced
        );
        let error = self.reference.as_ref().unwrap_err();
        assert!(error.contains(reason), "{label}: {error}");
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

/// An honest certificate: both checkers accept it, the second as the proving path runs it.
fn honest(m: &Mutations, source: &str, names: &[&str]) -> Certificate {
    let cert = emit(source, names);
    vlean_refcheck::check(&cert).unwrap_or_else(|e| panic!("{names:?}: {e}"));
    m.honest(&cert);
    cert
}

/// The first row of `rule` satisfying `pick`.
fn row_index(cert: &Certificate, rule: &str, pick: impl Fn(&RuleInstance) -> bool) -> usize {
    cert.rules
        .iter()
        .position(|r| r.rule == rule && pick(r))
        .unwrap_or_else(|| panic!("no {rule} row"))
}

/// Turn row `i` into a row of `rule` with the schema of that rule: fields it does not have are
/// dropped, and so are the ranks of its premises beyond the new schema's.
fn retype(cert: &mut Certificate, i: usize, rule: &str) {
    let schema = vlean_cert::schema::catalog().rule(rule).unwrap();
    let row = &mut cert.rules[i];
    row.rule = rule.into();
    row.fields.retain(|key, _| {
        schema.fields.contains_key(key)
            || key
                .strip_prefix("premise_")
                .and_then(|k| k.strip_suffix("_rank"))
                .and_then(|k| k.parse::<usize>().ok())
                .is_some_and(|k| k < schema.premises.len())
    });
}

fn set(cert: &mut Certificate, i: usize, key: &str, value: u64) {
    cert.rules[i]
        .fields
        .insert(key.into(), Field::Integer(value));
}

/// Declarations Lean 4.36.0 refuses for every choice of hints (`NatGuardKernel.lean`): the
/// kernel's `whnf_core` evaluates the major premise of a recursor application before
/// `is_def_eq_core` compares anything, and `inductive_reduce_rec` takes a major premise to
/// `whnf` before structure eta. K now relates such an application only with evidence that the
/// kernel's `whnf_core` leaves it unchanged (`Normal`, through `Stuck`), and `red-iota-eta`
/// needs `Stuck` of the major's `whnf`. The stand-in certificates carry that evidence through
/// the opaque `P`; with the genuine `Nat.pow` it fails. Each entry names the rule whose
/// subject needs the evidence.
const REFUSED: &[(&str, &[&str], &str)] = &[
    ("revIIa", &["revIIa"], "defeq-app-ev"),
    ("revIIb", &["revIIb"], "defeq-app-ev"),
    ("revIIc", &["revG", "revIIc"], "defeq-app-ev"),
    ("revIrrel", &["revIrrel"], "defeq-irrel"),
    ("revRedB", &["revId", "revRedB"], "defeq-red-ev"),
    ("revProj", &["revProj"], "defeq-proj"),
    ("revEta", &["revEta"], "red-iota-eta"),
];

#[test]
fn kernel_refused_recursor_majors_are_rejected() {
    let m = Mutations::new();
    for &(name, names, rule) in REFUSED {
        let cert = honest(&m, RESIDUAL, names);
        assert!(
            histogram(&cert).contains_key(rule),
            "{name} does not use {rule}"
        );
        let v = verdict(&m, &with_genuine_pow(RESIDUAL, "revPowDecl", names));
        v.refused(name, "stuck constant must be an axiom or opaque");
        assert!(
            v.failing.contains("group-evaluation-guards"),
            "{name}: {:?}",
            v.failing
        );
    }
}

/// The same stand-in certificates without the evidence: each comparison loses the fact that
/// its subject is what the kernel compares after `whnf_core`. `defeq-app` and a `defeq-red`
/// that ends at `b` need `Shape`; `defeq-irrel` and `defeq-proj` need `Normal`; `red-iota-eta`
/// needs `Stuck` of the major.
#[test]
fn comparisons_need_the_kernels_whnf_core_order() {
    let m = Mutations::new();
    // Congruence on the recursor applications, as `defeq-app` instead of `defeq-app-ev`.
    let mut cert = honest(&m, RESIDUAL, &["revIIa"]);
    let i = row_index(&cert, "defeq-app-ev", |r| number(r, "a_normal") == 1);
    retype(&mut cert, i, "defeq-app");
    let v = verdict(&m, &cert);
    v.refused("revIIa", "missing structural premise Shape");
    assert!(
        v.unbalanced.contains(&Bus::Shape.index()),
        "{:?}",
        v.unbalanced
    );
    // Reducing `id (Nat.rec 0 s big)` onto the unreduced application, as `defeq-red`.
    let mut cert = honest(&m, RESIDUAL, &["revId", "revRedB"]);
    let i = row_index(&cert, "defeq-red-ev", |_| true);
    retype(&mut cert, i, "defeq-red");
    let v = verdict(&m, &cert);
    v.refused("revRedB", "missing structural premise Shape");
    assert!(
        v.unbalanced.contains(&Bus::Shape.index()),
        "{:?}",
        v.unbalanced
    );
    // Proof irrelevance and the projection comparison without their `Normal` facts.
    for (name, rule) in [("revIrrel", "normal-stuck"), ("revProj", "normal-proj")] {
        let mut cert = honest(&m, RESIDUAL, &[name]);
        cert.rules.retain(|r| r.rule != rule);
        let v = verdict(&m, &cert);
        v.refused(name, "missing ranked premise");
        assert!(
            v.unbalanced.contains(&Bus::Normal.index()),
            "{name}: {:?}",
            v.unbalanced
        );
    }
    // Structure eta on a major whose `whnf` is not certified.
    let mut cert = honest(&m, RESIDUAL, &["revEta"]);
    let i = row_index(&cert, "red-iota-eta", |_| true);
    let target = number(&cert.rules[i], "eta_target");
    cert.rules
        .retain(|r| !(r.rule.starts_with("stuck-") && number(r, "w") == target));
    let v = verdict(&m, &cert);
    v.refused("revEta", "missing ranked premise 3 Stuck");
    assert!(
        v.unbalanced.contains(&Bus::Stuck.index()),
        "{:?}",
        v.unbalanced
    );
}

/// `f big = f big'` with `f` ignoring its argument. Lean accepts it when `f` carries `abbrev`
/// or `opaque` hints and refuses it with `regular` hints. Hints are not hashed, so some kernel
/// run admits this declaration.
#[test]
fn hint_dependent_declaration_is_admitted() {
    let m = Mutations::new();
    let cert = with_genuine_pow(RESIDUAL, "revPowDecl", &["revF", "revI"]);
    let v = verdict(&m, &cert);
    assert!(v.admitted(), "{:?} {:?}", v.reference, v.failing);
    m.honest(&cert);
}

/// The report's theorem, its definition-value variant and the old `powGuard`. The recorded
/// derivations certify `P 2 n` stuck as an opaque head, and compare it, where a derivation
/// ends at it or by congruence, as a term `whnf_core` leaves unchanged and `reduce_nat` does
/// not evaluate (`Shape`). With the genuine `Nat.pow` the shape row fails first.
#[test]
fn report_declarations_are_rejected_with_the_genuine_power() {
    let m = Mutations::new();
    const SHAPE: &str = "shape head is not normal under whnf_core or is a primitive application";
    for (name, reason, air) in [
        ("revReport", SHAPE, "group-shape"),
        ("revReportDef", SHAPE, "group-shape"),
        ("revOld", SHAPE, "group-shape"),
    ] {
        let v = verdict(&m, &with_genuine_pow(RESIDUAL, "revPowDecl", &[name]));
        v.refused(name, reason);
        assert!(v.failing.contains(air), "{name}: {:?}", v.failing);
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

/// Attempts to repair the report's certificate with forged evidence.
#[test]
fn forged_guard_evidence_is_rejected() {
    let m = Mutations::new();
    let base = with_genuine_pow(RESIDUAL, "revPowDecl", &["revReport"]);
    let stuck = base
        .rules
        .iter()
        .position(|r| r.rule == "stuck-const")
        .unwrap();

    // Call the power a free-variable head instead of an opaque one.
    let mut cert = base.clone();
    cert.rules[stuck].rule = "stuck-fvar".into();
    cert.rules[stuck].fields.remove("c");
    cert.rules[stuck].fields.remove("us");
    assert!(verdict(&m, &cert).rejected_by_both(), "stuck-fvar");

    // Call it a stuck successor.
    let mut cert = base.clone();
    let (w, c) = (
        number(&cert.rules[stuck], "w"),
        number(&cert.rules[stuck], "c"),
    );
    let ExprNode::App { function, argument } = expression(&cert, w).clone() else {
        unreachable!()
    };
    let row = &mut cert.rules[stuck];
    row.rule = "stuck-succ".into();
    row.fields.clear();
    for (key, value) in [
        ("w", w),
        ("head", function),
        ("v", argument),
        ("m", argument),
        ("c", c),
        ("m_neutral", 1),
        ("premise_1_rank", 1),
    ] {
        row.fields.insert(key.into(), Field::Integer(value));
    }
    assert!(verdict(&m, &cert).rejected_by_both(), "stuck-succ");

    // Where the derivation ends at the power, claim evaluation evidence for it with no
    // evaluation behind it.
    let mut cert = base.clone();
    let i = row_index(&base, "defeq-red", |r| {
        number(r, "a_prime") == number(r, "b")
            && matches!(expression(&base, number(r, "b")), ExprNode::App { .. })
    });
    let (a, b, rank) = (
        number(&base.rules[i], "a"),
        number(&base.rules[i], "b"),
        base.rules[i].rank.unwrap(),
    );
    retype(&mut cert, i, "defeq-red-ev");
    for (key, value) in [
        ("b_safe", a),
        ("b_full", b),
        ("b_normal", 0),
        ("proof", 0),
        ("P", b),
        ("S", b),
        ("sort_l", b),
        ("l", 0),
        ("premise_2_rank", rank - 1),
    ] {
        set(&mut cert, i, key, value);
    }
    let v = verdict(&m, &cert);
    assert!(v.rejected_by_both(), "defeq-red-ev");
    assert!(
        v.unbalanced.contains(&Bus::NatSafe.index()),
        "{:?}",
        v.unbalanced
    );
}

fn record(source: &str, names: &[&str]) -> Result<Certificate, String> {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    let names: Vec<_> = names.iter().map(|n| n.to_string()).collect();
    emit_selected(env, decls, boundary, &names).map_err(|e| e.to_string())
}

/// Lean 4.36.0 accepts these declarations: each comparison has a free variable, so
/// `lazy_delta_reduction` never calls `reduce_nat`. `revFreeVar` and `revFreeVarMul` hold a
/// power the kernel would refuse and never evaluates. `revOpenAdd<k>` compares two additions
/// whose first argument is `Nat.add x k`; the kernel compares the arguments without putting
/// that argument in `whnf`. K follows the same condition: no evidence for an open comparison
/// outside eager mode (`defeq-app-ev` and `defeq-red-ev` without `NatSafe`, `defeq-delta-nat`
/// unfolding the primitive), so the certificate does not grow with `k`.
#[test]
fn open_comparisons_need_no_evidence_the_kernel_never_computes() {
    let m = Mutations::new();
    for name in ["revFreeVar", "revFreeVarMul"] {
        let cert = record(OPEN, &[name]).unwrap();
        vlean_refcheck::check(&cert).unwrap();
        m.honest(&cert);
        assert!(histogram(&cert).contains_key("defeq-delta-nat"), "{name}");
    }
    let rows: Vec<_> = ["revOpenAdd10", "revOpenAdd100", "revOpenAdd1000"]
        .into_iter()
        .map(|name| {
            let cert = record(OPEN, &[name]).unwrap();
            vlean_refcheck::check(&cert).unwrap();
            let rules = histogram(&cert);
            assert!(rules.contains_key("defeq-app-ev"), "{name}: {rules:?}");
            assert!(!rules.contains_key("stuck-succ"), "{name}: {rules:?}");
            cert.rules.len()
        })
        .collect();
    assert!(rows.iter().all(|&n| n == rows[0]), "{rows:?}");
}

/// The free-variable exemption is valid outside eager mode only. A `DefEq` row that uses it
/// has `strict = 0`; `check-app` asks for a strict fact (it serves an `eagerReduce _ _`
/// argument as well), and `check-app-open` for a fact outside eager mode, with the argument not
/// `eagerReduce _ _`. `ordOpenArg` is `revFreeVar`'s comparison as an argument type check, which
/// Lean accepts; `ordEagerBig` is the same under `eagerReduce`, which Lean refuses.
#[test]
fn eager_comparisons_need_evaluation_evidence() {
    let m = Mutations::new();
    let open = honest(&m, ORDER, &["ordOpenArg"]);
    let i = row_index(&open, "check-app-open", |_| true);
    let ordinary_graph = vlean_refcheck::dependencies::replay(&open).unwrap();
    let equality = ordinary_graph[i]
        .premises
        .iter()
        .find(|edge| edge.premise == Some(3))
        .expect("ordinary equality dependency");
    assert!(ordinary_graph[equality.provider].judgment.is_none());
    // A strict consumer of the exempt comparison.
    let mut cert = open.clone();
    retype(&mut cert, i, "check-app");
    let v = verdict(&m, &cert);
    v.refused("check-app", "missing ranked premise 3 DefEq");
    assert!(
        v.unbalanced.contains(&Bus::DefEq.index()),
        "{:?}",
        v.unbalanced
    );
    // The exemption claimed by a strict row.
    let mut cert = open.clone();
    let i = row_index(&open, "defeq-delta-nat", |r| number(r, "strict") == 0);
    set(&mut cert, i, "strict", 1);
    let v = verdict(&m, &cert);
    v.refused(
        "defeq-delta-nat",
        "lazy delta evaluates this primitive application",
    );
    assert!(
        v.failing.contains("group-evaluation-guards"),
        "{:?}",
        v.failing
    );

    // Under `eagerReduce` the comparison carries evaluation evidence for the power.
    let cert = honest(&m, ORDER, &["ordEagerBig"]);
    assert!(!histogram(&cert).contains_key("check-app-open"));
    let v = verdict(&m, &with_genuine_pow(ORDER, "ordPowDecl", &["ordEagerBig"]));
    v.refused("ordEagerBig", "stuck constant must be an axiom or opaque");
    // An eager comparison cannot be presented as one outside eager mode.
    let eager = honest(&m, ORDER, &["ordEager"]);
    let i = row_index(&eager, "check-app", |r| {
        r.fields.contains_key("premise_3_rank")
    });
    let eager_graph = vlean_refcheck::dependencies::replay(&eager).unwrap();
    let equality = eager_graph[i]
        .premises
        .iter()
        .find(|edge| edge.premise == Some(3))
        .expect("eager equality dependency");
    assert_eq!(
        eager_graph[equality.provider].judgment.unwrap().kind,
        vlean_cert::JudgmentKind::DefEq
    );
    let mut cert = eager.clone();
    retype(&mut cert, i, "check-app-open");
    let v = verdict(&m, &cert);
    v.refused(
        "check-app-open",
        "an eagerReduce argument is compared in eager mode",
    );
    assert!(v.failing.contains("check-app-open"), "{:?}", v.failing);
}

/// `∀ x, ordDrop x = big` with `ordDrop n := id big`. Lean 4.36.0 refuses it with the genuine
/// `Nat.pow` (`NatGuardKernel.lean`): lazy delta unfolds `ordDrop x` to the closed `id big`, and
/// with both compared terms closed it evaluates the power. The recorded derivation reduces
/// `ordDrop x` to `P 2 2^32` and ends there. With the genuine power the plain `defeq-red` loses
/// its `Shape`, and as `defeq-red-ev` the closed power needs `NatSafe` although the reduced
/// side has a free variable.
#[test]
fn a_free_variable_the_reduction_drops_exempts_nothing() {
    let m = Mutations::new();
    let names = ["ordDrop", "ordDropFvar"];
    honest(&m, ORDER, &names);
    let base = with_genuine_pow(ORDER, "ordPowDecl", &names);
    let v = verdict(&m, &base);
    v.refused(
        "ordDropFvar",
        "shape head is not normal under whnf_core or is a primitive application",
    );
    assert!(v.failing.contains("group-shape"), "{:?}", v.failing);

    let i = row_index(&base, "defeq-red", |r| {
        number(r, "a_prime") == number(r, "b")
            && matches!(expression(&base, number(r, "b")), ExprNode::App { .. })
    });
    let b = number(&base.rules[i], "b");
    let mut cert = base.clone();
    retype(&mut cert, i, "defeq-red-ev");
    for (key, value) in [
        ("b_safe", b),
        ("b_full", b),
        ("b_normal", 0),
        ("proof", 0),
        ("P", b),
        ("S", b),
        ("sort_l", b),
        ("l", 0),
    ] {
        set(&mut cert, i, key, value);
    }
    cert.rules
        .retain(|r| !(r.rule.starts_with("shape-") && number(r, "e") == b));
    let v = verdict(&m, &cert);
    v.refused(
        "ordDropFvar",
        "primitive application needs evaluation evidence",
    );
    assert!(
        v.failing.contains("group-evaluation-guards"),
        "{:?}",
        v.failing
    );
}

/// Recursor and quotient applications the kernel's `whnf_core` leaves unchanged: one
/// constructor that is neither K-like nor structure-expanded (`And.rec`, a proposition, and
/// `Acc.rec`, with an index), `Quot.lift` on a free variable, a recursor without its major
/// premise, and the K-like `Eq.rec` on a free variable.
#[test]
fn stuck_eliminators_certify() {
    let m = Mutations::new();
    for (name, rule) in [
        ("ordAndRec", "stuck-rec-one"),
        ("ordAccRec", "stuck-rec-one"),
        ("ordQuotLift", "stuck-quot"),
        ("ordPartialRec", "normal-partial-rec"),
        ("ordEqRec", "stuck-rec-opaque"),
    ] {
        let cert = honest(&m, ORDER, &[name]);
        assert!(
            histogram(&cert).contains_key(rule),
            "{name} does not use {rule}"
        );
    }
    // `And` is structure-like, so its recursor is stuck only for a proposition.
    let base = honest(&m, ORDER, &["ordAndRec"]);
    let i = row_index(&base, "stuck-rec-one", |r| number(r, "structure") == 1);
    let mut cert = base.clone();
    set(&mut cert, i, "structure", 0);
    cert.rules[i].fields.remove("premise_7_rank");
    let v = verdict(&m, &cert);
    v.refused("structure", "evidence flag disagrees with the subject");
    assert!(
        v.failing.contains("group-evaluation-guards"),
        "{:?}",
        v.failing
    );
    // One constructor: `stuck-rec` excludes it.
    let mut cert = base.clone();
    retype(&mut cert, i, "stuck-rec");
    let v = verdict(&m, &cert);
    v.refused(
        "stuck-rec",
        "stuck recursor needs other than one constructor",
    );
    assert!(
        v.failing.contains("group-evaluation-guards"),
        "{:?}",
        v.failing
    );
}

/// What K does not mirror (`docs/rules.md` section 7.4): the kernel decides a K-like
/// recursor application by an `is_def_eq` in `to_cnstr_when_K`, and it unfolds a theorem
/// application in `whnf`. Lean 4.36.0 refuses both declarations with the genuine `Nat.pow`
/// (`NatGuardKernel.lean`): `ordEqRecBig`'s comparison of `0` with the power, and the
/// evaluation inside `ordThmBody`'s body. K admits them.
#[test]
fn k_like_and_theorem_majors_are_not_mirrored() {
    let m = Mutations::new();
    for names in [&["ordEqRecBig"][..], &["ordThmBody", "ordThmMajor"]] {
        let cert = with_genuine_pow(ORDER, "ordPowDecl", names);
        let v = verdict(&m, &cert);
        assert!(
            v.admitted(),
            "{names:?}: {:?} {:?} {:?}",
            v.reference,
            v.failing,
            v.unbalanced
        );
        assert!(
            histogram(&cert).contains_key("stuck-rec-opaque"),
            "{names:?}"
        );
    }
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

/// Single-cell changes to honest rows of the evaluation-guard and normality rules and of the
/// rules that consume them. A change must fail a constraint, change a lookup (which then lacks its provider),
/// change only a provider multiplicity, or be inert. No rule row can be made to provide a
/// different fact.
#[test]
fn guard_rule_cells_cannot_change_a_provided_fact() {
    const RULES: &[&str] = &[
        "stuck-fvar",
        "stuck-const",
        "stuck-proj",
        "stuck-rec",
        "stuck-succ",
        "nat-safe-red",
        "nat-safe-stuck",
        "red-delta-nat-left",
        "defeq-red-ev",
        "defeq-app-ev",
        "defeq-delta-nat",
        "red-iota-succ",
        "defeq-app",
        "defeq-red",
        "red-iota",
        "red-delta",
        "shape-const",
        "shape-other",
        "normal-shape",
        "normal-stuck",
        "normal-proj",
        "red-nat-add",
        "red-nat-succ-lit",
        "red-nat-pow",
    ];
    let m = Mutations::new();
    let mut swept = BTreeSet::new();
    for name in [
        "addOne",
        "powSucc",
        "axiomAdd",
        "recAdd",
        "projAdd",
        "lengthCons",
        "iotaSucc",
        "smallGuard",
    ] {
        let traces = m.honest(&emit(GUARDS, &[name]));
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
                        "{name}: {rule} row {r} column {col}: {effect:?}"
                    );
                }
            }
        }
    }
    assert_eq!(swept.len(), RULES.len(), "{swept:?}");
}
