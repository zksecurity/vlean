//! Nested inductive admission on honest certificates of `tests/lean/NestedAdmission.lean`, and
//! mutations of them (`docs/rules.md` section 9.3).
use super::*;
use vlean_prove::kernel::GroupWitness;
use vlean_prove::kernel::SpecWitness;
use vlean_prove::KernelTraces;

pub(super) const NESTED: &str = include_str!("../../../../../tests/lean/NestedAdmission.ndjson");

/// Every nested block of the fixture, by its first type.
pub(super) const NESTED_ROOTS: &[&str] = &[
    "Rose",
    "ArrayRose",
    "Layers",
    "Repeated",
    "RankedRose",
    "LeftNested",
    "RightNested",
    "ReflexiveRose",
    "NestedProp",
    "TwoParameters",
    "NestedAxiom",
    "LevelZero",
    "LevelSame",
    "LevelUnit",
    "LevelAbsorb",
    "LevelOffset",
    "LevelZeroMax",
    "LevelZeroRight",
    "SiteRose",
    "LetRose",
    "SpecialRose",
];

/// The names of every member (types, constructors, original and auxiliary recursors) of the
/// nested blocks rooted at `roots`, in importer order.
pub(super) fn nested_members(importer: &vlean_import::Import, roots: &[&str]) -> Vec<String> {
    importer
        .decls
        .iter()
        .map(|d| importer.name_string(d.name))
        .filter(|name| roots.contains(&name.split('.').next().unwrap()))
        .collect()
}

fn nested_rule(rule: &str) -> bool {
    rule.starts_with("nested-")
        || rule == "adm-nested-block"
        || rule == "scope-clear"
        || rule == "block-type"
        || rule.starts_with("template-absent-")
        || rule.starts_with("linsts-")
        || rule.starts_with("linstls-")
        || rule.starts_with("linstas-")
        || rule.starts_with("loffset-")
        || rule.starts_with("lmax-")
        || rule.starts_with("limax-")
}

#[test]
fn nested_batches_pass_the_air_debugger_with_every_importer_core() {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(NESTED)).unwrap();
    let members = nested_members(&importer, NESTED_ROOTS);
    let names: Vec<&str> = members.iter().map(String::as_str).collect();
    for root in NESTED_ROOTS {
        assert!(names.contains(root) && names.contains(&format!("{root}.rec").as_str()));
    }
    assert!(names.contains(&"TwoParameters.rec_1") && names.contains(&"Layers.rec_2"));
    let (cert, mut importer) = emit_with_importer(NESTED, &names);
    // `Rose.leaf_isLeaf` reduces with `Rose.rec` and `Rose.node_nil_isBare` with `Rose.rec_1`.
    for recursor in ["Rose.rec", "Rose.rec_1"] {
        let slot = slot_named(&cert, recursor) as u64;
        assert!(
            cert.rules
                .iter()
                .any(|row| row.rule == "red-iota" && number(row, "r") == slot),
            "{recursor}"
        );
    }
    let reference = vlean_refcheck::check(&cert).unwrap();
    let expected = expected_exports(&cert, &mut importer, &names);
    for (export, (name, core)) in reference.exports.iter().zip(&expected) {
        let replayed = hash::core(
            &hash::from_u32s(export.address),
            &hash::from_u32s(export.info),
            &hash::from_u32s(export.axioms),
        );
        assert_eq!(replayed, *core, "{name}");
    }

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    // The circuit's export tree is the importer's tree over the same cores.
    let root = hash::export_tree(&expected.iter().map(|(_, core)| *core).collect::<Vec<_>>());
    assert_eq!(traces[EXPORTS_AIR].as_ref().unwrap().public_values, root);
    assert_eq!(
        traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        hash::from_u32s(reference.export_root)
    );

    // Every nested rule that a fixture reaches has honest rows that passed the debugger.
    let mut unreached = Vec::new();
    for rule in vlean_cert::schema::catalog()
        .rules
        .iter()
        .map(|schema| schema.rule.as_str())
        .filter(|rule| nested_rule(rule))
    {
        let rows = cert.rules.iter().filter(|row| row.rule == rule).count();
        let (air, selected) = if traces[circuit.locate(rule).unwrap().0].is_some() {
            rule_rows(&circuit, &traces, rule)
        } else {
            (0, Vec::new())
        };
        assert_eq!(selected.len(), rows, "{rule} rows in AIR {air}");
        if rows == 0 {
            unreached.push(rule);
        }
    }
    assert_eq!(unreached, UNREACHED_NESTED_RULES);
}

/// Nested rules that no fixture block reaches, and why (reported in `DESIGN.md` section 11.9).
///
/// - `linsts-proj`, `nested-expand-proj`, `nested-restore-proj`: elaborated constructor types
///   never contain a primitive projection (`Expr.proj`), and the kernel's generated recursor
///   types and rules contain none either.
///
/// Specializing a container whose universe Lean accepts never produces the `mk_imax` branches
/// `limax-zero-l`, `limax-one-l`, `limax-same` and `limax-plain`; the fixtures reach them through
/// the `Check` premises that type the restored members.
const UNREACHED_NESTED_RULES: &[&str] =
    &["linsts-proj", "nested-expand-proj", "nested-restore-proj"];

const ROSE: &[&str] = &["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"];
const MUTUAL: &[&str] = &[
    "LeftNested",
    "RightNested",
    "LeftNested.node",
    "RightNested.node",
    "LeftNested.rec",
    "RightNested.rec",
    "LeftNested.rec_1",
    "LeftNested.rec_2",
];
const LAYERS: &[&str] = &[
    "Layers",
    "Layers.node",
    "Layers.rec",
    "Layers.rec_1",
    "Layers.rec_2",
];
const AXIOM: &[&str] = &[
    "NestedAxiom",
    "NestedAxiom.node",
    "NestedAxiom.rec",
    "NestedAxiom.rec_1",
];

/// What makes the AIR debugger reject a mutated trace.
pub(super) enum Expect {
    /// A LogUp imbalance on this bus.
    Bus(vlean_circuit::air::Bus),
    /// A failing constraint of the AIR with this name.
    Air(&'static str),
}

pub(super) struct Mutations {
    pub(super) circuit: KernelCircuit,
    pub(super) engine: Engine,
    pub(super) vk: openvm_stark_backend::keygen::types::MultiStarkVerifyingKey<vlean_circuit::SC>,
}

impl Mutations {
    pub(super) fn new() -> Self {
        let circuit = KernelCircuit::new();
        let engine = engine();
        let (_, vk) = circuit.keygen(&engine);
        Self {
            circuit,
            engine,
            vk,
        }
    }

    /// Traces of a certificate, even when some lookup has no provider.
    pub(super) fn traces(&self, cert: &Certificate) -> Traces {
        vlean_prove::kernel::witness::build(&self.circuit, cert, &self.vk)
            .unwrap()
            .0
    }

    pub(super) fn honest(&self, cert: &Certificate) -> Traces {
        let traces = self.circuit.traces(cert, &self.vk).unwrap();
        self.engine
            .debug(&self.circuit.airs(), &proving_ctx(&traces));
        traces
    }

    pub(super) fn unbalanced_buses(&self, traces: &Traces) -> std::collections::BTreeSet<u16> {
        let mut sums: HashMap<(u16, Vec<F>), F> = HashMap::new();
        self.each_row(traces, |air, values| {
            for interaction in &self.vk.inner.per_air[air].symbolic_constraints.interactions {
                let count = values[interaction.count];
                if count != F::ZERO {
                    let message = interaction.message.iter().map(|&m| values[m]).collect();
                    *sums
                        .entry((interaction.bus_index, message))
                        .or_insert(F::ZERO) += count;
                }
            }
        });
        sums.into_iter()
            .filter(|(_, count)| *count != F::ZERO)
            .map(|((bus, _), _)| bus)
            .collect()
    }

    pub(super) fn failing_airs(&self, traces: &Traces) -> std::collections::BTreeSet<String> {
        let mut failing = std::collections::BTreeSet::new();
        self.each_row(traces, |air, values| {
            let constraints = &self.vk.inner.per_air[air].symbolic_constraints.constraints;
            if constraints
                .constraint_idx
                .iter()
                .any(|&node| values[node] != F::ZERO)
            {
                failing.insert(self.circuit.air_name(air).unwrap().to_string());
            }
        });
        failing
    }

    fn each_row(&self, traces: &Traces, mut f: impl FnMut(usize, &[F])) {
        use p3_matrix::Matrix;
        for (air, trace) in traces.iter().enumerate() {
            let Some(trace) = trace else { continue };
            let nodes = &self.vk.inner.per_air[air]
                .symbolic_constraints
                .constraints
                .nodes;
            let (width, height) = (trace.matrix.width(), trace.matrix.height());
            let rows = &trace.matrix.values;
            for i in 0..height {
                let next = (i + 1) % height;
                let values = vlean_prove::kernel::interactions::eval_all(
                    nodes,
                    &rows[i * width..(i + 1) * width],
                    &rows[next * width..(next + 1) * width],
                    &trace.public_values,
                    i == 0,
                    i + 1 == height,
                );
                f(air, &values);
            }
        }
    }

    pub(super) fn reject(&self, traces: &Traces, expect: Expect, label: &str) {
        reject_trace(&self.engine, &self.circuit, traces, label);
        match expect {
            Expect::Bus(bus) => {
                let unbalanced = self.unbalanced_buses(traces);
                assert!(
                    unbalanced.contains(&bus.index()),
                    "{label}: expected an imbalance on {bus:?}, got buses {unbalanced:?}"
                );
            }
            Expect::Air(name) => {
                let failing = self.failing_airs(traces);
                assert!(
                    failing.contains(name),
                    "{label}: expected a failing constraint in {name}, got {failing:?}"
                );
            }
        }
    }

    /// Zero the `k`-th row of `rule` (a selector group row: the row leaves the group).
    fn remove_row(&self, traces: &mut Traces, rule: &str, k: usize) {
        let (air, rows) = rule_rows(&self.circuit, traces, rule);
        let matrix = &mut traces[air].as_mut().unwrap().matrix;
        let width = matrix.width;
        let row = rows[k];
        matrix.values[row * width..(row + 1) * width].fill(F::ZERO);
    }

    fn set_input(&self, traces: &mut Traces, rule: &str, k: usize, column: &str, value: F) {
        let (air, member) = self.circuit.locate(rule).unwrap();
        let vlean_circuit::Table::Group(group) = &self.circuit.tables()[air - 2] else {
            panic!("{rule} is not grouped")
        };
        let member = member.unwrap();
        let local = group.members()[member].input_column(column).unwrap();
        let target = group.member_columns(member)[local];
        let (_, rows) = rule_rows(&self.circuit, traces, rule);
        let matrix = &mut traces[air].as_mut().unwrap().matrix;
        let width = matrix.width;
        matrix.values[rows[k] * width + target] = value;
    }
}

fn indices(cert: &Certificate, rule: &str) -> Vec<usize> {
    (0..cert.rules.len())
        .filter(|&i| cert.rules[i].rule == rule)
        .collect()
}

fn seal_rows(cert: &Certificate) -> Vec<usize> {
    (0..cert.rules.len())
        .filter(|&i| {
            let rule = cert.rules[i].rule.as_str();
            rule == "adm-nested-block" || rule.starts_with("nested-publish-")
        })
        .collect()
}

fn set_field(row: &mut RuleInstance, field: &str, value: u64) {
    *row.fields.get_mut(field).unwrap() = Field::Integer(value);
}

pub(super) fn slot_named(cert: &Certificate, name: &str) -> usize {
    let parts: Vec<_> = name
        .split('.')
        .map(|part| hash::NamePart::Str(part.into()))
        .collect();
    let digest = hash::to_u32s(&hash::name_digest(&parts).unwrap());
    cert.slots
        .rows
        .iter()
        .position(|row| row.node.name == digest)
        .unwrap()
}

#[test]
fn nested_translation_requires_a_private_family() {
    use vlean_cert::SlotRole;
    use vlean_circuit::air::Bus;

    let mut cert = emit(NESTED, ROSE);
    let m = Mutations::new();
    m.honest(&cert);
    let mut changed = 0;
    for row in &mut cert.slots.rows {
        if let SlotRole::Private { rank } = row.node.role {
            row.node.role = SlotRole::Admitted { rank };
            changed += 1;
        }
    }
    assert!(changed > 0);
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("nested-map-seal") && error.contains("FamilySeal"),
        "{error}"
    );
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::FamilySeal),
        "ordinary family offered as the nested translation",
    );
}

#[test]
fn nested_copies_cannot_take_private_container_data() {
    use vlean_cert::SlotRole;
    use vlean_circuit::air::Bus;

    let mut cert = emit(NESTED, &["NestedVector", "RankedRose"]);
    let m = Mutations::new();
    m.honest(&cert);
    let container = slot_named(&cert, "NestedVector");
    let rank = cert.slots.rows[container]
        .node
        .role
        .admission_rank()
        .unwrap();
    for row in &mut cert.slots.rows {
        if row.node.role.admission_rank() == Some(rank) {
            row.node.role = SlotRole::Private { rank };
            cert.exports.retain(|&id| id != row.seq);
        }
    }
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("public expression mentions a private inductive member"),
        "{error}"
    );
    let traces = m.traces(&cert);
    m.reject(
        &traces,
        Expect::Bus(Bus::ExprPrivate),
        "private container in a public type",
    );
    assert!(m
        .unbalanced_buses(&traces)
        .contains(&Bus::SlotPrivate.index()));
}

#[test]
fn a_private_nested_member_cannot_be_exported() {
    use vlean_cert::{SlotKind, SlotRole};

    let mut cert = emit(NESTED, ROSE);
    let m = Mutations::new();
    let rec = cert
        .slots
        .rows
        .iter()
        .find(|row| {
            row.node.kind == SlotKind::Recursor && matches!(row.node.role, SlotRole::Private { .. })
        })
        .unwrap()
        .seq;
    cert.exports.push(rec);
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("export row names a non-admitted slot"),
        "{error}"
    );
    m.reject(
        &m.traces(&cert),
        Expect::Air("slot-store"),
        "private recursor selected for export",
    );
}

#[test]
fn nested_restoration_requires_the_exact_private_computation_rule() {
    use vlean_circuit::air::Bus;

    let mut cert = emit(NESTED, ROSE);
    let m = Mutations::new();
    m.honest(&cert);
    let rows = indices(&cert, "nested-recursor-rule");
    let other_rhs = number(&cert.rules[rows[1]], "old_rhs");
    assert_ne!(number(&cert.rules[rows[0]], "old_rhs"), other_rhs);
    set_field(&mut cert.rules[rows[0]], "old_rhs", other_rhs);
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(error.contains("exact private computation rule"), "{error}");
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::PrivateRecItem),
        "different private rule body",
    );
}

#[test]
fn nested_publication_requires_restored_term_checks() {
    use vlean_circuit::air::Bus;

    let rose = emit(NESTED, ROSE);
    let m = Mutations::new();
    m.honest(&rose);
    let mut unsealed = rose.clone();
    let seal = &rose.rules[indices(&rose, "adm-nested-block")[0]];
    let block = number(seal, "block");
    let stage = indices(&unsealed, "nested-stage")
        .into_iter()
        .find(|&i| number(&unsealed.rules[i], "block") == block)
        .unwrap();
    set_field(&mut unsealed.rules[stage], "first", 0);
    let error = vlean_refcheck::check(&unsealed).unwrap_err().to_string();
    assert!(
        error.contains("staged inductive slot has no matching publication"),
        "{error}"
    );
    m.reject(
        &m.traces(&unsealed),
        Expect::Bus(Bus::NestedStageSlot),
        "stage assigned to another interval",
    );

    for (rule, field) in [
        ("nested-publish-type", "premise_2_rank"),
        ("nested-publish-aux", "premise_1_rank"),
        ("nested-publish-ctor", "premise_1_rank"),
        ("nested-publish-ctor", "premise_2_rank"),
        ("nested-publish-rule", "premise_1_rank"),
    ] {
        let mut cert = rose.clone();
        let i = indices(&cert, rule)[0];
        set_field(&mut cert.rules[i], field, 0);
        let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(error.contains(rule) && error.contains("Check"), "{error}");
        m.reject(&m.traces(&cert), Expect::Bus(Bus::Check), field);
    }
}

#[test]
fn nested_site_must_follow_its_admitted_container() {
    let mut cert = emit(NESTED, &["NestedVector", "RankedRose"]);
    let m = Mutations::new();
    m.honest(&cert);
    let row = cert
        .rules
        .iter_mut()
        .find(|r| r.rule == "nested-site-replace" && number(r, "premise_0_rank") > 1)
        .expect("site depends on admitted NestedVector");
    row.rank = Some(number(row, "premise_0_rank") - 1);
    let err = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        err.contains("nested-site-replace") && err.contains("strictly smaller"),
        "{err}"
    );
    // Build even with missing lookups. The rank difference minus one wraps
    // in the field and its high limb has no 12-bit range provider.
    m.reject(
        &m.traces(&cert),
        Expect::Bus(vlean_circuit::air::Bus::Range12),
        "forward nested container",
    );
}

#[test]
fn nested_seal_mutations_are_rejected_by_the_airs() {
    use vlean_circuit::air::Bus;
    let m = Mutations::new();
    let rose = emit(NESTED, ROSE);
    let traces = m.honest(&rose);

    let mut cert = rose.clone();
    let row = indices(&cert, "nested-spec-ctor-nil")[0];
    let n = number(&cert.rules[row], "nctors");
    set_field(&mut cert.rules[row], "nctors", n + 1);
    assert!(vlean_refcheck::check(&cert).is_err());
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::NestedCtorSpec),
        "inconsistent nested constructor count",
    );

    // A wrong block root in the seal's context: the specification's `NestedRoot` differs.
    let mut cert = rose.clone();
    for i in seal_rows(&cert) {
        let Field::Digest(root) = cert.rules[i].fields.get_mut("root").unwrap() else {
            unreachable!()
        };
        root[0] ^= 1;
    }
    m.reject(&m.traces(&cert), Expect::Bus(Bus::NestedRoot), "wrong root");

    // Omitted publication rows break the fixed-multiplicity chains.
    for (rule, bus) in [
        ("nested-publish-type", Bus::NestedOuter),
        ("nested-publish-aux", Bus::NestedOuter),
        ("nested-publish-ctor", Bus::NestedInner),
        ("nested-publish-rule", Bus::NestedInner),
    ] {
        let mut mutated = traces.clone();
        m.remove_row(&mut mutated, rule, 0);
        m.reject(&mutated, Expect::Bus(bus), rule);
    }

    // Constructors out of order, or at another position of the public constructor array.
    let mut cert = rose.clone();
    let ctors = indices(&cert, "nested-publish-ctor");
    set_field(&mut cert.rules[ctors[0]], "j", 1);
    set_field(&mut cert.rules[ctors[1]], "j", 0);
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::NestedRecRule),
        "constructors swapped",
    );
    let mut cert = rose.clone();
    let offset = number(&cert.rules[ctors[0]], "offset");
    set_field(&mut cert.rules[ctors[0]], "offset", offset + 1);
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::Get),
        "constructor shifted",
    );

    // Rules must be the checked restored rules.
    let rules = indices(&rose, "nested-publish-rule");
    let other = |key| number(&rose.rules[rules[1]], key);
    for (field, value) in [
        ("j", 1),
        ("nfields", number(&rose.rules[rules[0]], "nfields") + 1),
        ("k", other("k")),
        ("rhs", other("rhs")),
    ] {
        let mut cert = rose.clone();
        set_field(&mut cert.rules[rules[0]], field, value);
        m.reject(&m.traces(&cert), Expect::Bus(Bus::NestedRecRule), field);
    }

    // Recursor names are derived from the first type.
    for recursor in ["Rose.rec", "Rose.rec_1"] {
        let mut cert = rose.clone();
        let id = slot_named(&cert, recursor);
        let parts = [
            hash::NamePart::Str("Rose".into()),
            hash::NamePart::Str("recursor".into()),
        ];
        cert.slots.rows[id].node.name = hash::to_u32s(&hash::name_digest(&parts).unwrap());
        m.reject(&m.traces(&cert), Expect::Air("group-nested-seal"), recursor);
    }

    // A rule row off the chain cannot provide a rule item.
    let mut cert = rose.clone();
    cert.rules.push(rose.rules[rules[0]].clone());
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::NestedInner),
        "duplicated rule",
    );

    // Seal counts and flags come from the checked maps.
    for field in ["is_rec", "large", "u", "count", "nminors"] {
        let mut cert = rose.clone();
        for i in seal_rows(&cert) {
            let value = number(&cert.rules[i], field);
            set_field(&mut cert.rules[i], field, value ^ 1);
        }
        m.reject(&m.traces(&cert), Expect::Bus(Bus::NestedMaps), field);
    }

    // The seal looks up its own admission span.
    let mut cert = rose.clone();
    for i in seal_rows(&cert) {
        let first = number(&cert.rules[i], "first");
        set_field(&mut cert.rules[i], "first", first + 1);
    }
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::AdmissionSpan),
        "outside span",
    );
    let mut cert = rose.clone();
    let seal = &rose.rules[indices(&rose, "adm-nested-block")[0]];
    let (block, private) = (number(seal, "block"), number(seal, "private_rank"));
    let span = indices(&cert, "admission-span")
        .into_iter()
        .find(|&i| number(&cert.rules[i], "owner") == block)
        .unwrap();
    set_field(&mut cert.rules[span], "first", private);
    // The span table orders the intervals with a range check of the gap to the next one.
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::Range12),
        "overlapping span",
    );

    // Without the seal, nothing provides the first outer link or the completion that the
    // provisional type facts need.
    for bus in [Bus::NestedOuter, Bus::BlockDone] {
        let mut mutated = traces.clone();
        m.remove_row(&mut mutated, "adm-nested-block", 0);
        m.reject(&mutated, Expect::Bus(bus), "no seal");
    }

    // The completion carries the kind of seal: a type stage of the nested block that claims a
    // family seal, or one of the private family that claims a nested seal, finds no completion.
    let stages = indices(&rose, "adm-family-type");
    let nested = stages
        .iter()
        .position(|&i| number(&rose.rules[i], "block") == block)
        .unwrap();
    let family = stages
        .iter()
        .position(|&i| number(&rose.rules[i], "block") != block)
        .unwrap();
    for (k, kind) in [(nested, F::ZERO), (family, F::ONE)] {
        let mut mutated = traces.clone();
        m.set_input(&mut mutated, "adm-family-type", k, "seal-kind", kind);
        m.reject(&mutated, Expect::Bus(Bus::BlockDone), "seal kind");
    }
}

#[test]
fn nested_publication_order_scope_and_axioms_are_checked_by_the_airs() {
    use vlean_circuit::air::Bus;
    let m = Mutations::new();

    // Public types at their block positions (the mutual block).
    let mut cert = emit(NESTED, MUTUAL);
    let types = indices(&cert, "nested-publish-type");
    let [left, right] = [types[0], types[1]].map(|i| number(&cert.rules[i], "i"));
    set_field(&mut cert.rules[types[0]], "i", right);
    set_field(&mut cert.rules[types[1]], "i", left);
    m.reject(&m.traces(&cert), Expect::Bus(Bus::Get), "types swapped");

    // A constructor assigned to another type's segment.
    let mut cert = emit(NESTED, MUTUAL);
    let right = indices(&cert, "nested-publish-ctor")
        .into_iter()
        .find(|&i| number(&cert.rules[i], "i") == 1)
        .unwrap();
    set_field(&mut cert.rules[right], "i", 0);
    set_field(&mut cert.rules[right], "j", 1);
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::NestedRecRule),
        "constructor moved",
    );

    // A type's constructor segment must be the specification's at the chain's offset, and the
    // completed publication chain must hash to the authenticated root.
    let mut cert = emit(NESTED, MUTUAL);
    let row = indices(&cert, "nested-publish-type")[0];
    let Field::Digest(spec) = cert.rules[row].fields.get_mut("ctor_spec").unwrap() else {
        unreachable!()
    };
    spec[0] ^= 1;
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::NestedCtorSpec),
        "constructor specification",
    );
    let mut cert = emit(NESTED, MUTUAL);
    let seal = indices(&cert, "adm-nested-block")[0];
    let Field::Digest(chain) = cert.rules[seal].fields.get_mut("chain").unwrap() else {
        unreachable!()
    };
    chain[0] ^= 1;
    m.reject(
        &m.traces(&cert),
        Expect::Air("group-nested-seal"),
        "specification chain",
    );

    // Auxiliary recursors in order.
    let mut cert = emit(NESTED, LAYERS);
    let aux = indices(&cert, "nested-publish-aux");
    set_field(&mut cert.rules[aux[0]], "i", 2);
    set_field(&mut cert.rules[aux[1]], "i", 1);
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::NestedRecType),
        "auxiliary recursors swapped",
    );

    // Publication needs `ScopeClear` of each public type and constructor type, and a term that
    // mentions a private slot cannot be cleared.
    let rose = emit(NESTED, ROSE);
    let seal = &rose.rules[indices(&rose, "adm-nested-block")[0]];
    let (hidden, shadows) = (number(seal, "hidden"), number(seal, "shadows"));
    // The public type and constructor type (the publication rows), the restored recursor type
    // (`nested-recursor-type`), and a restored rule (`nested-recursor-rule`).
    let rhs = number(&rose.rules[indices(&rose, "nested-publish-rule")[0]], "rhs");
    let terms = ["Rose", "Rose.node", "Rose.rec_1"]
        .map(|member| rose.slots.rows[slot_named(&rose, member)].node.ty)
        .into_iter()
        .chain([rhs]);
    for term in terms {
        let mut cert = rose.clone();
        cert.rules.retain(|row| {
            !(row.rule == "scope-clear"
                && number(row, "e") == term
                && number(row, "hidden") == hidden)
        });
        m.reject(&m.traces(&cert), Expect::Bus(Bus::ScopeClear), "scope");
    }
    let mut cert = rose.clone();
    let entry = cert
        .stores
        .expression_arrays
        .rows
        .iter()
        .find(|row| row.seq == shadows)
        .map(|row| match row.node.node {
            vlean_cert::ArrayNode::Snoc { entry, .. } => entry,
            _ => unreachable!(),
        })
        .unwrap();
    cert.rules.push(RuleInstance {
        rule: "scope-clear".into(),
        fields: [("e", entry), ("hidden", hidden)]
            .into_iter()
            .map(|(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank: None,
    });
    m.reject(
        &m.traces(&cert),
        Expect::Bus(Bus::IndMember),
        "private slot cleared",
    );

    // The block's axiom set is the union that the specification fold accumulates.
    let mut cert = emit(NESTED, AXIOM);
    let empty = cert
        .stores
        .axiom_sets
        .iter()
        .find(|set| set.addresses.as_deref() == Some(&[]))
        .unwrap()
        .id;
    for i in seal_rows(&cert) {
        set_field(&mut cert.rules[i], "ax", empty);
    }
    m.reject(
        &m.traces(&cert),
        Expect::Air("group-nested-seal"),
        "wrong axiom set",
    );

    // A restored recursor type may not add an axiom: give `Prod.mk`, which occurs in the
    // restored recursor types of `NestedAxiom` but in no original type or constructor, an
    // imported axiom outside the block's set.
    let mut cert = emit(NESTED, AXIOM);
    let prod_mk = slot_named(&cert, "Prod.mk") as u64;
    let fake = [7u32; 8];
    let id = cert.stores.axiom_sets.iter().map(|s| s.id).max().unwrap() + 1;
    let digest = hash::to_u32s(&hash::axiom_set(&[hash::from_u32s(fake)]).unwrap());
    cert.stores.axiom_sets.push(vlean_cert::AxiomSet {
        id,
        digest,
        addresses: Some(vec![fake]),
    });
    cert.slots.rows[prod_mk as usize].node.ax = id;
    cert.imports
        .iter_mut()
        .find(|import| import.slot == prod_mk)
        .unwrap()
        .axioms = digest;
    recompute_expression_axioms(&mut cert);
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("restoration introduced an undeclared axiom"),
        "{error}"
    );
    // The publication's `AxiomUnion(ax, ax, ax(type(r)), 0)` needs the restored type's set to be
    // included in the block's: no subset opening of the axiom outside it exists.
    m.reject(
        &m.traces(&cert),
        Expect::Air("axiom-subset"),
        "restored axiom",
    );
}

/// Recompute every expression's axiom-set attribute from its children and the slots' sets,
/// adding opened sets to the store as needed.
fn recompute_expression_axioms(cert: &mut Certificate) {
    let mut by_addresses: HashMap<Vec<[u32; 8]>, u64> = cert
        .stores
        .axiom_sets
        .iter()
        .filter_map(|set| Some((set.addresses.clone()?, set.id)))
        .collect();
    let opening = |cert: &Certificate, id: u64| {
        cert.stores
            .axiom_sets
            .iter()
            .find(|set| set.id == id)
            .and_then(|set| set.addresses.clone())
            .unwrap()
    };
    let providers = cert.stores.expressions.providers;
    let mut order: Vec<usize> = (0..cert.stores.expressions.rows.len()).collect();
    order.sort_by_key(|&i| cert.stores.expressions.rows[i].id(providers).unwrap());
    let position: HashMap<u64, usize> = order
        .iter()
        .map(|&i| (cert.stores.expressions.rows[i].id(providers).unwrap(), i))
        .collect();
    for i in order {
        let node = cert.stores.expressions.rows[i].node.node.clone();
        let children: Vec<u64> = match node {
            ExprNode::App { function, argument } => vec![function, argument],
            ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => vec![domain, body],
            ExprNode::Let { ty, value, body } => vec![ty, value, body],
            ExprNode::Proj { target, .. } => vec![target],
            ExprNode::Fvar { ty, .. } => vec![ty],
            _ => vec![],
        };
        let mut addresses: Vec<[u32; 8]> = Vec::new();
        if let ExprNode::Const { slot, .. } = node {
            addresses.extend(opening(cert, cert.slots.rows[slot as usize].node.ax));
        }
        for child in children {
            addresses.extend(opening(
                cert,
                cert.stores.expressions.rows[position[&child]].node.ax,
            ));
        }
        let list: Vec<_> = hash::canonical_axioms(
            &addresses
                .iter()
                .map(|a| hash::from_u32s(*a))
                .collect::<Vec<_>>(),
        )
        .iter()
        .map(hash::to_u32s)
        .collect();
        let id = *by_addresses.entry(list.clone()).or_insert_with(|| {
            let id = cert.stores.axiom_sets.iter().map(|s| s.id).max().unwrap() + 1;
            let digest = hash::to_u32s(
                &hash::axiom_set(&list.iter().map(|a| hash::from_u32s(*a)).collect::<Vec<_>>())
                    .unwrap(),
            );
            cert.stores.axiom_sets.push(vlean_cert::AxiomSet {
                id,
                digest,
                addresses: Some(list.clone()),
            });
            id
        });
        cert.stores.expressions.rows[i].node.ax = id;
    }
}

#[test]
fn nested_member_names_are_unique_in_the_name_table() {
    // The strictly sorted name table cannot hold two entries for one name in one block, and
    // every published member looks up its own entry.
    let m = Mutations::new();
    let rose = emit(NESTED, ROSE);
    let mut traces = m.honest(&rose);
    let (air, _) = m.circuit.locate("family-member-name").unwrap();
    let vlean_circuit::Table::Single(spec) = &m.circuit.tables()[air - 2] else {
        unreachable!()
    };
    let block = spec.input_column("block").unwrap();
    let name = spec.input_column("name.0").unwrap();
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let width = matrix.width;
    let seal = &rose.rules[indices(&rose, "adm-nested-block")[0]];
    let normalized = vlean_prove::kernel::normalize::certificate(rose.clone()).unwrap();
    let nested = &normalized.rules[indices(&normalized, "adm-nested-block")[0]];
    assert_eq!(seal.rule, nested.rule);
    let target = F::from_u64(number(nested, "block"));
    let rows: Vec<usize> = (0..matrix.values.len() / width)
        .filter(|&r| {
            matrix.values[r * width] == F::ONE && matrix.values[r * width + block] == target
        })
        .collect();
    assert!(rows.len() >= 2);
    let (first, second) = (rows[0], rows[1]);
    for limb in 0..8 {
        matrix.values[second * width + name + limb] = matrix.values[first * width + name + limb];
    }
    m.reject(&traces, Expect::Air("family-member-name"), "duplicate name");
}

#[test]
fn rose_box_uses_a_sealed_nested_address() {
    use openvm_stark_sdk::config::app_params_with_100_bits_security;
    use vlean_prove::prove;

    let input = [
        NESTED,
        include_str!("../../../../vlean-refcheck/tests/data/rose-box.ndjson"),
    ]
    .concat();
    let mut cert = emit(&input, &["Rose", "RoseBox", "RoseBox.mk", "RoseBox.rec"]);
    let reference = vlean_refcheck::check(&cert).unwrap();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let circuit = KernelCircuit::new();
    let (pk, vk) = circuit.keygen(&engine);
    let mut traces = circuit.traces(&cert, &vk).unwrap();
    let proof = prove(&engine, &pk, &traces).unwrap();
    engine.verify(&vk, &proof).unwrap();
    assert_eq!(
        proof.public_values[EXPORTS_AIR],
        hash::from_u32s(reference.export_root)
    );
    assert_eq!(
        proof.public_values[IMPORTS_AIR],
        hash::from_u32s(reference.import_chain)
    );

    // Leave the address-seeding rows in place but remove the seal they require.
    let seals = indices(&cert, "adm-nested-block");
    assert_eq!(seals.len(), 1);
    cert.rules.remove(seals[0]);
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("unsealed or inconsistent inductive type stage"),
        "{error}"
    );
    let error = circuit.traces(&cert, &vk).expect_err("missing Rose seal");
    assert!(
        error.to_string().contains("missing inductive admission"),
        "{error}"
    );
    let m = Mutations {
        circuit,
        engine,
        vk,
    };
    m.remove_row(&mut traces, "adm-nested-block", 0);
    m.reject(
        &traces,
        Expect::Bus(vlean_circuit::air::Bus::BlockDone),
        "RoseBox without the Rose seal",
    );
}

#[test]
fn nested_specification_requires_a_local_member() {
    let mut cert = emit(NESTED, ROSE);
    let list = slot_named(&cert, "List");
    assert_eq!(
        cert.slots.rows[list].node.role,
        vlean_cert::SlotRole::Imported
    );
    cert.rules
        .iter_mut()
        .find(|r| r.rule == "nested-spec-ctor-nil")
        .unwrap()
        .fields
        .insert("member".into(), Field::Integer(list as u64));
    assert!(vlean_refcheck::check(&cert)
        .unwrap_err()
        .to_string()
        .contains("nested block member must be admitted locally"));
    let m = Mutations::new();
    let traces = m.traces(&cert);
    reject_trace(&m.engine, &m.circuit, &traces, "imported nested member");
}

#[test]
fn nested_rules_range_check_the_selected_members_rank() {
    use p3_field::PrimeField32;
    use vlean_circuit::air::Bus;
    let cert = emit(NESTED, ROSE);
    let m = Mutations::new();
    vlean_prove::kernel::witness::build_with(&m.circuit, &cert, &m.vk, |rows, records, _| {
        for (rule, field) in [
            ("nested-spec-ctor-nil", "member"),
            ("nested-spec-ctor-step", "member"),
            ("nested-visit-step", "original_ctor"),
            ("nested-scan-original", "c"),
            ("nested-scan-original", "parent"),
            ("nested-publish-aux", "c"),
        ] {
            let input = rows[rule]
                .iter()
                .find(|r| rule != "nested-visit-step" || r["original"] == F::ONE)
                .unwrap();
            let slot = (Bus::Slot, input[field]);
            let rank = vlean_circuit::store::SLOT_FIELDS
                .iter()
                .position(|s| *s == "rank")
                .unwrap();
            let original = records[&slot][rank];
            assert_ne!(original, F::ZERO);
            let (air, member) = m.circuit.locate(rule).unwrap();
            let dag = &m.vk.inner.per_air[air].symbolic_constraints;
            // Use the same member identity, type, and name in both cases. Only its import status changes.
            let mut probes = Vec::new();
            for supplied in [
                original,
                F::from_u32((1 << 16) + 1),
                F::from_u32((2 << 16) + 1),
                F::ZERO,
            ] {
                records.get_mut(&slot).unwrap()[rank] = supplied;
                let witness = |s: &vlean_circuit::air::Spec| {
                    s.witness(input, &Default::default(), records, &[], false)
                };
                let row = match &m.circuit.tables()[air - 2] {
                    vlean_circuit::Table::Single(s) => witness(s),
                    vlean_circuit::Table::Group(g) => {
                        let i = member.unwrap();
                        g.place(i, &witness(&g.members()[i]))
                    }
                };
                let values = vlean_prove::kernel::interactions::eval_all(
                    &dag.constraints.nodes,
                    &row,
                    &row,
                    &[],
                    false,
                    false,
                );
                assert!(
                    dag.constraints
                        .constraint_idx
                        .iter()
                        .all(|&i| values[i] == F::ZERO),
                    "{rule} {field}"
                );
                probes.push(values);
            }
            // Identify the high-limb range port from two valid ranks before testing zero.
            let ports = |probe: usize, accepts: &dyn Fn(u32) -> bool| {
                dag.interactions
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| {
                        (p.bus_index == Bus::Range12.index()
                            && probes[probe][p.count] != F::ZERO
                            && accepts(probes[probe][p.message[0]].as_canonical_u32()))
                        .then_some(i)
                    })
                    .collect::<std::collections::BTreeSet<_>>()
            };
            let high = ports(1, &|x| x == 1)
                .intersection(&ports(2, &|x| x == 2))
                .copied()
                .collect::<std::collections::BTreeSet<_>>();
            assert_eq!(high.len(), 1, "{rule} {field}");
            let invalid = |x: u32| x >= 1 << 12;
            assert!(ports(0, &invalid).is_empty());
            assert_eq!(ports(3, &invalid), high, "{rule} {field}");
            records.get_mut(&slot).unwrap()[rank] = original;
        }
    })
    .unwrap();
}

#[test]
fn nested_containers_authenticate_constructor_names_across_imports() {
    use vlean_cert::NameComponent;
    use vlean_circuit::air::Bus;
    let source = include_str!("../../../../../tests/lean/NestedConstructorNames.ndjson");
    let renamed = source.replace(r#""pre":1,"str":"mk""#, r#""pre":0,"str":"mkBox""#);
    assert_ne!(source, renamed);
    let (plain, importer) = emit_with_importer(&renamed, &["Box", "mkBox", "Box.rec"]);
    let m = Mutations::new();
    vlean_refcheck::check(&plain).unwrap();
    m.honest(&plain);
    let b = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "Box")
        .unwrap()
        .block
        .unwrap();
    let block = &importer.blocks[b as usize];
    let nested = ["T", "T.node", "T.rec", "T.rec_1"];
    let all = [
        "Box", "Box.mk", "Box.rec", "T", "T.node", "T.rec", "T.rec_1",
    ];
    for names in [&nested[..], &all] {
        let mut cert = emit(source, names);
        vlean_refcheck::check(&cert).unwrap();
        m.honest(&cert);
        let id = slot_named(&cert, "Box.mk");
        let slot = &mut cert.slots.rows[id].node;
        slot.name = hash::to_u32s(&hash::name_str(&hash::name_anon(), "mkBox").unwrap());
        slot.name_components = vec![NameComponent::Str("mkBox".into())];
        for row in cert
            .rules
            .iter_mut()
            .filter(|r| r.rule == "nested-copy-ctor" && number(r, "k") == id as u64)
        {
            row.fields.insert(
                "member".into(),
                Field::Digests(block.specifications[0].opening()),
            );
            row.fields.insert(
                "specs".into(),
                Field::Digests(block.member_specs.iter().map(hash::to_u32s).collect()),
            );
        }
        cert.rules.retain(|r| r.rule != "digest");
        assert!(vlean_refcheck::check(&cert).is_err());
        m.reject(
            &m.traces(&cert),
            Expect::Bus(Bus::NestedNameChild),
            "constructor outside its owner's namespace",
        );
    }

    let mut wrong_block = emit(source, &nested);
    let copy = wrong_block
        .rules
        .iter_mut()
        .find(|r| r.rule == "nested-copy-ctor")
        .unwrap();
    let Field::Digests(specs) = copy.fields.get_mut("specs").unwrap() else {
        unreachable!()
    };
    specs[0] = [0; 8];
    assert!(vlean_refcheck::check(&wrong_block)
        .unwrap_err()
        .to_string()
        .contains("wrong nested member specification"));
    m.reject(
        &m.traces(&wrong_block),
        Expect::Air("nested-selected-block"),
        "constructor from a different member specification",
    );

    let mut cert = emit(source, &nested);
    let c = slot_named(&cert, "Box");
    let k = slot_named(&cert, "Box.mk");
    let parent = hash::name_str(&hash::name_anon(), "Other").unwrap();
    cert.slots.rows[c].node.name = hash::to_u32s(&parent);
    cert.slots.rows[k].node.name = hash::to_u32s(&hash::name_str(&parent, "mk").unwrap());
    assert!(vlean_refcheck::check(&cert).is_err());
    m.reject(
        &m.traces(&cert),
        Expect::Air("nested-selected-member"),
        "unbound imported parent and constructor names",
    );
}

#[test]
fn nested_containers_accept_string_and_numeric_constructor_components() {
    let source = include_str!("../../../../../tests/lean/NestedConstructorNames.ndjson");
    let m = Mutations::new();
    for (component, ctor) in [
        (
            r#""str":{"pre":1,"str":"make_a_long_constructor"}"#,
            "Box.make_a_long_constructor",
        ),
        (r#""num":{"i":16777216,"pre":1}"#, "Box.16777216"),
    ] {
        let export = source.replace(r#""str":{"pre":1,"str":"mk"}"#, component);
        let names = ["Box", ctor, "Box.rec", "T", "T.node", "T.rec", "T.rec_1"];
        let cert = emit(&export, &names);
        vlean_refcheck::check(&cert).unwrap();
        m.honest(&cert);
    }
}
