//! Nested inductive blocks are not admitted: the circuit has no nested admission rule, so the
//! recorder declines every nested block (`docs/rules.md` section 9.3), and the rows that the
//! removed private pipeline used to complete a block are refused.
use super::*;
use vlean_circuit::air::Bus;
use vlean_trace::{certificate::NESTED_DECLINED, env::ConstKind};

pub(super) const NESTED: &str = include_str!("../../../../../tests/lean/NestedAdmission.ndjson");

/// Every export with nested blocks.
const NESTED_INPUTS: &[(&str, &str)] = &[
    ("NestedAdmission", NESTED),
    (
        "NestedConstructorNames",
        include_str!("../../../../../tests/lean/NestedConstructorNames.ndjson"),
    ),
    (
        "NestedShadowCapture",
        include_str!("../../../../../tests/lean/NestedShadowCapture.ndjson"),
    ),
    (
        "NestedSharedFamily",
        include_str!("../../../../../tests/lean/NestedSharedFamily.ndjson"),
    ),
    (
        "NestedTwins",
        include_str!("../../../../../tests/lean/NestedTwins.ndjson"),
    ),
];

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

    pub(super) fn each_row(&self, traces: &Traces, mut f: impl FnMut(usize, &[F])) {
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

/// The members of every nested block of `source`, block by block.
fn nested_blocks(source: &str) -> Vec<Vec<String>> {
    let (env, decls) = env::load(Cursor::new(source)).unwrap();
    decls
        .iter()
        .filter_map(|d| match d {
            env::Declaration::Inductive { types, ctors, recs }
                if types.iter().any(
                    |ty| matches!(ty.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                ) =>
            {
                Some(
                    types
                        .iter()
                        .chain(ctors)
                        .chain(recs)
                        .map(|c| env.name_string(c.name))
                        .collect(),
                )
            }
            _ => None,
        })
        .collect()
}

fn try_emit(source: &str, names: &[String]) -> Result<Certificate, String> {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    emit_selected(env, decls, boundary, names).map_err(|e| e.to_string())
}

#[test]
fn nested_blocks_are_declined_by_the_recorder() {
    let mut declined = 0;
    for (label, source) in NESTED_INPUTS {
        let blocks = nested_blocks(source);
        assert!(!blocks.is_empty(), "{label} has no nested block");
        if *label == "NestedAdmission" {
            for root in NESTED_ROOTS {
                assert!(blocks
                    .iter()
                    .any(|b| b[0] == *root || b.contains(&root.to_string())));
            }
        }
        for block in blocks {
            // The whole block, and each member on its own, are declined.
            let singles = block.iter().map(|name| vec![name.clone()]);
            for names in std::iter::once(block.clone()).chain(singles) {
                let error = try_emit(source, &names).expect_err(label);
                assert!(
                    error.contains(NESTED_DECLINED),
                    "{label} {names:?}: {error}"
                );
                declined += 1;
            }
        }
    }
    assert!(declined > NESTED_ROOTS.len());
}

/// An honest family block, and the same rows forged to end in the completion that the removed
/// `adm-nested-block` seal provided (`BlockDone(block, first, last, 1)`). The type stages are the
/// only rows that read a completion kind, and no rule provides kind 1, so the forged stages
/// unbalance exactly the `BlockDone` bus.
#[test]
fn a_nested_completion_has_no_provider() {
    let m = Mutations::new();
    let cert = emit(
        INDUCTIVES,
        &["BranchPair", "BranchPair.node", "BranchPair.rec"],
    );
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    let providers: Vec<_> =
        m.vk.inner
            .per_air
            .iter()
            .enumerate()
            .filter(|(_, air)| {
                air.symbolic_constraints
                    .interactions
                    .iter()
                    .any(|x| x.bus_index == Bus::BlockDone.index())
            })
            .map(|(i, _)| m.circuit.air_name(i).unwrap())
            .collect();
    assert_eq!(providers, ["group-admission"]);
    let forged =
        vlean_prove::kernel::witness::build_with(&m.circuit, &cert, &m.vk, |rows, _, _| {
            let stages = rows.get_mut("adm-family-type").unwrap();
            assert!(!stages.is_empty());
            for row in stages {
                row.insert("seal-kind".into(), F::ONE);
            }
        })
        .unwrap()
        .0;
    super::premise_controls::reject_exact(
        &m,
        &forged,
        &[],
        &[Bus::BlockDone],
        "type stages completed by a nested seal",
    );
}

/// A certificate with a row of a removed nested rule is refused by the reference checker and by
/// the witness generator: the catalog has no such rule and the circuit no such AIR.
#[test]
fn rows_of_removed_nested_rules_are_refused() {
    let cert = emit(
        INDUCTIVES,
        &["BranchPair", "BranchPair.node", "BranchPair.rec"],
    );
    let m = Mutations::new();
    for rule in [
        "adm-nested-block",
        "nested-publish-type",
        "nested-copy-type",
    ] {
        assert!(m.circuit.locate(rule).is_none(), "{rule}");
        let mut forged = cert.clone();
        let mut row = forged
            .rules
            .iter()
            .find(|r| r.rule == "adm-family-block")
            .unwrap()
            .clone();
        row.rule = rule.into();
        forged.rules.push(row);
        let error = vlean_refcheck::check(&forged).unwrap_err().to_string();
        assert!(error.contains("unknown rule"), "{rule}: {error}");
        let error = vlean_prove::kernel::witness::build(&m.circuit, &forged, &m.vk)
            .err()
            .unwrap_or_else(|| panic!("{rule}: witness built"))
            .to_string();
        assert!(error.contains(rule), "{rule}: {error}");
    }
}
