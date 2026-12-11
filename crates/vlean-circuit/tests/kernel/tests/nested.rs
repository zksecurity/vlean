//! Nested inductive blocks are admitted through the Lean nested rule's public certificate
//! (`docs/nested-public/`): the recorder emits every family's rows from the certificate, and the
//! batches pass the AIR debugger. The rows that the removed private pipeline used to complete a
//! block are refused.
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
    (
        "NestedApart",
        include_str!("../../../../../tests/lean/NestedApart.ndjson"),
    ),
    (
        "NestedProducerShapes",
        include_str!("../../../../../tests/lean/NestedProducerShapes.ndjson"),
    ),
];

const KERNEL_NAMES: &str = include_str!("../../../../../tests/lean/KernelNames.ndjson");

/// `Lean.Syntax` of `KernelNames`, the nested block much of `Init` depends on: recorded through its
/// certificate, it replays with nothing assumed and passes the AIR debugger. Prints the recording
/// time and the rows per family (`np-<family>-…`; `main` for the other rules).
#[test]
fn lean_syntax_records_and_passes_the_air_debugger() {
    let blocks = nested_blocks(KERNEL_NAMES);
    let block = blocks
        .iter()
        .find(|b| b[0] == "Lean.Syntax")
        .expect("the Lean.Syntax block");
    let start = std::time::Instant::now();
    let cert = try_emit(KERNEL_NAMES, block).unwrap_or_else(|e| panic!("Lean.Syntax: {e}"));
    let recorded = start.elapsed();
    let mut families = std::collections::BTreeMap::<String, usize>::new();
    for row in &cert.rules {
        let family = match row.rule.strip_prefix("np-") {
            Some(rest) => rest.split('-').next().unwrap().to_string(),
            None => "main".to_string(),
        };
        *families.entry(family).or_default() += 1;
    }
    eprintln!(
        "Lean.Syntax: recorded in {recorded:?}; {} rows, {} expressions; by family {families:?}",
        cert.rules.len(),
        cert.stores.expressions.rows.len()
    );
    let start = std::time::Instant::now();
    vlean_refcheck::check(&cert).unwrap_or_else(|e| panic!("Lean.Syntax: {e}"));
    eprintln!("Lean.Syntax: replayed in {:?}", start.elapsed());
    let start = std::time::Instant::now();
    Mutations::new().honest(&cert);
    eprintln!("Lean.Syntax: debugged in {:?}", start.elapsed());
}

/// The nested blocks the Lean nested rule rejects, with the premise that declines them.
const DECLINED: &[(&str, &str)] = &[(
    "OptRose",
    "premise C(\"streamTyped\", [0], Some(J(\"InferAt\", \"sort\", \"conclusion\")))",
)];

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

/// Every nested block of the inputs, recorded on its own: the certificate replays in
/// `vlean-refcheck` and its traces pass the AIR debugger, with nothing assumed; a block the Lean
/// rule rejects is declined at its premise. In `NestedAdmission`, each member selected on its own
/// records the whole block.
#[test]
fn nested_blocks_pass_the_air_debugger() {
    let m = Mutations::new();
    let mut accepted = 0;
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
            if let Some((_, premise)) = DECLINED.iter().find(|(b, _)| *b == block[0]) {
                let error = try_emit(source, &block).expect_err(&block[0]);
                assert!(
                    error.contains(NESTED_DECLINED),
                    "{label} {block:?}: {error}"
                );
                assert!(error.contains(premise), "{label} {block:?}: {error}");
                continue;
            }
            let cert =
                try_emit(source, &block).unwrap_or_else(|e| panic!("{label} {}: {e}", block[0]));
            vlean_refcheck::check(&cert).unwrap_or_else(|e| panic!("{label} {}: {e}", block[0]));
            m.honest(&cert);
            accepted += 1;
            if block[0] == "Rose" && *label == "NestedAdmission" {
                for name in &block {
                    let cert = try_emit(source, std::slice::from_ref(name)).unwrap();
                    vlean_refcheck::check(&cert).unwrap();
                    assert_eq!(cert.exports.len(), 1, "{name}");
                }
            }
        }
    }
    assert!(accepted > NESTED_ROOTS.len());
}

/// One batch with every nested block of `NestedAdmission` and the declarations that reduce with
/// `Rose`'s recursors (`Rose.leaf_isLeaf` by iota on `Rose.rec`, `Rose.node_nil_isBare` on
/// `Rose.rec_1`), and a batch that imports `Rose` and reduces with its recursors: both replay
/// and pass the AIR debugger.
#[test]
fn nested_batches_pass_the_air_debugger_with_later_reductions() {
    let m = Mutations::new();
    let users = [
        "Rose.isLeaf",
        "Rose.isBare",
        "Rose.leaf_isLeaf",
        "Rose.node_nil_isBare",
    ];
    let mut whole: Vec<String> = nested_blocks(NESTED).into_iter().flatten().collect();
    whole.extend(users.iter().map(|s| s.to_string()));
    let importing: Vec<String> = users.iter().map(|s| s.to_string()).collect();
    for names in [whole, importing] {
        let cert = try_emit(NESTED, &names).unwrap();
        for recursor in ["Rose.rec", "Rose.rec_1"] {
            let slot = slot_named(&cert, recursor) as u64;
            assert!(
                cert.rules.iter().any(|row| row.rule == "red-iota"
                    && row.fields.get("r") == Some(&Field::Integer(slot))),
                "{recursor}"
            );
        }
        vlean_refcheck::check(&cert).unwrap();
        m.honest(&cert);
    }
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
