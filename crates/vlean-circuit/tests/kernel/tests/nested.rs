//! Nested inductive blocks are admitted through the Lean nested rule's public certificate
//! (`docs/nested-public/`): the recorder emits every family's rows from the certificate, and the
//! batches pass the AIR debugger. The rows that the removed private pipeline used to complete a
//! block are refused.
use super::*;
use vlean_circuit::air::Bus;
use vlean_trace::env::ConstKind;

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
    (
        "NestedCoverage",
        include_str!("../../../../../tests/lean/NestedCoverage.ndjson"),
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
/// `vlean-refcheck` and its traces pass the AIR debugger, with nothing assumed.
/// In `NestedAdmission`, each member selected on its own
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
    assert_eq!(accepted, 48, "the accepted nested blocks");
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

/// An honest family block completes its interval through the family seal, the only provider of
/// `BlockDone`, and the completion carries no kind: the removed `adm-nested-block` seal's
/// `BlockDone(block, first, last, 1)` has no message a type stage could read.
#[test]
fn a_nested_completion_has_no_provider() {
    let m = Mutations::new();
    let cert = emit(
        INDUCTIVES,
        &["BranchPair", "BranchPair.node", "BranchPair.rec"],
    );
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    let mut providers = Vec::new();
    let mut widths = std::collections::BTreeSet::new();
    for (i, air) in m.vk.inner.per_air.iter().enumerate() {
        let messages: Vec<_> = air
            .symbolic_constraints
            .interactions
            .iter()
            .filter(|x| x.bus_index == Bus::BlockDone.index())
            .collect();
        if !messages.is_empty() {
            providers.push(m.circuit.air_name(i).unwrap());
        }
        widths.extend(messages.iter().map(|x| x.message.len()));
    }
    assert_eq!(providers, ["group-admission"]);
    assert_eq!(widths, [3].into());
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

// Mutations of honestly recorded nested certificates: each changes one thing of a block recorded
// through its certificate, and both the reference checker and the AIR debugger must refuse it.

/// The members of `Rose`, recorded on their own.
const ROSE: &[&str] = &["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"];

fn recorded(source: &str, names: &[&str]) -> Certificate {
    let names: Vec<String> = names.iter().map(|s| s.to_string()).collect();
    let cert = try_emit(source, &names).unwrap();
    vlean_refcheck::check(&cert).unwrap();
    cert
}

fn rows_of(cert: &Certificate, rule: &str) -> Vec<usize> {
    (0..cert.rules.len())
        .filter(|&i| cert.rules[i].rule == rule)
        .collect()
}

fn flip(cert: &mut Certificate, row: usize, field: &str) {
    let Field::Digest(d) = cert.rules[row].fields.get_mut(field).unwrap() else {
        panic!("{field} is no digest")
    };
    d[0] = (d[0] + 1) % 2013265921;
}

fn integer(cert: &Certificate, row: usize, field: &str) -> u64 {
    let Field::Integer(n) = cert.rules[row].fields[field] else {
        panic!("{field} is no integer")
    };
    n
}

fn set_integer(cert: &mut Certificate, row: usize, field: &str, value: u64) {
    cert.rules[row]
        .fields
        .insert(field.into(), Field::Integer(value));
}

/// The reference checker's error and the circuit's verdict on `cert`: the witness builder's error,
/// or the failing AIRs and the unbalanced buses.
fn refusal(m: &Mutations, cert: &Certificate) -> (String, String) {
    let reference = match vlean_refcheck::check(cert) {
        Ok(_) => "accepted".to_string(),
        Err(e) => e.to_string(),
    };
    let circuit = match vlean_prove::kernel::witness::build(&m.circuit, cert, &m.vk) {
        Err(e) => format!("witness: {e}"),
        Ok((traces, ..)) => format!(
            "airs {:?} buses {:?}",
            m.failing_airs(&traces),
            m.unbalanced_buses(&traces)
        ),
    };
    (reference, circuit)
}

/// Each mutation of an honestly recorded nested certificate is refused by the reference checker
/// with the expected message, and the honest witness generator cannot balance its traces: the
/// expected bus is left unbalanced. Traces completed by a cheating prover are in
/// [`forged_nested_traces_are_refused`].
#[test]
fn mutated_nested_certificates_are_refused_and_their_honest_traces_unbalanced() {
    let m = Mutations::new();
    let rose = recorded(NESTED, ROSE);
    let slot = |cert: &Certificate, name: &str| slot_named(cert, name);
    let mut cases: Vec<(&str, Certificate)> = vec![];

    // A wrong block root: every admission and publication row claims another root.
    let mut c = rose.clone();
    for rule in [
        "np-seal-adm",
        "np-seal-publish-type",
        "np-seal-publish-aux",
        "np-seal-publish-ctor",
        "np-seal-publish-rule",
    ] {
        for row in rows_of(&c, rule) {
            flip(&mut c, row, "root");
        }
    }
    cases.push(("root", c));

    // A wrong constructor specification on the published type.
    let mut c = rose.clone();
    let row = rows_of(&c, "np-seal-publish-type")[0];
    flip(&mut c, row, "ctor_spec");
    cases.push(("ctor_spec", c));

    // The published `Rose.rec` with `Rose.rec_1`'s type (not the generated one), and with one
    // universe more.
    let mut c = rose.clone();
    let (r0, r1) = (slot(&c, "Rose.rec"), slot(&c, "Rose.rec_1"));
    let (t0, t1) = (c.slots.rows[r0].node.ty, c.slots.rows[r1].node.ty);
    c.slots.rows[r0].node.ty = t1;
    c.slots.rows[r1].node.ty = t0;
    cases.push(("rec-type", c));
    let mut c = rose.clone();
    c.slots.rows[r0].node.u += 1;
    cases.push(("rec-universe", c));

    // A wrong recursor name.
    let mut c = rose.clone();
    c.slots.rows[r0].node.name = hash::to_u32s(
        &hash::name_digest(&[
            hash::NamePart::Str("Rose".into()),
            hash::NamePart::Str("recursor".into()),
        ])
        .unwrap(),
    );
    cases.push(("rec-name", c));

    // A wrong admission span: it ends one rank after the seal.
    let mut c = rose.clone();
    let adm = rows_of(&c, "np-seal-adm")[0];
    let block = integer(&c, adm, "block");
    let span = rows_of(&c, "admission-span")
        .into_iter()
        .find(|&r| integer(&c, r, "owner") == block)
        .unwrap();
    let last = integer(&c, span, "last");
    set_integer(&mut c, span, "last", last + 1);
    cases.push(("span", c));

    // The reference checker's message and the bus the honest traces leave unbalanced, by case.
    let expected: &[(&str, &str, &str)] = &[
        ("root", "structural digest mismatch", "NpBlockRoot"),
        ("ctor_spec", "NpCtorSpec", "NpCtorSpec"),
        (
            "rec-type",
            "np-header-rec-orig: recursor slot",
            "InterfaceFold",
        ),
        (
            "rec-universe",
            "np-header-rec-orig: recursor slot",
            "InterfaceFold",
        ),
        ("rec-name", "wrong nested recursor name", "NamePrefix"),
        ("span", "missing nested admission interval", "AdmissionSpan"),
    ];
    let names = [
        (Bus::NpBlockRoot, "NpBlockRoot"),
        (Bus::NpCtorSpec, "NpCtorSpec"),
        (Bus::InterfaceFold, "InterfaceFold"),
        (Bus::NamePrefix, "NamePrefix"),
        (Bus::AdmissionSpan, "AdmissionSpan"),
    ];
    assert_eq!(cases.len(), expected.len());
    let mut unrefused = vec![];
    for ((label, cert), (l2, reason, circuit)) in cases.iter().zip(expected) {
        assert_eq!(label, l2);
        let (reference, verdict) = refusal(&m, cert);
        if reference == "accepted" || !reference.contains(reason) {
            unrefused.push(format!("{label}: refcheck {reference}"));
        }
        let (b, _) = names.iter().find(|(_, n)| n == circuit).unwrap();
        let refused = m.unbalanced_buses(&m.traces(cert)).contains(&b.index());
        if !refused {
            unrefused.push(format!(
                "{label}: the honest traces balance {circuit}: {verdict}"
            ));
        }
    }
    assert!(unrefused.is_empty(), "{}", unrefused.join("\n"));
}

// Forged traces: a cheating prover's rows, edited after the honest generator and before the
// multiplicities are assigned, so that every provider balances what the edited rows still read.

/// A witness row: its input columns.
type Inputs = rustc_hash::FxHashMap<String, F>;
type Rows = std::collections::BTreeMap<String, Vec<Inputs>>;

/// The traces of `cert` after `edit` has changed the witness rows.
fn forged(m: &Mutations, cert: &Certificate, edit: impl FnOnce(&mut Rows)) -> Traces {
    vlean_prove::kernel::witness::build_with(&m.circuit, cert, &m.vk, |rows, _, _| edit(rows))
        .unwrap()
        .0
}

fn input(row: &Inputs, key: &str) -> F {
    row[key]
}

/// The key `(block, first)` of a witness row.
fn key_of(row: &Inputs) -> (F, F) {
    (input(row, "block"), input(row, "first"))
}

/// The certificate rows of `rule` whose key is `key` (certificate ids).
fn keyed_rows(cert: &Certificate, rule: &str, key: (u64, u64)) -> Vec<usize> {
    rows_of(cert, rule)
        .into_iter()
        .filter(|&r| (integer(cert, r, "block"), integer(cert, r, "first")) == key)
        .collect()
}

fn remove_rows(cert: &mut Certificate, mut rows: Vec<usize>) {
    rows.sort_unstable();
    for r in rows.into_iter().rev() {
        cert.rules.remove(r);
    }
}

/// The nested blocks `Rose` and `ArrayRose` recorded in one batch, with their keys in that order.
fn rose_pair() -> (Certificate, [(u64, u64); 2]) {
    let pair = recorded(
        NESTED,
        &[
            "Rose",
            "Rose.leaf",
            "Rose.node",
            "Rose.rec",
            "Rose.rec_1",
            "ArrayRose",
        ],
    );
    let adms = rows_of(&pair, "np-seal-adm");
    let rose = slot_named(&pair, "Rose") as u64;
    let mut keys: Vec<(u64, u64)> = adms
        .iter()
        .map(|&r| (integer(&pair, r, "block"), integer(&pair, r, "first")))
        .collect();
    // `Rose`'s block holds the constant `Rose`.
    let holds = |block: u64| {
        let s = &pair.stores;
        let mut id = block;
        let mut found = false;
        while let vlean_cert::ArrayNode::Snoc { prefix, entry } =
            s.expression_arrays.rows[id as usize].node.node
        {
            found |= matches!(
                s.expressions.rows.iter().find(|r| r.id(s.expressions.providers) == Some(entry)).unwrap().node.node,
                vlean_cert::ExprNode::Const { slot, .. } if slot == rose
            );
            id = prefix;
        }
        found
    };
    keys.sort_by_key(|k| !holds(k.0));
    (pair, [keys[0], keys[1]])
}

/// Recompute every expression's axiom set from its constants' slots, as a prover that changed
/// slots' sets would, so the expression store stays consistent with them.
fn recompute_expression_axioms(cert: &mut Certificate) {
    let sets: Vec<(u64, Vec<[u32; 8]>)> = cert
        .stores
        .axiom_sets
        .iter()
        .map(|a| (a.id, a.addresses.clone().unwrap_or_default()))
        .collect();
    let opened = |id: u64| sets.iter().find(|(i, _)| *i == id).unwrap().1.clone();
    let id_of = |mut addresses: Vec<[u32; 8]>| {
        addresses.sort_unstable();
        addresses.dedup();
        sets.iter()
            .find(|(_, a)| {
                let mut a = a.clone();
                a.sort_unstable();
                a == addresses
            })
            .map(|(i, _)| *i)
            .expect("an axiom set of the certificate")
    };
    let store = &cert.stores.expressions;
    let mut order: Vec<usize> = (0..store.rows.len()).collect();
    order.sort_by_key(|&i| store.rows[i].id(store.providers).unwrap());
    let position: HashMap<u64, usize> = (0..store.rows.len())
        .map(|i| (store.rows[i].id(store.providers).unwrap(), i))
        .collect();
    let mut ax: HashMap<u64, Vec<[u32; 8]>> = HashMap::new();
    for i in order {
        let row = &cert.stores.expressions.rows[i];
        let id = row.id(cert.stores.expressions.providers).unwrap();
        use vlean_cert::ExprNode::*;
        let children: Vec<u64> = match row.node.node {
            Fvar { ty, .. } => vec![ty],
            App { function, argument } => vec![function, argument],
            Lam { domain, body } | Pi { domain, body } => vec![domain, body],
            Let { ty, value, body } => vec![ty, value, body],
            Proj { target, .. } => vec![target],
            _ => vec![],
        };
        let mut set: Vec<[u32; 8]> = children.iter().flat_map(|c| ax[c].clone()).collect();
        if let Const { slot, .. } = row.node.node {
            set.extend(opened(cert.slots.rows[slot as usize].node.ax));
        }
        let new = id_of(set.clone());
        ax.insert(id, opened(new));
        cert.stores.expressions.rows[position[&id]].node.ax = new;
    }
}

#[test]
fn forged_nested_traces_are_refused() {
    let m = Mutations::new();
    let rose = recorded(NESTED, ROSE);
    let mut report = vec![];

    // 1. The auxiliary type left out of the publication: its `publish-aux` row and its rule rows
    // are gone, while `Rose.rec` still mentions it.
    let mut c = rose.clone();
    let aux = rows_of(&c, "np-seal-publish-aux");
    let rules = rows_of(&c, "np-seal-publish-rule");
    remove_rows(&mut c, [aux, rules].concat());
    let reference = vlean_refcheck::check(&c)
        .map(|_| ())
        .map_err(|e| e.to_string());
    let traces = forged(&m, &rose, |rows| {
        rows.get_mut("np-seal-publish-aux").unwrap().clear();
        rows.get_mut("np-seal-publish-rule").unwrap().clear();
    });
    report.push(("aux-left-out", reference, traces));

    // 2. One rule of `Rose.rec` left out, its link of the rule chain provided by nothing.
    let mut c = rose.clone();
    let last = *rows_of(&c, "np-seal-publish-ctor").last().unwrap();
    c.rules.remove(last);
    let reference = vlean_refcheck::check(&c)
        .map(|_| ())
        .map_err(|e| e.to_string());
    let traces = forged(&m, &rose, |rows| {
        rows.get_mut("np-seal-publish-ctor").unwrap().pop();
    });
    report.push(("rule-left-out", reference, traces));

    // 2'. The same link provided by a copy of `ArrayRose`'s rule row moved to `Rose`'s key and
    // rule position.
    let (pair, [ka, kb]) = rose_pair();
    let mut c = pair.clone();
    let mine = keyed_rows(&c, "np-seal-publish-ctor", ka);
    let theirs = keyed_rows(&c, "np-seal-publish-ctor", kb);
    let gone = *mine.last().unwrap();
    let (i, j) = (integer(&c, gone, "i"), integer(&c, gone, "j"));
    let mut copy = c.rules[theirs[0]].clone();
    for (field, value) in [("block", ka.0), ("first", ka.1), ("i", i), ("j", j)] {
        copy.fields.insert(field.into(), Field::Integer(value));
    }
    c.rules.remove(gone);
    c.rules.push(copy);
    let reference = vlean_refcheck::check(&c)
        .map(|_| ())
        .map_err(|e| e.to_string());
    let traces = forged(&m, &pair, |rows| {
        let ctor = rows.get_mut("np-seal-publish-ctor").unwrap();
        // The witness keys are the prover's repacked ids: tell the blocks apart by row order of
        // the certificate (`Rose`'s rows come first, as recorded).
        let keys: Vec<(F, F)> = {
            let mut ks: Vec<(F, F)> = ctor.iter().map(key_of).collect();
            ks.dedup();
            ks
        };
        let (wa, wb) = (keys[0], keys[1]);
        let mine: Vec<usize> = (0..ctor.len())
            .filter(|&r| key_of(&ctor[r]) == wa)
            .collect();
        let theirs = (0..ctor.len()).find(|&r| key_of(&ctor[r]) == wb).unwrap();
        let gone = *mine.last().unwrap();
        let (i, j) = (input(&ctor[gone], "i"), input(&ctor[gone], "j"));
        let mut copy = ctor[theirs].clone();
        copy.insert("block".into(), wa.0);
        copy.insert("first".into(), wa.1);
        copy.insert("i".into(), i);
        copy.insert("j".into(), j);
        ctor.remove(gone);
        ctor.push(copy);
    });
    report.push(("rule-forged-from-another-key", reference, traces));

    // 3. `Rose`'s admission chained to `ArrayRose`'s certified fact: `Rose`'s `certified` row is
    // gone and its `adm` row carries `ArrayRose`'s key.
    let mut c = pair.clone();
    let adm = keyed_rows(&c, "np-seal-adm", ka)[0];
    c.rules[adm]
        .fields
        .insert("block".into(), Field::Integer(kb.0));
    c.rules[adm]
        .fields
        .insert("first".into(), Field::Integer(kb.1));
    let certified = keyed_rows(&c, "np-seal-certified", ka);
    remove_rows(&mut c, certified);
    let reference = vlean_refcheck::check(&c)
        .map(|_| ())
        .map_err(|e| e.to_string());
    let traces = forged(&m, &pair, |rows| {
        let mut ks: Vec<(F, F)> = rows["np-seal-adm"].iter().map(key_of).collect();
        let certified = rows.get_mut("np-seal-certified").unwrap();
        // The admission rows are in recording order: `Rose` first.
        let (wa, wb) = (ks.remove(0), ks.remove(0));
        certified.retain(|r| key_of(r) != wa);
        let adm = rows.get_mut("np-seal-adm").unwrap();
        let row = adm.iter_mut().find(|r| key_of(r) == wa).unwrap();
        row.insert("block".into(), wb.0);
        row.insert("first".into(), wb.1);
    });
    report.push(("seal-on-another-certified", reference, traces));

    // 4. `NestedAxiom` published with the empty axiom set: every axiom column of the fold, the
    // admission and the publication, and the block's slots, claim it.
    let axiom = recorded(
        NESTED,
        &[
            "NestedAxiom",
            "NestedAxiom.node",
            "NestedAxiom.rec",
            "NestedAxiom.rec_1",
        ],
    );
    let empty = hash::to_u32s(&hash::axiom_set(&[]).unwrap());
    let empty = axiom
        .stores
        .axiom_sets
        .iter()
        .find(|a| a.digest == empty)
        .unwrap()
        .id;
    let mut lied = axiom.clone();
    for &e in &lied.exports.clone() {
        lied.slots.rows[e as usize].node.ax = empty;
    }
    recompute_expression_axioms(&mut lied);
    let columns = [
        "type_axioms",
        "prior_axioms",
        "next_axioms",
        "member_axioms",
        "ax",
        "block_axioms",
        "ctor_axioms",
    ];
    let mut c = lied.clone();
    for row in c
        .rules
        .iter_mut()
        .filter(|r| r.rule.starts_with("np-seal-"))
    {
        for col in columns {
            if row.fields.contains_key(col) {
                row.fields.insert(col.into(), Field::Integer(empty));
            }
        }
    }
    let reference = vlean_refcheck::check(&c)
        .map(|_| ())
        .map_err(|e| e.to_string());
    let traces = forged(&m, &lied, |rows| {
        for (rule, rs) in rows.iter_mut() {
            if rule.starts_with("np-seal-") {
                for row in rs {
                    for col in columns {
                        if row.contains_key(col) {
                            // The circuit's empty axiom set is its reserved id 0.
                            row.insert(col.into(), F::ZERO);
                        }
                    }
                }
            }
        }
    });
    report.push(("smaller-axiom-set", reference, traces));

    // Each forged case: the reference checker's message, and exactly the failing AIRs and the
    // unbalanced buses of its forged traces, which the constraint debugger refuses.
    use Bus::*;
    let expected: [(&str, &str, &[&str], &[Bus]); 5] = [
        (
            "aux-left-out",
            "missing structural premise NestedPublic(NpOuter",
            &[],
            &[
                Admitted,
                Address,
                ExportCore,
                InterfaceCoordinate,
                InterfaceFields,
                InterfaceRule,
                NpOuter,
            ],
        ),
        (
            "rule-left-out",
            "import-only slot has no base declaration hash",
            &[],
            &[
                Admitted,
                Address,
                ExportCore,
                InterfaceCoordinate,
                InterfaceFields,
                InterfaceRule,
                NpInner,
            ],
        ),
        (
            "rule-forged-from-another-key",
            "duplicate nested member slot",
            &["group-np-seal"],
            &[
                Admitted,
                Address,
                ExportCore,
                FamilyName,
                InterfaceCoordinate,
                InterfaceFields,
                InterfaceRule,
                NpHdr,
                NpCtorE,
                NpRecE,
                NpRuleE,
                NpBlockRoot,
                NpInner,
            ],
        ),
        (
            "seal-on-another-certified",
            "missing structural premise NestedPublic(NpAnchor",
            &[],
            &[AdmissionSpan, NpHdr, NpAnchor, NpBlockRoot, NpOuter],
        ),
        (
            "smaller-axiom-set",
            "wrong block axioms in nested specification",
            &["axiom-subset"],
            &[BlockAxioms],
        ),
    ];
    assert_eq!(report.len(), expected.len());
    for ((label, reference, traces), (l2, reason, airs, buses)) in report.iter().zip(expected) {
        assert_eq!(*label, l2);
        let error = reference.as_ref().expect_err(label);
        assert!(
            error.contains(reason),
            "{label}: the reference checker: {error}"
        );
        super::premise_controls::reject_exact(&m, traces, airs, buses, label);
    }
}

/// The full path on every nested block of a Lean export, for measuring coverage over real
/// libraries (their exports are too large to commit): each block is recorded on its own through
/// the production recorder (`emit_unit`, earlier constants imported), replayed in `vlean-refcheck`
/// with nothing assumed and, unless `VLEAN_NO_DEBUG` is set, run through the constraint debugger.
/// Set `VLEAN_MEASURE_SHAPE` to report the proving cost after replay, including when a block
/// is too large to debug and `VLEAN_NO_DEBUG` is set. Add `VLEAN_MEASURE_RULES` to print
/// each rule's row count, its selector group and the group's interactions per padded row.
/// One line per block. `VLEAN_EXPORT` names the export; `VLEAN_ONLY` and `VLEAN_SKIP` (names of
/// first types, comma separated) select blocks. Run with `--ignored --nocapture`.
#[test]
#[ignore]
fn export_nested_blocks_full_path() {
    use vlean_trace::certificate::emit_unit;
    use vlean_trace::env::Declaration;
    let Ok(path) = std::env::var("VLEAN_EXPORT") else {
        panic!("set VLEAN_EXPORT to a Lean export");
    };
    let list = |key: &str| -> Option<Vec<String>> {
        std::env::var(key)
            .ok()
            .map(|v| v.split(',').map(str::to_string).collect())
    };
    let (only, skip) = (list("VLEAN_ONLY"), list("VLEAN_SKIP").unwrap_or_default());
    let debug = std::env::var("VLEAN_NO_DEBUG").is_err();
    let file = std::io::BufReader::new(std::fs::File::open(&path).unwrap());
    let (mut env, decls, mut source) = env::load_with_import(file).unwrap();
    let mut boundary = Boundary::from_export(&env, &decls, &mut source).unwrap();
    drop(source);
    let measure = std::env::var_os("VLEAN_MEASURE_SHAPE").is_some();
    let m = (debug || measure).then(Mutations::new);
    let (mut blocks, mut accepted) = (0, 0);
    for unit in &decls {
        let members: Vec<_> = match unit {
            Declaration::Simple(c) => vec![c.clone()],
            Declaration::Inductive { types, ctors, recs } => {
                types.iter().chain(ctors).chain(recs).cloned().collect()
            }
        };
        let name = env.name_string(members[0].name);
        let nested = members
            .iter()
            .any(|c| matches!(c.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0));
        let wanted = only.as_ref().is_none_or(|o| o.contains(&name)) && !skip.contains(&name);
        if nested && wanted {
            blocks += 1;
            let start = std::time::Instant::now();
            let result = emit_unit(&mut env, &mut boundary, unit, usize::MAX);
            let recorded = start.elapsed();
            let verdict = match result {
                Err((e, _)) => format!("DECLINED {e}"),
                Ok(cert) => match vlean_refcheck::check(&cert) {
                    Err(e) => format!("REPLAY-REFUSED rows {}: {e}", cert.rules.len()),
                    Ok(_) => {
                        let rows = cert.rules.len();
                        if measure && std::env::var_os("VLEAN_MEASURE_RULES").is_some() {
                            let m = m.as_ref().unwrap();
                            let mut counts = std::collections::BTreeMap::new();
                            for row in &cert.rules {
                                *counts.entry(row.rule.as_str()).or_insert(0usize) += 1;
                            }
                            for (name, count) in counts {
                                let (i, _) = m.circuit.locate(name).unwrap();
                                eprintln!(
                                    "COUNT {name} {count} {} {}",
                                    m.circuit.air_name(i).unwrap(),
                                    m.vk.inner.per_air[i].num_interactions()
                                );
                            }
                        }
                        let debugged = m.as_ref().filter(|_| debug).map(|m| {
                            let start = std::time::Instant::now();
                            let traces = m.honest(&cert);
                            // The largest rule AIR (the range tables have fixed heights).
                            let (air, height) = traces
                                .iter()
                                .enumerate()
                                .filter_map(|(i, t)| {
                                    let name = m.circuit.air_name(i)?;
                                    let t = t.as_ref()?;
                                    (!name.starts_with("range"))
                                        .then(|| (name, t.matrix.values.len() / t.matrix.width))
                                })
                                .max_by_key(|&(_, h)| h)
                                .unwrap_or(("none", 0));
                            format!(
                                ", debugger ok in {:?}, largest AIR {air} at height {height}",
                                start.elapsed()
                            )
                        });
                        accepted += 1;
                        let cost = if measure {
                            let m = m.as_ref().unwrap();
                            let (cells, leaves, slots) =
                                m.circuit.measure_shape_owned(cert, &m.vk).unwrap();
                            format!(", {cells} padded cells, {leaves} GKR leaves, {slots} interaction slots")
                        } else {
                            String::new()
                        };
                        format!(
                            "ACCEPTED rows {rows}, recorded in {recorded:?}{}{cost}",
                            debugged.unwrap_or_default()
                        )
                    }
                },
            };
            eprintln!("NESTED {name} ({} members): {verdict}", members.len());
        }
        for c in members {
            env.add(c);
        }
    }
    eprintln!("TOTAL nested {blocks} accepted {accepted}");
}
