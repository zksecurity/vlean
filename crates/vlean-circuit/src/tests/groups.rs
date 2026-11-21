//! Selector groups (DESIGN.md section 8.13): inventory bounds, recursion-verifier acceptance,
//! construction-time refusals, and trace-level mutations of group rows.
//!
//! A mutation is checked three ways: by the concrete evaluator `Group::failures`, which mirrors
//! `eval`; by evaluating the constraints of the verifying key (the production constraint set) on
//! the mutated row, which names the failing constraints through `Group::labels`; and by the
//! debugger on the whole trace, which must reject the mutated row.

use std::{
    collections::HashMap,
    panic::{catch_unwind, AssertUnwindSafe},
    sync::Arc,
};

use openvm_stark_backend::{
    air_builders::symbolic::{get_symbolic_builder, SymbolicDagBuilder},
    keygen::{
        types::{MultiStarkVerifyingKey, TraceWidth},
        MultiStarkKeygenBuilder,
    },
    AirRef, StarkEngine,
};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use vlean_spike::{
    interactions::{eval_all, Trace, Traces},
    kernel::circuit::proving_ctx,
    Engine, F, SC,
};

use super::{emit, engine, panic_message, INDUCTIVES};
use crate::{
    air::{c, Bus, Group, Label, Row, Spec},
    KernelCircuit, Table,
};

/// The recursion verifier's limit on the AIRs of a child key (`VerifierSubCircuit`).
const RECURSION_AIR_LIMIT: usize = 256;
/// The kernel's own budget, leaving room for more rule AIRs below the limit.
const AIR_TARGET: usize = 224;

const LOGUP: &str = "LogUp multiset equality check failed.";

fn groups(circuit: &KernelCircuit) -> impl Iterator<Item = (usize, &Arc<Group>)> {
    circuit
        .tables
        .iter()
        .enumerate()
        .filter_map(|(i, table)| match table {
            Table::Group(group) => Some((i + 2, group)),
            Table::Single(_) => None,
        })
}

/// The debugger's message for a constraint failure of a group AIR on row `r`. Every group AIR
/// is named `Group`; the tests mutate one group only, so the row pins the mutation.
fn group_constraint_at(r: usize) -> String {
    format!("constraints had nonzero value on air Group,row {r}\n")
}

/// Deterministic pseudo-random field elements (SplitMix64).
fn random_row(width: usize, seed: u64) -> Vec<F> {
    let mut state = seed;
    (0..width)
        .map(|_| {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            F::from_u64(z ^ (z >> 31))
        })
        .collect()
}

/// The key node of every constraint of group AIR `air`, in the order of `Group::labels`.
///
/// Keygen deduplicates constraints, so the key alone does not say which constraint is which.
/// The group's constraints are re-derived symbolically in assertion order and interned the way
/// keygen interns them; the resulting nodes must be the key's own nodes, and their set must be
/// exactly the key's constraint set.
fn label_nodes(vk: &MultiStarkVerifyingKey<SC>, air: usize, group: &Group) -> Vec<usize> {
    let width = TraceWidth {
        preprocessed: None,
        cached_mains: vec![],
        common_main: group.width(),
    };
    let symbolic = get_symbolic_builder::<F, _>(group, &width).constraints();
    let mut dag = SymbolicDagBuilder::new();
    let nodes: Vec<usize> = symbolic
        .constraints
        .iter()
        .map(|constraint| dag.add_expr(constraint))
        .collect();
    let key = &vk.inner.per_air[air].symbolic_constraints.constraints;
    assert_eq!(nodes.len(), group.labels().len(), "{}", group.name);
    assert_eq!(
        dag.nodes[..],
        key.nodes[..dag.nodes.len()],
        "{}",
        group.name
    );
    let mut set = nodes.clone();
    set.sort();
    set.dedup();
    assert_eq!(set, key.constraint_idx, "{}", group.name);
    nodes
}

/// The constraints of `vk`'s group AIR `air` that fail on `row`, named by the group's labels,
/// with `nodes` from `label_nodes`.
fn key_failures(
    vk: &MultiStarkVerifyingKey<SC>,
    air: usize,
    group: &Group,
    nodes: &[usize],
    row: &[F],
) -> Vec<Label> {
    let key = &vk.inner.per_air[air].symbolic_constraints.constraints;
    let values = eval_all(&key.nodes, row, row, &[], false, false);
    nodes
        .iter()
        .zip(group.labels())
        .filter(|&(&node, _)| values[node] != F::ZERO)
        .map(|(_, label)| label)
        .collect()
}

/// Every key interaction of AIR `air` on `row`: bus, `count_weight`, message, and count.
fn key_interactions(
    vk: &MultiStarkVerifyingKey<SC>,
    air: usize,
    row: &[F],
) -> Vec<(u16, u32, Vec<F>, F)> {
    let symbolic = &vk.inner.per_air[air].symbolic_constraints;
    let values = eval_all(&symbolic.constraints.nodes, row, row, &[], false, false);
    symbolic
        .interactions
        .iter()
        .map(|interaction| {
            (
                interaction.bus_index,
                interaction.count_weight,
                interaction.message.iter().map(|&m| values[m]).collect(),
                values[interaction.count],
            )
        })
        .collect()
}

#[test]
fn inventory_fits_the_recursion_verifier() {
    let circuit = KernelCircuit::new();
    let airs = circuit.airs().len();
    assert!(
        airs <= RECURSION_AIR_LIMIT,
        "{airs} kernel AIRs exceed the recursion verifier's limit"
    );
    assert!(airs <= AIR_TARGET, "{airs} kernel AIRs exceed the target");
}

/// The multiplicity filler maps the k-th interaction of a group's verifying key to the member
/// that owns it (`Group::interaction_member`), which relies on the key keeping the builder's
/// evaluation order. Each key interaction is evaluated on random rows and compared with the
/// builder's interaction of the same index, so that two interactions on one bus cannot trade
/// places unnoticed. A mistake here costs completeness only: the filler is untrusted, and a
/// count put on the wrong row is refused by the group's constraints.
#[test]
fn the_key_keeps_the_interaction_order_of_every_group() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for (air, group) in groups(&circuit) {
        for seed in 0..3 {
            let row = random_row(group.width(), seed);
            let key = key_interactions(&vk, air, &row);
            let builder = group.interaction_values(&row);
            assert_eq!(key.len(), builder.len(), "{}", group.name);
            for (k, (key, (bus, message, count, kind))) in key.into_iter().zip(builder).enumerate()
            {
                let (key_bus, weight, key_message, key_count) = key;
                let context = format!("{} interaction {k} ({kind})", group.name);
                assert_ne!(count, F::ZERO, "{context}: a degenerate probe");
                assert_eq!(key_bus, bus, "{context}");
                assert_eq!(key_message, message, "{context}");
                // Lookups send `count` with weight 1; providers (weight 0) and fixed providers
                // (weight 1) receive, so the key holds `-count`.
                let expected = match kind {
                    "lookup" => (1, count),
                    "provider" => (0, -count),
                    _ => (1, -count),
                };
                assert_eq!((weight, key_count), expected, "{context}");
            }
        }
    }
}

#[test]
fn kernel_key_is_accepted_by_the_recursion_verifier() {
    let (_, vk) = KernelCircuit::new().keygen(&engine());
    assert!(vk.inner.per_air.len() <= RECURSION_AIR_LIMIT);
    let public_widths: Vec<_> = vk
        .inner
        .per_air
        .iter()
        .enumerate()
        .filter_map(|(i, air)| {
            let width = air.params.num_public_values;
            (width > 0).then_some((i, width))
        })
        .collect();
    assert_eq!(
        public_widths,
        [(crate::IMPORTS_AIR, 8), (crate::EXPORTS_AIR, 8)]
    );
    // Panics on a key the recursion circuit cannot verify.
    vlean_spike::agg::SubCircuit::new(Arc::new(vk));
}

#[test]
fn the_ungrouped_kernel_key_is_refused_by_the_recursion_verifier() {
    let circuit = KernelCircuit::with_groups(&[]);
    let (_, vk) = circuit.keygen(&engine());
    assert!(vk.inner.per_air.len() > RECURSION_AIR_LIMIT);
    let payload = catch_unwind(AssertUnwindSafe(|| {
        vlean_spike::agg::SubCircuit::new(Arc::new(vk));
    }))
    .expect_err("the recursion verifier accepted more than 256 AIRs");
    let message = panic_message(&*payload);
    assert!(message.contains("at most 256 AIRs"), "{message}");
}

fn refusal(members: Vec<Spec>) -> String {
    let payload = catch_unwind(AssertUnwindSafe(|| Group::new("test", members)))
        .expect_err("a group accepted a member it must refuse");
    panic_message(&*payload).to_owned()
}

#[test]
fn groups_refuse_members_that_read_other_rows() {
    for (spec, reason) in [
        (crate::rule::admission_spans(), "not row-local"),
        (crate::boundary::imports_air(), "has public values"),
        (crate::store::level_air(), "not row-local"),
    ] {
        let name = spec.name.clone();
        let message = refusal(vec![spec]);
        assert!(message.contains(reason), "{name}: {message}");
    }
}

/// A member whose rows are all trivial: `valid * (x - 5) = 0`.
fn trivial_member(name: &str) -> Spec {
    let mut spec = Spec::new(name, 0);
    let x = spec.input("x");
    spec.eq(spec.valid.clone(), x, c(5));
    spec
}

#[test]
fn groups_accept_a_provider_multiplicity_guard() {
    let mut spec = trivial_member("provider");
    let x = spec.input("x");
    spec.provide(Bus::Range, [x], spec.valid.clone());
    Group::new("test", vec![spec]);
}

#[test]
fn groups_refuse_a_dropped_constraint_that_is_not_a_multiplicity_guard() {
    // `(1 - valid) * x = 0` vanishes at valid = 1 like a multiplicity guard, but constrains an
    // ordinary column: it would only be enforced on standalone padding rows.
    let mut spec = trivial_member("guard");
    let x = spec.input("x");
    spec.eq(c(1) - spec.valid.clone(), x, c(0));
    let message = refusal(vec![spec]);
    assert!(
        message.contains(
            "member guard constraint 2 vanishes at valid = 1 but is not the \
             multiplicity guard of one of its providers"
        ),
        "{message}"
    );
}

#[test]
fn groups_refuse_a_member_whose_padding_row_counts() {
    let mut spec = trivial_member("counting");
    let x = spec.input("x");
    spec.lookup(Bus::Range, [x], c(1));
    let message = refusal(vec![trivial_member("other"), spec]);
    assert!(
        message.contains(
            "the padding row of member counting has a non-zero count on its interaction 0"
        ),
        "{message}"
    );
}

#[test]
fn groups_refuse_a_member_whose_padding_row_fails() {
    // `1 * (valid * 1 - 1) = 0` is identically zero once valid = 1, but forces every row of
    // the standalone AIR to be valid: a group could not reproduce that.
    let mut spec = trivial_member("forced");
    spec.eq(c(1), spec.valid.clone(), c(1));
    let message = refusal(vec![spec]);
    assert!(
        message.contains("the padding row of member forced violates its constraint 2"),
        "{message}"
    );
}

/// An active group: its AIR index, the group, and each member row as (row, member).
type ActiveGroup<'a> = (usize, &'a Arc<Group>, Vec<(usize, usize)>);

struct Fixture {
    circuit: KernelCircuit,
    engine: Engine,
    vk: MultiStarkVerifyingKey<SC>,
    traces: Traces,
    /// `label_nodes` of every group AIR.
    nodes: HashMap<usize, Vec<usize>>,
}

/// A product use with a non-zero gate on an honest row: the group's AIR, the group, the row,
/// the member, the label index of the use, and the product slot.
#[derive(Clone)]
struct ProductUse {
    air: usize,
    group: Arc<Group>,
    row: usize,
    member: usize,
    label: usize,
    slot: usize,
}

impl Fixture {
    fn new() -> Self {
        Self::with(&["RightIndex.rec"])
    }

    fn with(names: &[&str]) -> Self {
        Self::from_source(INDUCTIVES, names)
    }

    fn from_source(source: &str, names: &[&str]) -> Self {
        let circuit = KernelCircuit::new();
        let engine = engine();
        let (_, vk) = circuit.keygen(&engine);
        let cert = emit(source, names);
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        let nodes = groups(&circuit)
            .map(|(air, group)| (air, label_nodes(&vk, air, group)))
            .collect();
        Self {
            circuit,
            engine,
            vk,
            traces,
            nodes,
        }
    }

    fn rows(&self, air: usize) -> Vec<Vec<F>> {
        let matrix = &self.traces[air].as_ref().unwrap().matrix;
        matrix
            .values
            .chunks(matrix.width)
            .map(<[F]>::to_vec)
            .collect()
    }

    /// Group rows with their member, for every active group.
    fn member_rows(&self) -> Vec<ActiveGroup<'_>> {
        groups(&self.circuit)
            .filter(|(air, _)| self.traces[*air].is_some())
            .map(|(air, group)| {
                let n = group.members().len();
                let rows = self
                    .rows(air)
                    .iter()
                    .enumerate()
                    .filter_map(|(r, row)| (0..n).find(|&i| row[i] == F::ONE).map(|i| (r, i)))
                    .collect();
                (air, group, rows)
            })
            .collect()
    }

    /// A group with rows of two different members: (air, group, row of a, a, b).
    fn two_members(&self) -> (usize, Arc<Group>, usize, usize, usize) {
        for (air, group, rows) in self.member_rows() {
            let (r, a) = rows[0];
            if let Some(&(_, b)) = rows.iter().find(|(_, i)| *i != a) {
                return (air, group.clone(), r, a, b);
            }
        }
        panic!("no group of the fixture has rows of two members")
    }

    /// A member row providing a fact that is consumed: (air, group, row, member, column).
    fn consumed_provider(&self) -> (usize, Arc<Group>, usize, usize, usize) {
        for (air, group, rows) in self.member_rows() {
            let values = self.rows(air);
            for (r, i) in rows {
                if let Some(m) = group
                    .multiplicity_columns(i)
                    .into_iter()
                    .find(|&m| values[r][m] != F::ZERO)
                {
                    return (air, group.clone(), r, i, m);
                }
            }
        }
        panic!("no group row of the fixture provides a consumed fact")
    }

    /// Every product use whose gate is non-zero on an honest member row.
    fn product_uses(&self) -> Vec<ProductUse> {
        let mut out = Vec::new();
        for (air, group, rows) in self.member_rows() {
            let values = self.rows(air);
            let labels = group.labels();
            for (r, i) in rows {
                for (k, label) in labels.iter().enumerate() {
                    let Label::ProductUse { member, slot, .. } = *label else {
                        continue;
                    };
                    if member == i && group.gate_and_target(k, &values[r]).0 != F::ZERO {
                        out.push(ProductUse {
                            air,
                            group: group.clone(),
                            row: r,
                            member,
                            label: k,
                            slot,
                        });
                    }
                }
            }
        }
        out
    }

    fn set(&mut self, air: usize, r: usize, row: &[F]) {
        let matrix = &mut self.traces[air].as_mut().unwrap().matrix;
        let width = matrix.width;
        if matrix.values.len() < (r + 1) * width {
            let height = (r + 1).next_power_of_two();
            matrix.values.resize(height * width, F::ZERO);
        }
        matrix.values[r * width..(r + 1) * width].copy_from_slice(row);
    }

    /// The constraints of the verifying key that fail on `row` of group AIR `air`, which must
    /// agree with the concrete evaluator.
    fn failures(&self, air: usize, group: &Group, row: &[F]) -> Vec<Label> {
        let failures = key_failures(&self.vk, air, group, &self.nodes[&air], row);
        assert_eq!(failures, group.failures(row), "{}", group.name);
        failures
    }

    /// The debugger's panic message for a trace it must reject.
    fn rejection(&self) -> String {
        let payload = catch_unwind(AssertUnwindSafe(|| {
            self.engine
                .debug(&self.circuit.airs(), &proving_ctx(&self.traces))
        }))
        .expect_err("the debugger accepted a mutated group trace");
        panic_message(&*payload).to_owned()
    }

    /// Assert that the debugger rejects the trace through a group constraint on row `r`.
    fn rejects_at(&self, r: usize) {
        let message = self.rejection();
        assert!(message.contains(&group_constraint_at(r)), "{message}");
    }
}

#[test]
fn honest_group_rows_satisfy_every_group_constraint() {
    let fixture = Fixture::new();
    let mut active = 0;
    for (air, group) in groups(&fixture.circuit) {
        let Some(trace) = &fixture.traces[air] else {
            continue;
        };
        active += 1;
        for row in trace.matrix.values.chunks(group.width()) {
            assert_eq!(fixture.failures(air, group, row), vec![], "{}", group.name);
        }
    }
    assert!(active > 0);
    // A group none of whose members has a row is absent from the proof.
    assert!(groups(&fixture.circuit).any(|(air, _)| fixture.traces[air].is_none()));
}

/// An independent check of the rewriting: every honest member row satisfies the member's
/// original standalone constraints (read out of the group row through the layout, with
/// `valid = 1`), and corrupting one member column breaks the standalone constraints exactly when
/// it breaks the group's constraints. The auxiliary products are recomputed after corruption,
/// as an honest prover would.
#[test]
fn group_rows_agree_with_the_standalone_member_constraints() {
    check_standalone(&Fixture::new());
}

fn check_standalone(fixture: &Fixture) {
    let (mut rows, mut agree_fail, mut agree_hold) = (0, 0, 0);
    for (air, group, member_rows) in fixture.member_rows() {
        let values = fixture.rows(air);
        let mut corrupted = vec![false; group.members().len()];
        for (r, i) in member_rows {
            let name = &group.members()[i].name;
            let member = group.member_values(i, &values[r]);
            assert_eq!(
                group.standalone_failures(i, &member),
                Vec::<usize>::new(),
                "{name}"
            );
            rows += 1;
            if std::mem::replace(&mut corrupted[i], true) {
                continue;
            }
            for k in 1..member.len() {
                let mut member = member.clone();
                member[k] += F::ONE;
                let row = group.place(i, &member);
                let standalone = !group.standalone_failures(i, &member).is_empty();
                let grouped = !fixture.failures(air, group, &row).is_empty();
                assert_eq!(standalone, grouped, "{name} column {k}");
                if standalone {
                    agree_fail += 1;
                } else {
                    agree_hold += 1;
                }
            }
        }
    }
    eprintln!("{rows} member rows; {agree_fail} corruptions fail both, {agree_hold} hold both");
    assert!(rows > 0 && agree_fail > 0 && agree_hold > 0);
}

#[test]
fn a_group_row_cannot_select_two_members() {
    let mut fixture = Fixture::new();
    let (air, group, r, _, b) = fixture.two_members();
    let mut row = fixture.rows(air)[r].clone();
    row[b] = F::ONE;
    assert!(fixture
        .failures(air, &group, &row)
        .contains(&Label::SelectorSum));
    fixture.set(air, r, &row);
    fixture.rejects_at(r);
}

/// A synthetic group built into a one-AIR circuit, for rows that no kernel group can have.
struct Synthetic {
    group: Arc<Group>,
    engine: Engine,
    vk: MultiStarkVerifyingKey<SC>,
    nodes: Vec<usize>,
}

impl Synthetic {
    /// Group `members`; `honest` must be an accepted row.
    fn new(members: Vec<Spec>, honest: &[F]) -> Self {
        let group = Arc::new(Group::new("synthetic", members));
        let engine = engine();
        let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
        builder.add_air(group.clone() as AirRef<SC>);
        let vk = builder.generate_pk().unwrap().get_vk();
        let nodes = label_nodes(&vk, 0, &group);
        let synthetic = Self {
            group,
            engine,
            vk,
            nodes,
        };
        assert_eq!(synthetic.group.failures(honest), vec![]);
        synthetic.debug(honest);
        synthetic
    }

    /// Two trivial members `a` and `b`. Layout: `sel_a`, `sel_b`, then pool column 0, which is
    /// `x` of both members, so `[1, 0, 5]` and `[0, 1, 5]` are honest rows.
    fn trivial() -> Self {
        let synthetic = Self::new(
            vec![trivial_member("a"), trivial_member("b")],
            &[F::ONE, F::ZERO, F::from_u32(5)],
        );
        assert_eq!(synthetic.group.width(), 3);
        synthetic
    }

    /// Run the debugger on a two-row trace: `row`, then a padding row.
    fn debug(&self, row: &[F]) {
        let width = self.group.width();
        assert_eq!(row.len(), width);
        let mut values = row.to_vec();
        values.resize(2 * width, F::ZERO);
        let traces: Traces = vec![Some(Trace {
            matrix: RowMajorMatrix::new(values, width),
            public_values: vec![],
        })];
        self.engine
            .debug(&[self.group.clone() as AirRef<SC>], &proving_ctx(&traces));
    }

    /// The key's failures on `row`, and the debugger's rejection, which must be on row 0.
    fn reject(&self, row: &[F]) -> Vec<Label> {
        let failures = key_failures(&self.vk, 0, &self.group, &self.nodes, row);
        assert_eq!(failures, self.group.failures(row));
        let payload = catch_unwind(AssertUnwindSafe(|| self.debug(row)))
            .expect_err("the debugger accepted a mutated group row");
        let message = panic_message(&*payload);
        assert!(message.contains(&group_constraint_at(0)), "{message}");
        failures
    }
}

#[test]
fn two_selected_members_are_rejected_by_the_selector_sum_alone() {
    // Both members' constraints hold on this row, so only the selector sum can reject it.
    let synthetic = Synthetic::trivial();
    let row = [F::ONE, F::ONE, F::from_u32(5)];
    assert_eq!(synthetic.reject(&row), vec![Label::SelectorSum]);
}

#[test]
fn non_boolean_selectors_are_rejected_by_selector_booleanity() {
    // Selectors (2, -1) sum to one, and both members' constraints hold.
    let synthetic = Synthetic::trivial();
    let row = [F::TWO, F::NEG_ONE, F::from_u32(5)];
    assert_eq!(
        synthetic.reject(&row),
        vec![Label::Selector(0), Label::Selector(1)]
    );

    // On a real group row the members' scaled constraints may fail too, but the sum holds and
    // the first constraint to fail, the one the debugger reports, is a selector's booleanity.
    let mut fixture = Fixture::new();
    let (air, group, r, a, b) = fixture.two_members();
    let mut row = fixture.rows(air)[r].clone();
    row[a] = F::TWO;
    row[b] = F::NEG_ONE;
    let failures = fixture.failures(air, &group, &row);
    assert!(failures.contains(&Label::Selector(a)), "{failures:?}");
    assert!(failures.contains(&Label::Selector(b)), "{failures:?}");
    assert!(!failures.contains(&Label::SelectorSum), "{failures:?}");
    assert!(matches!(failures[0], Label::Selector(_)), "{failures:?}");
    fixture.set(air, r, &row);
    fixture.rejects_at(r);
}

#[test]
fn a_member_row_satisfies_the_member_constraints() {
    let mut fixture = Fixture::new();
    let (air, group, r, a, _) = fixture.two_members();
    let honest = fixture.rows(air)[r].clone();
    let mults = group.multiplicity_columns(a);
    // Corrupt the first shared column that one of the member's own constraints reads.
    let row = group.member_columns(a)[1..]
        .iter()
        .filter(|column| !mults.contains(column))
        .map(|&column| {
            let mut row = honest.clone();
            row[column] += F::ONE;
            row
        })
        .find(|row| {
            let failures = fixture.failures(air, &group, row);
            !failures.is_empty() && failures.iter().all(|f| f.member_constraint() == Some(a))
        })
        .expect("a member column that a member constraint reads");
    fixture.set(air, r, &row);
    fixture.rejects_at(r);
}

/// A fixture with product uses under non-zero gates: the binder annotations of
/// `AnnotatedField` are stripped by `annotation-step`, whose name comparison (`digest_equal`)
/// gates each limb's `is_zero` by the equality of the previous limbs. `RightIndex` adds rows of
/// `annotation-const`, which shares its product slots in `group-occurs`.
const PRODUCTS: &[&str] = &["AnnotatedField.rec", "RightIndex.rec"];

/// Corrupt one column of a member row that has a product use under a non-zero gate,
/// recompute every product slot from the corrupted row as an honest prover would, and then set
/// the used slot either to the use's target (`forge`: the use holds and the slot's product
/// differs from it) or leave it at its product (the slot is defined, and the target differs
/// from it). Returns the first corruption whose only failure in the key is the slot's definition
/// (`forge`) or the use itself.
fn mutate_product(fixture: &Fixture, case: &ProductUse, forge: bool) -> Option<Vec<F>> {
    let group = &case.group;
    let honest = &fixture.rows(case.air)[case.row];
    let expected = if forge {
        Label::ProductDefinition {
            member: case.member,
            slot: case.slot,
        }
    } else {
        group.labels()[case.label]
    };
    let mults = group.multiplicity_columns(case.member);
    let values = group.member_values(case.member, honest);
    (1..values.len()).find_map(|k| {
        if mults.contains(&group.member_columns(case.member)[k]) {
            return None;
        }
        let mut values = values.clone();
        values[k] += F::ONE;
        let mut row = group.place(case.member, &values);
        let (gate, target) = group.gate_and_target(case.label, &row);
        let (q, product) = group.product(case.member, case.slot, &row);
        if gate == F::ZERO || target == product {
            return None;
        }
        if forge {
            row[q] = target;
        }
        let failures = fixture.failures(case.air, group, &row);
        (failures == vec![expected]).then_some(row)
    })
}

/// Apply the first product mutation among `cases` whose only failure is the expected equation,
/// and check that the debugger rejects it on that row.
fn reject_product_mutation(fixture: &mut Fixture, cases: &[ProductUse], forge: bool) {
    let (case, row) = cases
        .iter()
        .find_map(|case| mutate_product(fixture, case, forge).map(|row| (case, row)))
        .expect("a product use whose mutation fails a single equation");
    let honest = fixture.rows(case.air)[case.row].clone();
    fixture.set(case.air, case.row, &row);
    fixture.rejects_at(case.row);
    fixture.set(case.air, case.row, &honest);
}

#[test]
fn a_forged_product_slot_is_rejected_by_its_definition() {
    // target' != left * right and q = target': the use `sel * g * (q - target)` holds, so only
    // the definition `sel * (left * right - q)` rejects the row.
    let mut fixture = Fixture::with(PRODUCTS);
    let cases = fixture.product_uses();
    reject_product_mutation(&mut fixture, &cases, true);
}

#[test]
fn a_wrong_product_target_is_rejected_by_its_use() {
    // q = left * right and target != q: only the use `sel * g * (q - target)` rejects the row.
    let mut fixture = Fixture::with(PRODUCTS);
    let cases = fixture.product_uses();
    reject_product_mutation(&mut fixture, &cases, false);
}

#[test]
fn a_shared_product_slot_is_checked_under_each_members_selector() {
    // In `group-occurs`, `annotation-step` and `annotation-const` share their product slots.
    // Both mutations on a row of `annotation-step` fail only that member's equations.
    let mut fixture = Fixture::with(PRODUCTS);
    let cases = fixture.product_uses();
    let case = cases
        .iter()
        .find(|case| case.group.members()[case.member].name == "annotation-step")
        .expect("a product use of annotation-step")
        .clone();
    let group = case.group.clone();
    let other = group
        .members()
        .iter()
        .position(|member| member.name == "annotation-const")
        .unwrap();
    let uses_slot = |member| {
        group.labels().contains(&Label::ProductDefinition {
            member,
            slot: case.slot,
        })
    };
    assert!(uses_slot(case.member) && uses_slot(other));
    let same_slot: Vec<ProductUse> = cases
        .iter()
        .filter(|c| c.air == case.air && c.member == case.member && c.slot == case.slot)
        .cloned()
        .collect();
    for forge in [true, false] {
        reject_product_mutation(&mut fixture, &same_slot, forge);
    }
    // On a row of `annotation-const` the same slot holds that member's product, defined under
    // its own selector: forging it fails `annotation-const`'s definition and nothing of
    // `annotation-step`. (Its uses of the slot have zero gates on honest rows, since an ordinary
    // constant's name differs from every annotation name in the first limb, so the complement
    // mutation needs the synthetic group below.)
    let (air, r) = fixture
        .member_rows()
        .into_iter()
        .find(|(air, _, _)| *air == case.air)
        .and_then(|(air, _, rows)| {
            rows.into_iter()
                .find(|&(_, i)| i == other)
                .map(|(r, _)| (air, r))
        })
        .expect("a row of annotation-const");
    let mut row = fixture.rows(air)[r].clone();
    let (q, _) = group.product(other, case.slot, &row);
    row[q] += F::ONE;
    assert_eq!(
        fixture.failures(air, &group, &row),
        vec![Label::ProductDefinition {
            member: other,
            slot: case.slot
        }]
    );
    fixture.set(air, r, &row);
    fixture.rejects_at(r);
}

/// A member with one product under a non-constant gate: `x * (y * z - w) = 0`.
fn product_member(name: &str) -> Spec {
    let mut spec = Spec::new(name, 0);
    let [x, y, z, w] = ["x", "y", "z", "w"].map(|n| spec.input(n));
    spec.polynomial(Row::Every, x, y, z, w);
    spec
}

#[test]
fn a_shared_product_slot_is_checked_for_each_member_of_a_synthetic_group() {
    // Two members whose only product shares slot 0 (column 6). Layout: `sel_a`, `sel_b`, the
    // pool `x, y, z, w`, and `q`.
    let row = |sel: [u32; 2], w: u32, q: u32| {
        sel.into_iter()
            .chain([1, 2, 3, w, q])
            .map(F::from_u32)
            .collect::<Vec<_>>()
    };
    let synthetic = Synthetic::new(
        vec![product_member("a"), product_member("b")],
        &row([1, 0], 6, 6),
    );
    assert_eq!(synthetic.group.width(), 7);
    synthetic.debug(&row([0, 1], 6, 6));
    for member in 0..2 {
        let mut sel = [0, 0];
        sel[member] = 1;
        // target 7 != 2 * 3, forged q = 7: only the definition fails.
        assert_eq!(
            synthetic.reject(&row(sel, 7, 7)),
            vec![Label::ProductDefinition { member, slot: 0 }]
        );
        // q = 2 * 3, target 7: only the use fails.
        assert_eq!(
            synthetic.reject(&row(sel, 7, 6)),
            vec![Label::ProductUse {
                member,
                index: 1,
                slot: 0
            }]
        );
    }
}

#[test]
fn a_consumed_fact_needs_its_selector() {
    let mut fixture = Fixture::new();
    let (air, group, r, i, m) = fixture.consumed_provider();
    let honest = fixture.rows(air)[r].clone();

    // Clearing the selector alone leaves a multiplicity off its member's rows.
    let mut row = honest.clone();
    row[i] = F::ZERO;
    let expected = Label::Multiplicity {
        member: i,
        column: m,
    };
    assert!(fixture.failures(air, &group, &row).contains(&expected));
    fixture.set(air, r, &row);
    fixture.rejects_at(r);

    // Clearing the multiplicities too satisfies every constraint, and the consumers of the
    // fact are left without a provider.
    for column in group.multiplicity_columns(i) {
        row[column] = F::ZERO;
    }
    assert_eq!(fixture.failures(air, &group, &row), vec![]);
    fixture.set(air, r, &row);
    let message = fixture.rejection();
    eprintln!("{}: {message}", group.name);
    assert_eq!(message, LOGUP);
}

#[test]
fn a_multiplicity_needs_its_member_selector() {
    let mut fixture = Fixture::new();
    let (air, group, r, i, m) = fixture.consumed_provider();
    let honest = fixture.rows(air)[r].clone();
    // Move the provider's multiplicity to a copy of its row whose selector is clear. The
    // message and the count are unchanged, so only `(1 - sel) * mult = 0` rejects this.
    let mut moved = honest.clone();
    moved[i] = F::ZERO;
    let mut kept = honest.clone();
    for column in group.multiplicity_columns(i) {
        if column != m {
            moved[column] = F::ZERO;
        }
    }
    kept[m] = F::ZERO;
    assert_eq!(
        fixture.failures(air, &group, &moved),
        vec![Label::Multiplicity {
            member: i,
            column: m
        }]
    );
    assert_eq!(fixture.failures(air, &group, &kept), vec![]);
    let height = fixture.rows(air).len();
    fixture.set(air, r, &kept);
    fixture.set(air, height, &moved);
    fixture.rejects_at(height);
}

#[test]
fn a_row_of_one_member_cannot_send_another_members_messages() {
    let mut fixture = Fixture::new();
    let (air, group, _, a, b) = fixture.two_members();
    let (r, _) = fixture
        .member_rows()
        .into_iter()
        .find(|(x, _, _)| *x == air)
        .unwrap()
        .2
        .into_iter()
        .find(|&(_, i)| i == b)
        .unwrap();
    let honest = fixture.rows(air)[r].clone();
    let sent = |row: &[F]| {
        group
            .counts(row)
            .into_iter()
            .filter(|&(member, count)| member == b && count != F::ZERO)
            .count()
    };
    assert!(sent(&honest) > 0);
    // Member b's complete witness, claimed by member a, with b's multiplicities cleared.
    let mut row = honest.clone();
    row[b] = F::ZERO;
    row[a] = F::ONE;
    for column in group.multiplicity_columns(b) {
        row[column] = F::ZERO;
    }
    // (ii) Interaction scoping: none of b's interactions counts on this row, in the key.
    for (k, (_, _, _, count)) in key_interactions(&fixture.vk, air, &row)
        .into_iter()
        .enumerate()
    {
        if group.interaction_member(k) == b {
            assert_eq!(count, F::ZERO, "{} interaction {k}", group.name);
        }
    }
    assert_eq!(sent(&row), 0);
    // (i) Member a's constraints, and only constraints of a, reject b's data.
    let failures = fixture.failures(air, &group, &row);
    assert!(!failures.is_empty());
    assert!(
        failures.iter().all(|f| f.member_constraint() == Some(a)),
        "{failures:?}"
    );
    fixture.set(air, r, &row);
    // Refill multiplicities as an honest prover would; b's providers are not eligible here.
    let traces = &mut fixture.traces;
    let mut counts = vlean_spike::interactions::collect_lookups(&fixture.vk, traces);
    crate::witness::assign_multiplicities(&fixture.circuit, &fixture.vk, traces, &mut counts);
    fixture.rejects_at(r);
}

/// Interaction scoping, independently of every member constraint: on any row with `sel_b = 0`,
/// a multiplicity of member b is refused by its guard unless it is zero, and once it is zero
/// every interaction of b counts zero in the key, whatever the other columns hold.
#[test]
fn an_unselected_member_counts_nothing() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for (air, group) in groups(&circuit) {
        let nodes = label_nodes(&vk, air, group);
        for b in 0..group.members().len() {
            let mut row = random_row(group.width(), 1000 + b as u64);
            row[b] = F::ZERO;
            let failures = key_failures(&vk, air, group, &nodes, &row);
            for m in group.multiplicity_columns(b) {
                assert!(failures.contains(&Label::Multiplicity {
                    member: b,
                    column: m
                }));
                row[m] = F::ZERO;
            }
            for (k, (_, _, _, count)) in key_interactions(&vk, air, &row).into_iter().enumerate() {
                if group.interaction_member(k) == b {
                    assert_eq!(count, F::ZERO, "{} interaction {k}", group.name);
                }
            }
        }
    }
}

/// Groups whose members serve standalone rules outside inductive admission (reduction, typing,
/// equality), and so may be active in a batch that admits no inductive (DESIGN.md section 8.13,
/// "Which batches pay"). They must stay narrow.
const HOT_PATH_GROUPS: &[&str] = &["group-nat-add", "group-reduction-helpers"];

/// A bus that a standalone AIR looks up and that only group members provide activates that group
/// in every batch using the standalone AIR. Every such bus must be provided by a narrow hot-path
/// group, so that a reduction does not pay for a wide admission group.
#[test]
fn standalone_consumers_activate_only_hot_path_groups() {
    use std::collections::BTreeSet;
    let ungrouped = KernelCircuit::with_groups(&[]);
    let owner: HashMap<&str, &str> = crate::groups::GROUPS
        .iter()
        .flat_map(|(group, members)| members.iter().map(move |member| (*member, *group)))
        .collect();
    let mut providers: HashMap<Bus, BTreeSet<&str>> = HashMap::new();
    let mut consumers: HashMap<Bus, BTreeSet<&str>> = HashMap::new();
    for table in &ungrouped.tables {
        let Table::Single(spec) = table else {
            unreachable!("no groups were requested")
        };
        for (bus, provides) in spec.bus_roles() {
            let map = if provides {
                &mut providers
            } else {
                &mut consumers
            };
            map.entry(bus).or_default().insert(&spec.name);
        }
    }
    let mut activated = BTreeSet::new();
    for (bus, users) in &consumers {
        let Some(sources) = providers.get(bus) else {
            continue; // the range table and Poseidon2 are not specs
        };
        if sources.iter().any(|p| !owner.contains_key(p))
            || users.iter().all(|u| owner.contains_key(u))
        {
            continue;
        }
        for source in sources {
            let group = owner[source];
            assert!(
                HOT_PATH_GROUPS.contains(&group),
                "{bus:?} is consumed by standalone AIRs but provided only by {source} in {group}"
            );
            activated.insert(group);
        }
    }
    assert_eq!(activated, HOT_PATH_GROUPS.iter().copied().collect());
}

#[test]
fn arithmetic_group_rows_enforce_selectors_and_provider_guards() {
    let mut arithmetic = Fixture::from_source(
        super::NAT_ARITHMETIC,
        &["literalDiv", "literalLand", "literalSub", "pinDivZero"],
    );
    // The constructor expansion rules live in the comparison group.
    let mut constructor = Fixture::from_source(super::LITERALS, &["literalSuccessorIndex"]);
    for (fixture, names) in [
        (
            &mut arithmetic,
            &[
                "group-natural-difference",
                "group-natural-product",
                "group-nat-add",
                "group-nat-logic-shift",
            ][..],
        ),
        (&mut constructor, &["group-natural-comparison"][..]),
    ] {
        check_standalone(fixture);
        for name in names {
            let (air, group, rows) = fixture
                .member_rows()
                .into_iter()
                .find(|(_, g, _)| &g.name == name)
                .unwrap();
            let group = group.clone();
            let values = fixture.rows(air);
            let (r, i, m) = rows
                .into_iter()
                .find_map(|(r, i)| {
                    group
                        .multiplicity_columns(i)
                        .into_iter()
                        .find(|&m| values[r][m] != F::ZERO)
                        .map(|m| (r, i, m))
                })
                .expect("consumed arithmetic provider");
            let mut two = values[r].clone();
            two[(i + 1) % group.members().len()] = F::ONE;
            assert!(fixture
                .failures(air, &group, &two)
                .contains(&Label::SelectorSum));
            fixture.set(air, r, &two);
            fixture.rejects_at(r);
            fixture.set(air, r, &values[r]);
            let mut padding = vec![F::ZERO; group.width()];
            padding[m] = F::ONE;
            assert_eq!(
                fixture.failures(air, &group, &padding),
                vec![Label::Multiplicity {
                    member: i,
                    column: m
                }]
            );
            fixture.set(air, values.len(), &padding);
            fixture.rejects_at(values.len());
            padding[m] = F::ZERO;
            fixture.set(air, values.len(), &padding);
        }
    }
}

#[test]
fn quotient_members_select_the_standalone_rule_on_real_rows() {
    use super::quotient::{EXPORTS, IND, PACKAGE};
    let mut seen = std::collections::BTreeSet::new();
    for (source, names) in [
        (PACKAGE, EXPORTS),
        (IND, &["quotIndMajor"][..]),
        (PACKAGE, &["funext"][..]),
        (PACKAGE, &["Quot.ind"][..]),
    ] {
        let fixture = Fixture::from_source(source, names);
        let (air, group, rows) = fixture
            .member_rows()
            .into_iter()
            .find(|(_, g, _)| g.name == "group-quotient")
            .unwrap();
        let values = fixture.rows(air);
        for (r, i) in rows {
            if !seen.insert(group.members()[i].name.clone()) {
                continue;
            }
            let member = group.member_values(i, &values[r]);
            for col in 1..member.len() {
                let mut changed = member.clone();
                changed[col] += F::ONE;
                let row = group.place(i, &changed);
                let grouped = fixture.failures(air, group, &row);
                assert_eq!(
                    grouped.is_empty(),
                    group.standalone_failures(i, &changed).is_empty()
                );
                assert!(grouped
                    .iter()
                    .all(|l| l.member_constraint().is_none_or(|active| active == i)));
            }
        }
    }
    assert_eq!(seen.len(), 10, "{seen:?}");
}

// Count individual entries per member before keygen deduplicates identical
// polynomials. This also detects deletion of an implied or duplicate assertion.
#[test]
fn quotient_member_constraint_and_interaction_inventory() {
    let circuit = KernelCircuit::new();
    let (air, group) = groups(&circuit)
        .find(|(_, g)| g.name == "group-quotient")
        .unwrap();
    let (_, vk) = circuit.keygen(&engine());
    let key = &vk.inner.per_air[air].symbolic_constraints;
    assert_eq!(key.constraints.constraint_idx.len(), 556);
    assert_eq!(key.interactions.len(), 317);
    let entries: Vec<_> = group
        .members()
        .iter()
        .map(|s| {
            let width = TraceWidth {
                preprocessed: None,
                cached_mains: vec![],
                common_main: s.width(),
            };
            (
                get_symbolic_builder::<F, _>(s, &width)
                    .constraints()
                    .constraints
                    .len(),
                s.bus_roles().count(),
            )
        })
        .collect();
    assert_eq!(
        entries,
        [
            (71, 30),
            (71, 30),
            (71, 30),
            (71, 30),
            (118, 77),
            (116, 76),
            (76, 11),
            (76, 11),
            (76, 11),
            (76, 11)
        ]
    );
}

#[test]
fn string_member_constraints_and_interactions_cover_real_rows() {
    let fixture = Fixture::from_source(super::string::SOURCE, super::string::EXPORTS);
    let (air, g, rows) = fixture
        .member_rows()
        .into_iter()
        .find(|(_, g, _)| g.name == "group-string")
        .unwrap();
    let seen: std::collections::BTreeSet<_> = rows.into_iter().map(|(_, member)| member).collect();
    assert_eq!(seen.len(), 6);
    check_standalone(&fixture);
    let entries: Vec<_> = g
        .members()
        .iter()
        .map(|s| {
            let w = TraceWidth {
                preprocessed: None,
                cached_mains: vec![],
                common_main: s.width(),
            };
            (
                get_symbolic_builder::<F, _>(s, &w)
                    .constraints()
                    .constraints
                    .len(),
                s.bus_roles().count(),
            )
        })
        .collect();
    assert_eq!(
        entries,
        [(45, 31), (80, 53), (38, 28), (52, 34), (81, 55), (109, 79)]
    );
    for (n, i, interactions, constraints) in [
        ("literal-hash", 6, 183, 216),
        ("literal-chunk", 8, 206, 252),
    ] {
        let (table, _) = fixture.circuit.locate(n).unwrap();
        let key = &fixture.vk.inner.per_air[table].symbolic_constraints;
        assert_eq!(key.constraints.constraint_idx.len(), constraints);
        assert_eq!(key.interactions.len(), interactions);
        assert_eq!(
            key.interactions
                .iter()
                .filter(|s| s.bus_index == Bus::StringScalar.index())
                .count(),
            i
        );
    }
    let key = &fixture.vk.inner.per_air[air].symbolic_constraints;
    assert_eq!(key.constraints.constraint_idx.len(), 139);
    assert_eq!(key.interactions.len(), 280);
}

mod quotient_string;
