//! Selector groups (DESIGN.md section 8.13): inventory bounds, recursion-verifier acceptance, and
//! trace-level mutations of group rows.

use std::{
    panic::{catch_unwind, AssertUnwindSafe},
    sync::Arc,
};

use openvm_stark_backend::{keygen::types::MultiStarkVerifyingKey, StarkEngine};
use p3_field::PrimeCharacteristicRing;
use vlean_spike::{interactions::Traces, kernel::circuit::proving_ctx, Engine, F, SC};

use super::{emit, engine, panic_message, INDUCTIVES};
use crate::{air::Group, KernelCircuit, Table};

/// The recursion verifier's limit on the AIRs of a child key (`VerifierSubCircuit`).
const RECURSION_AIR_LIMIT: usize = 256;
/// The kernel's own budget, leaving room for more rule AIRs below the limit.
const AIR_TARGET: usize = 200;

const GROUP_CONSTRAINT: &str = "constraints had nonzero value on air Group,";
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

#[test]
fn inventory_fits_the_recursion_verifier() {
    let circuit = KernelCircuit::new();
    let airs = circuit.airs().len();
    assert!(
        airs <= RECURSION_AIR_LIMIT,
        "{airs} kernel AIRs exceed the recursion verifier's limit"
    );
    assert!(airs <= AIR_TARGET, "{airs} kernel AIRs exceed the target");
    // The multiplicity filler maps the k-th interaction of a group's verifying key to the
    // member that owns it; that relies on the key keeping the evaluation order.
    let (_, vk) = circuit.keygen(&engine());
    for (air, group) in groups(&circuit) {
        let buses: Vec<u16> = vk.inner.per_air[air]
            .symbolic_constraints
            .interactions
            .iter()
            .map(|interaction| interaction.bus_index)
            .collect();
        assert_eq!(buses, group.buses(), "{}", group.name);
    }
}

#[test]
fn kernel_key_is_accepted_by_the_recursion_verifier() {
    let (_, vk) = KernelCircuit::new().keygen(&engine());
    assert!(vk.inner.per_air.len() <= RECURSION_AIR_LIMIT);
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

#[test]
fn groups_refuse_members_that_read_other_rows() {
    for (spec, reason) in [
        (crate::rule::admission_spans(), "not row-local"),
        (crate::boundary::imports_air(), "has public values"),
        (crate::store::level_air(), "not row-local"),
    ] {
        let name = spec.name.clone();
        let payload = catch_unwind(AssertUnwindSafe(|| Group::new("test", vec![spec])))
            .expect_err("a group accepted a member that is not row-local");
        let message = panic_message(&*payload);
        assert!(message.contains(reason), "{name}: {message}");
    }
}

/// An active group: its AIR index, the group, and each member row as (row, member).
type ActiveGroup<'a> = (usize, &'a Arc<Group>, Vec<(usize, usize)>);

struct Fixture {
    circuit: KernelCircuit,
    engine: Engine,
    vk: MultiStarkVerifyingKey<SC>,
    traces: Traces,
}

impl Fixture {
    fn new() -> Self {
        let circuit = KernelCircuit::new();
        let engine = engine();
        let (_, vk) = circuit.keygen(&engine);
        let cert = emit(INDUCTIVES, &["RightIndex.rec"]);
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        Self {
            circuit,
            engine,
            vk,
            traces,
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

    fn set(&mut self, air: usize, r: usize, row: &[F]) {
        let matrix = &mut self.traces[air].as_mut().unwrap().matrix;
        let width = matrix.width;
        if matrix.values.len() < (r + 1) * width {
            let height = (r + 1).next_power_of_two();
            matrix.values.resize(height * width, F::ZERO);
        }
        matrix.values[r * width..(r + 1) * width].copy_from_slice(row);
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
            assert_eq!(group.failures(row), Vec::<String>::new(), "{}", group.name);
        }
    }
    assert!(active > 0);
    // A group none of whose members has a row is absent from the proof.
    assert!(groups(&fixture.circuit).any(|(air, _)| fixture.traces[air].is_none()));
}

#[test]
fn a_group_row_cannot_select_two_members() {
    let mut fixture = Fixture::new();
    let (air, group, r, _, b) = fixture.two_members();
    let mut row = fixture.rows(air)[r].clone();
    row[b] = F::ONE;
    assert!(group.failures(&row).contains(&"selector sum".to_owned()));
    fixture.set(air, r, &row);
    let message = fixture.rejection();
    eprintln!("{}: {message}", group.name);
    assert!(message.contains(GROUP_CONSTRAINT), "{message}");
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
            let failures = group.failures(row);
            let member = format!("member constraint of {}", group.members()[a].name);
            !failures.is_empty() && failures.iter().all(|f| *f == member)
        })
        .expect("a member column that a member constraint reads");
    fixture.set(air, r, &row);
    let message = fixture.rejection();
    eprintln!("{}: {message}", group.name);
    assert!(message.contains(GROUP_CONSTRAINT), "{message}");
}

#[test]
fn a_consumed_fact_needs_its_selector() {
    let mut fixture = Fixture::new();
    let (air, group, r, i, m) = fixture.consumed_provider();
    let honest = fixture.rows(air)[r].clone();

    // Clearing the selector alone leaves a multiplicity off its member's rows.
    let mut row = honest.clone();
    row[i] = F::ZERO;
    let expected = format!("multiplicity {m} of {}", group.members()[i].name);
    assert!(group.failures(&row).contains(&expected));
    fixture.set(air, r, &row);
    let message = fixture.rejection();
    eprintln!("{}: {message}", group.name);
    assert!(message.contains(GROUP_CONSTRAINT), "{message}");

    // Clearing the multiplicities too satisfies every constraint, and the consumers of the
    // fact are left without a provider.
    for column in group.multiplicity_columns(i) {
        row[column] = F::ZERO;
    }
    assert_eq!(group.failures(&row), Vec::<String>::new());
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
        group.failures(&moved),
        vec![format!("multiplicity {m} of {}", group.members()[i].name)]
    );
    assert_eq!(group.failures(&kept), Vec::<String>::new());
    let height = fixture.rows(air).len();
    fixture.set(air, r, &kept);
    fixture.set(air, height, &moved);
    let message = fixture.rejection();
    eprintln!("{}: {message}", group.name);
    assert!(message.contains(GROUP_CONSTRAINT), "{message}");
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
    assert_eq!(sent(&row), 0);
    let member_b = format!("member constraint of {}", group.members()[b].name);
    assert!(!group.failures(&row).contains(&member_b));
    fixture.set(air, r, &row);
    // Refill multiplicities as an honest prover would; b's providers are not eligible here.
    let traces = &mut fixture.traces;
    let mut counts = vlean_spike::interactions::collect_lookups(&fixture.vk, traces);
    crate::witness::assign_multiplicities(&fixture.circuit, &fixture.vk, traces, &mut counts);
    let message = fixture.rejection();
    eprintln!("{}: {message}", group.name);
    assert!(
        message.contains(GROUP_CONSTRAINT) || message == LOGUP,
        "{message}"
    );
}
