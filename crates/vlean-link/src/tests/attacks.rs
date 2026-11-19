//! Debug individual balances in the five production AIRs. For the external
//! buses the fixture supplies fixed K PVs and independently evaluates each
//! requested compression. Each attack checks the particular AIR or bus.
use super::*;
use crate::trace::Requests;
use hash::{tag, ZERO};
use openvm_recursion_circuit::{
    bus::{Poseidon2CompressBus, PublicValuesBus},
    primitives::bus::{PowerCheckerBus, RangeCheckerBus},
};
use openvm_stark_backend::{
    air_builders::{
        debug::{check_constraints, check_logup},
        symbolic::get_symbolic_builder,
    },
    interaction::{BusIndex, InteractionBuilder},
    keygen::types::TraceWidth,
    prover::AirProvingContext,
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, BaseAir};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use std::{
    borrow::BorrowMut,
    panic::{catch_unwind, AssertUnwindSafe},
};

const END: BusIndex = 5;
const PATH: BusIndex = 6;
const TREE: BusIndex = 7;
const HASH: BusIndex = 4;
const PV: BusIndex = 1;
fn tables() -> Vec<AirRef<SC>> {
    let b = Buses {
        consistency: PvsAirConsistencyBus::new(0),
        pv: PublicValuesBus::new(PV),
        range: RangeCheckerBus::new(2),
        power: PowerCheckerBus::new(3),
        compress: Poseidon2CompressBus::new(HASH),
        end: PermutationCheckBus::new(END),
        path: PermutationCheckBus::new(PATH),
        tree: PermutationCheckBus::new(TREE),
    };
    vec![
        Arc::new(StatementAir(b)),
        Arc::new(ImportAir(b)),
        Arc::new(PathAir(b)),
        Arc::new(LeafAir(b)),
        Arc::new(BranchAir(b)),
    ]
}
type Ctx = AirProvingContext<PB>;

#[derive(Debug)]
struct Provider {
    width: usize,
    bus: BusIndex,
}
impl BaseAir<F> for Provider {
    fn width(&self) -> usize {
        self.width
    }
}
impl BaseAirWithPublicValues<F> for Provider {}
impl PartitionedBaseAir<F> for Provider {}
impl<AB: InteractionBuilder<F = F>> Air<AB> for Provider {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        b.push_interaction(self.bus, row[1..].iter().copied(), row[0], 1);
    }
}
struct Fixture {
    airs: Vec<AirRef<SC>>,
    traces: Vec<Ctx>,
}
impl Fixture {
    fn new(import_count: usize, qs: &[Digest], kernel_exports: Digest) -> Self {
        let core = hash::core(&ZERO, &ZERO, &ZERO);
        let levels = vec![
            Level {
                sibling: hash::empty(),
                current_on_right: true,
            },
            Level {
                sibling: hash::empty(),
                current_on_right: false,
            },
        ];
        let context = hash::node(
            &hash::node(&hash::empty(), &hash::leaf(&core, 0).unwrap()),
            &hash::empty(),
        );
        let imports = vec![
            Opening {
                core,
                stratum: 0,
                path: levels
            };
            import_count
        ];
        let fixed_imports = hash::compress(&hash::compress(&ZERO, &core), &core);
        let (mut stmt, tables_ctx, req) = trace::traces(&Boundary {
            context,
            stratum: 2,
            imports: &imports,
            export_payloads: qs,
        })
        .unwrap();
        // A malicious witness keeps the authenticated K limbs while changing the openings.
        let row: &mut Statement<F> = stmt.common_main.values.as_mut_slice().borrow_mut();
        row.imports = fixed_imports;
        row.exports = kernel_exports;
        let mut f = Self {
            airs: tables(),
            traces: std::iter::once(stmt).chain(tables_ctx).collect(),
        };
        f.external(req, fixed_imports, kernel_exports);
        f
    }
    fn standard() -> Self {
        Self::new(2, &payloads(), export_root())
    }
    fn external(&mut self, req: Requests, i: Digest, x: Digest) {
        let mut pv = vec![];
        for (id, d) in [
            (vlean_circuit::IMPORTS_AIR, i),
            (vlean_circuit::EXPORTS_AIR, x),
        ] {
            for (j, value) in d.into_iter().enumerate() {
                pv.push(vec![F::ZERO, F::from_usize(id), F::from_usize(j), value]);
            }
        }
        self.provider(PV, 4, F::ONE, pv);
        self.provider(0, 3, -F::ONE, vec![vec![F::ZERO; 3]]);
        self.provider(
            2,
            2,
            -F::ONE,
            req.bytes
                .into_iter()
                .map(|x| {
                    assert!(x < 256);
                    vec![F::from_usize(x), F::from_u32(8)]
                })
                .collect(),
        );
        self.provider(
            3,
            2,
            -F::ONE,
            req.powers
                .into_iter()
                .map(|e| vec![F::from_usize(e), F::from_usize(1 << e)])
                .collect(),
        );
        self.provider(
            HASH,
            24,
            -F::ONE,
            req.compress
                .into_iter()
                .map(|input| {
                    input
                        .into_iter()
                        .chain(hash::permute(input)[..8].iter().copied())
                        .collect()
                })
                .collect(),
        );
    }
    fn provider(&mut self, bus: BusIndex, fields: usize, sign: F, messages: Vec<Vec<F>>) {
        let width = fields + 1;
        let height = messages.len().next_power_of_two();
        let mut data = vec![];
        for m in messages {
            assert_eq!(m.len(), fields);
            data.push(sign);
            data.extend(m);
        }
        data.resize(height * width, F::ZERO);
        self.airs.push(Arc::new(Provider { width, bus }));
        self.traces.push(AirProvingContext::simple(
            RowMajorMatrix::new(data, width),
            vec![],
        ));
    }
    fn row<T>(&mut self, t: usize, r: usize) -> &mut T
    where
        [F]: BorrowMut<T>,
    {
        let m = &mut self.traces[t].common_main;
        m.values[r * m.width..(r + 1) * m.width].borrow_mut()
    }
    fn check_row(&self, i: usize) {
        let t = &self.traces[i];
        check_constraints::<_, SC>(
            &*self.airs[i],
            &self.airs[i].name(),
            &None,
            &[t.common_main.as_view()],
            &t.public_values,
        );
    }
    fn balances(&self, bus: Option<BusIndex>) {
        let names = self.airs.iter().map(|a| a.name()).collect::<Vec<_>>();
        let sym = self
            .airs
            .iter()
            .map(|a| {
                let b = get_symbolic_builder(
                    &**a,
                    &TraceWidth {
                        preprocessed: None,
                        cached_mains: vec![],
                        common_main: BaseAir::<F>::width(&**a),
                    },
                );
                b.all_interactions()
                    .iter()
                    .filter(|x| bus.is_none_or(|i| x.bus_index == i))
                    .cloned()
                    .collect()
            })
            .collect::<Vec<_>>();
        let main = self
            .traces
            .iter()
            .map(|t| vec![t.common_main.as_view()])
            .collect::<Vec<_>>();
        let pv = self
            .traces
            .iter()
            .map(|t| t.public_values.clone())
            .collect::<Vec<_>>();
        check_logup(&names, &sym, &vec![None; main.len()], &main, &pv);
    }
    fn prove_and_verify(self) -> bool {
        let engine = Engine::new(openvm_stark_backend::test_utils::default_test_params_small());
        let (pk, vk) = engine.keygen(&self.airs);
        let device = engine.device().transport_pk_to_device(&pk);
        let ctx = ProvingContext::new(self.traces.into_iter().enumerate().collect());
        engine
            .prove(&device, ctx)
            .is_ok_and(|proof| engine.verify(&vk, &proof).is_ok())
    }
    fn bad_bus(self, bus: BusIndex) {
        rejected(
            || self.balances(Some(bus)),
            "LogUp multiset equality check failed",
        );
        assert!(!self.prove_and_verify());
    }
    fn bad_row(self, i: usize) {
        rejected(|| self.check_row(i), &self.airs[i].name());
        assert!(!self.prove_and_verify());
    }
}
fn rejected(f: impl FnOnce(), expected: &str) {
    let err = catch_unwind(AssertUnwindSafe(f)).expect_err("attack passed");
    let msg = err
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| err.downcast_ref::<&str>().copied())
        .unwrap();
    assert!(msg.contains(expected), "{msg}");
}
fn payloads() -> [Digest; 3] {
    [ZERO, [F::ONE; 8], [F::TWO; 8]]
}
fn export_root() -> Digest {
    hash::export_tree(&payloads().map(|q| hash::compress(&header(tag::CORE, F::ZERO), &q)))
}
#[test]
fn honest_balances() {
    let f = Fixture::standard();
    for i in 0..5 {
        f.check_row(i);
    }
    f.balances(None);
    assert!(f.prove_and_verify());
}
fn reject_stratum(t: F) {
    let mut f = Fixture::standard();
    let row = f.row::<ImportRow<F>>(1, 0);
    row.t[0] = t;
    row.gap[0] = row.s - t - F::ONE;
    // Keep the field equation true. The attempted negative gap has no
    // integer byte opening, even with the provider counts adjusted.
    let range = &mut f.traces[7].common_main;
    let old_t = range
        .values
        .chunks_exact_mut(range.width)
        .find(|r| r[1] == F::ZERO)
        .unwrap();
    old_t[1] = t;
    let old_gap = range
        .values
        .chunks_exact_mut(range.width)
        .find(|r| r[1] == F::ONE)
        .unwrap();
    old_gap[0] = F::ZERO;
    f.check_row(1);
    f.bad_bus(2);
}
#[test]
fn same_stratum() {
    reject_stratum(F::TWO);
}
#[test]
fn later_stratum() {
    reject_stratum(F::from_u32(3));
}

#[test]
fn wrong_context() {
    let mut f = Fixture::standard();
    let last = f.row::<PathRow<F>>(2, 1);
    let old_inner = last.inner;
    let old_sibling = last.sibling;
    let current = last.current;
    last.sibling = ZERO;
    last.inner = hash::compress(&current, &ZERO);
    let inner = last.inner;
    let node = header(tag::NODE, F::ZERO);
    last.out = hash::compress(&node, &inner);
    let context = last.out;
    last.context = context;
    f.row::<PathRow<F>>(2, 0).context = context;
    // Change the two Poseidon2 provisions as well. The self-consistent path
    // now opens to a different root from the one demanded by the import.
    let hashes = &mut f.traces.last_mut().unwrap().common_main;
    for (x, old_y, y, out) in [
        (current, old_sibling, ZERO, inner),
        (node, old_inner, inner, context),
    ] {
        let row = hashes
            .values
            .chunks_exact_mut(hashes.width)
            .find(|r| r[1..9] == x && r[9..17] == old_y)
            .unwrap();
        row[9..17].copy_from_slice(&y);
        row[17..].copy_from_slice(&out);
    }
    f.check_row(2);
    f.balances(Some(HASH));
    f.bad_bus(PATH);
}
#[test]
fn path_one_level_short() {
    let mut f = Fixture::standard();
    f.row::<ImportRow<F>>(1, 0).d = F::ONE;
    f.bad_bus(PATH);
}
#[test]
fn path_one_level_long() {
    let mut f = Fixture::standard();
    f.row::<ImportRow<F>>(1, 0).d = F::from_u32(3);
    f.bad_bus(PATH);
}
#[test]
fn reused_path() {
    let mut f = Fixture::standard();
    for j in 2..4 {
        f.row::<PathRow<F>>(2, j).i = F::ZERO;
    }
    f.bad_bus(PATH);
}
#[test]
fn missing_opening() {
    Fixture::new(1, &payloads(), export_root()).bad_bus(END);
}
#[test]
fn extra_opening() {
    Fixture::new(3, &payloads(), export_root()).bad_bus(END);
}
#[test]
fn dropped_export() {
    Fixture::new(2, &payloads()[..2], export_root()).bad_bus(TREE);
}
#[test]
fn duplicated_export() {
    let mut q = payloads();
    q[2] = q[1];
    Fixture::new(2, &q, export_root()).bad_bus(TREE);
}
#[test]
fn reordered_exports() {
    let mut q = payloads();
    q.swap(0, 1);
    Fixture::new(2, &q, export_root()).bad_bus(TREE);
}
#[test]
fn wrong_export_stratum() {
    let mut f = Fixture::standard();
    f.row::<LeafRow<F>>(3, 1).s += F::ONE;
    f.bad_bus(TREE);
}
#[test]
fn changed_kernel_pv() {
    let mut f = Fixture::standard();
    f.row::<Statement<F>>(0, 0).imports[3] += F::ONE;
    f.bad_bus(PV);
}
fn reject_root_as_core(root: Digest) {
    let mut f = Fixture::new(2, &[ZERO], root);
    let leaf = f.row::<LeafRow<F>>(3, 0);
    leaf.k = root;
    leaf.subject = hash::leaf(&root, 2).unwrap();
    let sub = leaf.subject;
    f.traces[0].public_values[..8].copy_from_slice(&sub);
    // Supply the correct tagged subject hash on the substituted core. This
    // isolates the failed outer CORE lookup even though the tree itself balances.
    let h = header(tag::LEAF, F::TWO);
    let hashes = &mut f.traces.last_mut().unwrap().common_main;
    let row = hashes
        .values
        .chunks_exact_mut(hashes.width)
        .find(|r| r[1..9] == h)
        .unwrap();
    row[9..17].copy_from_slice(&root);
    row[17..].copy_from_slice(&sub);
    for i in 0..5 {
        f.check_row(i);
    }
    f.balances(Some(TREE));
    f.bad_bus(HASH);
}
#[test]
fn singleton_substitution() {
    reject_root_as_core(export_root());
}
#[test]
fn empty_root_as_singleton() {
    reject_root_as_core(hash::export_empty());
}

#[test]
fn zero_and_maximum_length_paths() {
    let core = hash::core(&ZERO, &ZERO, &ZERO);
    for d in [0, 256] {
        let path = vec![
            Level {
                sibling: hash::empty(),
                current_on_right: false
            };
            d
        ];
        let context = path.iter().fold(hash::leaf(&core, 0).unwrap(), |x, l| {
            hash::node(&x, &l.sibling)
        });
        let (stmt, t, req) = trace::traces(&Boundary {
            context,
            stratum: 1,
            imports: &[Opening {
                core,
                stratum: 0,
                path,
            }],
            export_payloads: &[],
        })
        .unwrap();
        let mut f = Fixture {
            airs: tables(),
            traces: std::iter::once(stmt).chain(t).collect(),
        };
        f.external(req, hash::compress(&ZERO, &core), hash::export_empty());
        for i in 0..5 {
            f.check_row(i);
        }
        f.balances(None);
    }
}
#[test]
fn live_padding_interaction() {
    let mut f = Fixture::standard();
    f.row::<LeafRow<F>>(3, 3).v = F::ONE;
    f.bad_bus(TREE);
}

/// Isolate the stock VerifierPvsAir receive from the child-key pre-hash bus.
/// Both candidate pre-hashes come from key generation for the real K circuit.
#[test]
fn different_kernel_key() {
    use openvm_recursion_circuit::bus::{CachedCommitBus, PreHashBus};
    let kernel = vlean_circuit::KernelCircuit::new();
    let prehash = |height| {
        let engine = Engine::new(app_params_with_100_bits_security(height));
        kernel.keygen(&engine).1.pre_hash
    };
    let trusted = prehash(24);
    let other = prehash(23);
    assert_ne!(trusted, other);
    let verifier = verifier::VerifierPvsAir {
        public_values_bus: PublicValuesBus::new(1),
        cached_commit_bus: CachedCommitBus::new(2),
        pre_hash_bus: PreHashBus::new(3),
        range_bus: RangeCheckerBus::new(4),
        pvs_air_consistency_bus: PvsAirConsistencyBus::new(5),
        deferral_config: verifier::VerifierDeferralConfig::Disabled,
        verifier_type: VerifierCircuitType::Leaf,
    };
    let mut meta = vec![F::ZERO; 66];
    meta[9..17].copy_from_slice(&trusted);
    let mut row = vec![F::ZERO; 71];
    row[1] = F::ONE;
    let ctx = AirProvingContext::simple(RowMajorMatrix::new(row, 71), meta);
    let mut f = Fixture {
        airs: vec![Arc::new(verifier)],
        traces: vec![ctx],
    };
    f.provider(
        3,
        9,
        F::ONE,
        vec![std::iter::once(F::ZERO).chain(trusted).collect()],
    );
    f.check_row(0);
    f.balances(Some(3));
    f.traces[1].common_main.values[2..].copy_from_slice(&other);
    rejected(
        || f.balances(Some(3)),
        "LogUp multiset equality check failed",
    );
}

#[test]
fn path_length_257() {
    let mut f = Fixture::standard();
    f.row::<ImportRow<F>>(1, 0).d = F::from_usize(257);
    f.check_row(1);
    f.bad_bus(2);
}
#[test]
fn wrong_direction() {
    let mut f = Fixture::standard();
    f.row::<PathRow<F>>(2, 0).dir = F::ZERO;
    f.check_row(2);
    f.bad_bus(HASH);
}
#[test]
fn noncanonical_split() {
    let mut f = Fixture::standard();
    // Root has length three: m=1 would leave a longer right subtree.
    let a = f.row::<BranchRow<F>>(4, 1);
    a.e = F::ZERO;
    a.m = F::ONE;
    a.gap[0] = F::ONE;
    a.slack[0] = -F::ONE;
    f.check_row(4);
    f.bad_bus(2);
}
#[test]
fn oversized_split_exponent() {
    let mut f = Fixture::standard();
    f.row::<BranchRow<F>>(4, 1).e = F::from_usize(24);
    f.check_row(4);
    f.bad_bus(2);
}
#[test]
fn empty_flag_on_nonempty_tree() {
    let mut f = Fixture::standard();
    f.row::<Statement<F>>(0, 0).b = F::ZERO;
    f.bad_row(0);
}
#[test]
fn second_end_after_fold() {
    let mut f = Fixture::standard();
    f.row::<ImportRow<F>>(1, 3).end = F::ONE;
    f.bad_row(1);
}

// Check local AIR equalities without consulting the other tables. A stale hash
// or a second unbalanced bus cannot account for a rejection here.
#[test]
fn last_path_output_matches_context() {
    let mut f = Fixture::standard();
    f.check_row(2);
    for limb in 0..8 {
        f.row::<PathRow<F>>(2, 1).out[limb] += F::ONE;
        rejected(|| f.check_row(2), "PathAir");
        f.row::<PathRow<F>>(2, 1).out[limb] -= F::ONE;
    }
}

#[test]
fn first_import_accumulator_is_zero() {
    let mut f = Fixture::standard();
    f.check_row(1);
    for limb in 0..8 {
        f.row::<ImportRow<F>>(1, 0).acc[limb] = F::ONE;
        rejected(|| f.check_row(1), "ImportAir");
        f.row::<ImportRow<F>>(1, 0).acc[limb] = F::ZERO;
    }
}

fn short_import() -> Fixture {
    let core = hash::core(&ZERO, &ZERO, &ZERO);
    let (statement, traces, _) = trace::traces(&Boundary {
        stratum: 3,
        context: hash::leaf(&core, 2).unwrap(),
        imports: &[Opening {
            core,
            stratum: 2,
            path: vec![],
        }],
        export_payloads: &[],
    })
    .unwrap();
    Fixture {
        airs: tables(),
        traces: std::iter::once(statement).chain(traces).collect(),
    }
}

#[test]
fn depth_zero_leaf_matches_context() {
    let mut f = short_import();
    f.check_row(1);
    for limb in 0..8 {
        f.row::<ImportRow<F>>(1, 0).leaf[limb] += F::ONE;
        rejected(|| f.check_row(1), "ImportAir");
        f.row::<ImportRow<F>>(1, 0).leaf[limb] -= F::ONE;
    }
}

#[test]
fn empty_subject_is_tagged_empty() {
    let mut f = short_import();
    f.check_row(0);
    for limb in 0..8 {
        f.traces[0].public_values[limb] += F::ONE;
        rejected(|| f.check_row(0), "StatementAir");
        f.traces[0].public_values[limb] -= F::ONE;
    }
}

// Read byte requests from the AIR itself. Provider rows are irrelevant to
// whether this table actually requests an eight-bit check on the changed value.
fn byte_requests(f: &Fixture, table: usize, value: F) -> Vec<(usize, F)> {
    use openvm_stark_backend::interaction::debug::{
        generate_logical_interactions, LogicalInteractions,
    };
    let trace = &f.traces[table];
    let builder = get_symbolic_builder(
        &*f.airs[table],
        &TraceWidth {
            common_main: trace.common_main.width,
            cached_mains: vec![],
            preprocessed: None,
        },
    );
    let mut messages = LogicalInteractions::default();
    generate_logical_interactions(
        table,
        builder.all_interactions(),
        &None,
        &[trace.common_main.as_view()],
        &trace.public_values,
        &mut messages,
    );
    messages
        .at_bus
        .get(&2)
        .and_then(|bytes| bytes.get(&vec![value, F::from_u32(8)]))
        .cloned()
        .unwrap_or_default()
}

#[test]
fn import_gap_requests_byte_check() {
    let mut f = short_import();
    let row = f.row::<ImportRow<F>>(1, 0);
    row.s = F::TWO;
    row.gap[0] = -F::ONE;
    f.row::<ImportRow<F>>(1, 1).s = F::TWO;
    f.check_row(1);
    assert_eq!(byte_requests(&f, 1, -F::ONE), [(1, F::ONE)]);
}

#[test]
fn branch_slack_requests_byte_checks() {
    let mut f = Fixture::standard();
    for limb in 0..3 {
        let original = f.row::<BranchRow<F>>(4, 1).slack[limb];
        f.row::<BranchRow<F>>(4, 1).slack[limb] = -F::ONE;
        assert_eq!(byte_requests(&f, 4, -F::ONE), [(4, F::ONE)]);
        f.row::<BranchRow<F>>(4, 1).slack[limb] = original;
    }
}

#[test]
fn continuing_rank_requests_byte_check() {
    let mut f = Fixture::standard();
    f.row::<PathRow<F>>(2, 0).r = F::ONE;
    f.check_row(2);
    assert_eq!(byte_requests(&f, 2, -F::ONE), [(2, F::ONE)]);
}

#[test]
fn last_rank_is_one() {
    let mut f = Fixture::standard();
    f.check_row(2);
    f.row::<PathRow<F>>(2, 1).r = F::TWO;
    rejected(|| f.check_row(2), "PathAir");
}

#[test]
fn leaf_flag_is_boolean() {
    let mut f = Fixture::standard();
    f.check_row(3);
    f.row::<LeafRow<F>>(3, 0).v = F::TWO;
    rejected(|| f.check_row(3), "LeafAir");
}

#[test]
fn link_air_inventory() {
    // Section 10.5, in table order. Slot counts include each digest limb on
    // the indexed PV bus and each individual byte on the range bus.
    let expected = [
        (23, [1, 16, 6, 0, 0, 1, 0, 1]),
        (43, [0, 0, 7, 0, 2, 1, 1, 0]),
        (13, [0, 0, 1, 0, 2, 0, 2, 0]),
        (1, [0, 0, 0, 0, 2, 0, 0, 1]),
        (3, [0, 0, 10, 1, 4, 0, 0, 3]),
    ];
    for (air, (equalities, slots)) in tables().into_iter().zip(expected) {
        let symbolic = get_symbolic_builder(
            &*air,
            &TraceWidth {
                common_main: BaseAir::<F>::width(&*air),
                cached_mains: vec![],
                preprocessed: None,
            },
        )
        .constraints();
        assert_eq!(symbolic.constraints.len(), equalities, "{}", air.name());
        let mut counts = [0; 8];
        for slot in symbolic.interactions {
            counts[usize::from(slot.bus_index)] += 1;
        }
        assert_eq!(counts, slots, "{}", air.name());
    }
}
