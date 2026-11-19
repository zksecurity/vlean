//! Debug individual balances in the six production AIRs. For the external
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

const DOUBLE: BusIndex = 8;
const END: BusIndex = 5;
const PATH: BusIndex = 6;
const TREE: BusIndex = 7;
const HASH: BusIndex = 4;
const PV: BusIndex = 1;
pub(super) fn tables() -> Vec<AirRef<SC>> {
    let b = Buses {
        consistency: PvsAirConsistencyBus::new(0),
        pv: PublicValuesBus::new(PV),
        range: RangeCheckerBus::new(2),
        power: PowerCheckerBus::new(3),
        compress: Poseidon2CompressBus::new(HASH),
        end: PermutationCheckBus::new(END),
        path: PermutationCheckBus::new(PATH),
        tree: PermutationCheckBus::new(TREE),
        double: PermutationCheckBus::new(DOUBLE),
    };
    vec![
        Arc::new(StatementAir(b)),
        Arc::new(ImportAir(b)),
        Arc::new(PathAir(b)),
        Arc::new(LeafAir(b)),
        Arc::new(BranchAir(b)),
        Arc::new(DoubleAir(b)),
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
            &hash::node(&hash::empty(), &hash::leaf(&core)),
            &hash::empty(),
        );
        let imports = vec![
            Opening {
                core,
                path: levels.clone()
            };
            import_count
        ];
        let fixed_imports = hash::compress(&hash::compress(&ZERO, &core), &core);
        let (mut stmt, tables_ctx, req) = trace::traces(&Boundary {
            before: context,
            anchor: hash::leaf(&core),
            anchor_path: &levels,
            append: true,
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
    for i in 0..6 {
        f.check_row(i);
    }
    f.balances(None);
    assert!(f.prove_and_verify());
}
#[test]
fn wrong_before_root() {
    let mut f = Fixture::standard();
    f.traces[0].public_values[0] += F::ONE;
    f.bad_bus(END);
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
    for j in 3..6 {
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
fn inconsistent_child_interval() {
    let mut f = Fixture::standard();
    f.row::<LeafRow<F>>(3, 1).i += F::ONE;
    f.bad_bus(TREE);
}
#[test]
fn changed_kernel_pv() {
    let mut f = Fixture::standard();
    f.row::<Statement<F>>(0, 0).imports[3] += F::ONE;
    f.bad_bus(PV);
}
fn reject_root_as_core(root: Digest) {
    let h = header(tag::CORE, F::ZERO);
    let q = ZERO;
    let actual = hash::compress(&h, &q);
    assert_ne!(actual, root);
    let x = hash::leaf(&root);
    // Isolate L44. Both stock provisions evaluate real compressions. The
    // substituted core's leaf and its entire singleton Tree tuple match.
    let mut data = vec![F::ONE, F::ZERO];
    data.extend(q);
    data.extend(root);
    data.extend(x);
    let mut f = Fixture {
        airs: vec![tables()[3].clone()],
        traces: vec![AirProvingContext::simple(
            RowMajorMatrix::new(data, 26),
            vec![],
        )],
    };
    f.provider(
        TREE,
        18,
        F::ONE,
        vec![[&[F::ZERO, F::ONE][..], &root, &x].concat()],
    );
    f.provider(
        HASH,
        24,
        -F::ONE,
        vec![
            [h, q, actual].concat(),
            [header(tag::LEAF, F::ZERO), root, x].concat(),
        ],
    );
    f.check_row(0);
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
        let context = path
            .iter()
            .fold(hash::leaf(&core), |x, l| hash::node(&x, &l.sibling));
        let (stmt, t, req) = trace::traces(&Boundary {
            before: context,
            anchor: hash::leaf(&core),
            anchor_path: &path,
            append: false,
            imports: &[Opening {
                core,
                path: path.clone(),
            }],
            export_payloads: &[],
        })
        .unwrap();
        let mut f = Fixture {
            airs: tables(),
            traces: std::iter::once(stmt).chain(t).collect(),
        };
        f.external(req, hash::compress(&ZERO, &core), hash::export_empty());
        for i in 0..6 {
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
    f.row::<PathRow<F>>(2, 0).r = F::from_usize(257);
    f.check_row(2);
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

mod local;

pub(super) fn check_proof_count(link: &LinkProver, child: &Proof<SC>, boundary: &Boundary<'_>) {
    let tables = airs(&link.circuit);
    let stock = |proofs: &[Proof<SC>]| {
        verifier::generate_proving_ctx(proofs, ProofsType::Vm, true, link.kernel_pin(), false)
            .air_proving_ctx
    };
    let (stmt, _, _) = trace::traces(boundary).unwrap();
    let mut f = Fixture {
        airs: tables[..2].to_vec(),
        traces: vec![stock(std::slice::from_ref(child)), stmt],
    };
    let bus = link.circuit.sub.next_bus_idx();
    f.balances(Some(bus));
    // A locally valid two-child prefix supplies an unrequested index 1.
    f.traces[0] = stock(&[child.clone(), child.clone()]);
    f.check_row(0);
    rejected(
        || f.balances(Some(bus)),
        "LogUp multiset equality check failed",
    );
    // An all-padding verifier table violates the required first live row.
    f.traces[0].common_main.values.fill(F::ZERO);
    rejected(|| f.check_row(0), "VerifierPvsAir");
}
#[test]
fn each_import_has_one_path_to_before() {
    for duplicate in [false, true] {
        let mut f = Fixture::standard();
        let matrix = &mut f.traces[2].common_main;
        let w = matrix.width;
        if duplicate {
            matrix.values.extend_from_within(..3 * w);
            matrix.values.resize(16 * w, F::ZERO);
        } else {
            matrix.values[..3 * w].fill(F::ZERO);
        }
        f.check_row(2);
        f.bad_bus(PATH);
    }
}
#[test]
fn detached_terminal_has_no_start() {
    let mut f = Fixture::standard();
    let terminal = *f.row::<PathRow<F>>(2, 2);
    *f.row::<PathRow<F>>(2, 6) = terminal;
    f.check_row(2);
    f.bad_bus(PATH);
}
#[test]
fn opening_requires_the_core_in_the_import_fold() {
    let mut f = Fixture::standard();
    let row = f.row::<ImportRow<F>>(1, 0);
    row.leaf = hash::leaf(&hash::empty());
    f.check_row(1);
    // The leaf compression still takes the very same core column as the fold.
    f.bad_bus(HASH);
}
#[test]
fn wrapped_path_rank_and_anchor_depth_257_require_nonbytes() {
    for double in [false, true] {
        let mut f = Fixture::standard();
        if double {
            f.row::<DoubleRow<F>>(5, 0).r = F::from_u32(257);
        } else {
            f.row::<PathRow<F>>(2, 0).r = F::ZERO;
        }
        f.bad_bus(2);
    }
}
#[test]
fn anchor_folds_use_identical_siblings_and_directions() {
    for change_sibling in [true, false] {
        let mut f = Fixture::standard();
        let row = f.row::<DoubleRow<F>>(5, 0);
        let (left, right) = if change_sibling {
            (ZERO, row.b)
        } else {
            (row.b, row.sibling)
        };
        let mut h = header(tag::NODE, F::ZERO);
        let original = (row.m1, row.o1);
        row.m1 = hash::compress(&h, &left);
        row.o1 = hash::compress(&row.m1, &right);
        // Replace the two stock provisions by valid hash calls for the claimed
        // second fold. Its requests still read the shared direction and sibling.
        let calls = [(left, row.m1, original.0), (right, row.o1, original.1)];
        let m = &mut f.traces.last_mut().unwrap().common_main;
        for (right, out, old) in calls {
            let r = m
                .values
                .chunks_exact_mut(m.width)
                .find(|r| r[17..] == old)
                .unwrap();
            r[1..9].copy_from_slice(&h);
            r[9..17].copy_from_slice(&right);
            r[17..].copy_from_slice(&out);
            h = out;
        }
        f.check_row(5);
        f.bad_bus(HASH);
    }
}
#[test]
fn anchor_has_one_rank_for_both_running_digests() {
    let mut f = Fixture::standard();
    // Take fold B's endpoint one level early. Fold A and the shared countdown continue.
    let early = f.row::<DoubleRow<F>>(5, 0).b;
    f.row::<DoubleRow<F>>(5, 1).b = early;
    f.check_row(5);
    f.bad_bus(DOUBLE);
}
#[test]
fn swapped_roots_change_the_anchor_demand() {
    let mut f = Fixture::standard();
    f.traces[0].public_values.rotate_left(8);
    f.bad_bus(DOUBLE);
}
#[test]
fn false_append_result_rejects_on_compression() {
    let mut f = Fixture::standard();
    f.row::<Statement<F>>(0, 0).replacement = ZERO;
    f.check_row(0);
    f.bad_bus(HASH);
}
#[test]
fn self_import_and_both_orders_of_mutual_import_need_an_opening_at_empty() {
    let qs = payloads();
    let cores = qs.map(|q| hash::compress(&header(tag::CORE, F::ZERO), &q));
    for (import, export) in [(0, 0), (0, 1), (1, 0)] {
        let leaf = hash::leaf(&cores[import]);
        let (s, t, req) = trace::traces(&Boundary {
            before: leaf,
            anchor: leaf,
            anchor_path: &[],
            append: false,
            imports: &[Opening {
                core: cores[import],
                path: vec![],
            }],
            export_payloads: &qs[export..=export],
        })
        .unwrap();
        let mut f = Fixture {
            airs: tables(),
            traces: std::iter::once(s).chain(t).collect(),
        };
        f.external(req, hash::compress(&ZERO, &cores[import]), cores[export]);
        f.balances(None);
        // Change the before root, import end and anchor together. Closing from
        // E requires the terminal import leaf itself to equal E.
        let empty = hash::empty();
        f.traces[0].public_values[..8].copy_from_slice(&empty);
        f.row::<Statement<F>>(0, 0).anchor = empty;
        for j in 0..2 {
            f.row::<ImportRow<F>>(1, j).context = empty;
        }
        let anchor = f.row::<DoubleRow<F>>(5, 0);
        anchor.a = empty;
        anchor.before = empty;
        f.row::<PathRow<F>>(2, 0).context = empty;
        f.balances(None);
        f.bad_row(2);
    }
}
#[test]
fn old_alternate_children_do_not_open_the_fixed_node() {
    let e = hash::empty();
    // Fixed inverse image of permute(E || E) with its final limb incremented.
    let a = hash::from_u32s([
        1629995124, 1120604224, 705501914, 514223362, 639568149, 1050435869, 434738081, 205496909,
    ]);
    let b = hash::from_u32s([
        853955587, 1909980850, 754997894, 52534326, 1573947224, 1158638738, 1513305811, 54240979,
    ]);
    assert_ne!(a, e);
    assert_eq!(hash::compress(&e, &e), hash::compress(&a, &b));
    let root = hash::node(&e, &e);
    assert_eq!(
        hash::to_u32s(&root),
        [
            494513728, 1834522087, 602675367, 1214529440, 366941217, 839966697, 646489692,
            1572374452
        ]
    );
    let (p, req) = weakening_trace(
        &[(
            a,
            &[Level {
                sibling: b,
                current_on_right: false,
            }],
        )],
        hash::node(&a, &b),
    )
    .unwrap();
    let mut f = Fixture::standard();
    f.traces[2] = p;
    assert_eq!(req.compress.len(), 2);
    f.row::<PathRow<F>>(2, 0).context = root;
    f.row::<PathRow<F>>(2, 1).context = root;
    // The done row compares the actual sponge result with the fixed root.
    rejected(|| f.check_row(2), "PathAir");
}

#[test]
fn additional_export_does_not_match_k_root() {
    let mut qs = payloads().to_vec();
    qs.push(ZERO);
    Fixture::new(2, &qs, export_root()).bad_bus(TREE);
}
