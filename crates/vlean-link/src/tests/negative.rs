//! Debug individual balances in the six production AIRs. For the external
//! buses the fixture supplies fixed K PVs and independently evaluates each
//! requested compression. Each negative test checks the particular AIR or bus.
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
    weight: u32,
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
        b.push_interaction(self.bus, row[1..].iter().copied(), row[0], self.weight);
    }
}
struct Fixture {
    airs: Vec<AirRef<SC>>,
    traces: Vec<Ctx>,
}
impl Fixture {
    fn new(import_count: usize, qs: &[[Digest; 3]], kernel_exports: Digest) -> Self {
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
        let fixed_imports = hash::import_fold(&[core, core]).unwrap();
        let (mut stmt, tables_ctx, req) = trace::traces(&Boundary {
            before: context,
            anchor: hash::leaf(&core),
            anchor_path: &levels,
            append: true,
            imports: &imports,
            export_payloads: qs,
        })
        .unwrap();
        // An invalid witness keeps the authenticated K limbs while changing the openings.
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
    fn external(&mut self, _req: Requests, i: Digest, x: Digest) {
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
        self.refresh_lookup_tables();
    }
    // Populate multiplicities from the current witness, including after a test
    // changes it. A legal request can move to any other legal table row.
    fn refresh_lookup_tables(&mut self) {
        self.airs.truncate(8);
        self.traces.truncate(8);
        self.add_lookup_tables(6);
    }
    fn add_lookup_tables(&mut self, custom: usize) {
        use openvm_recursion_circuit::primitives::{pow::PowerCheckerAir, range::RangeCheckerAir};
        use p3_field::PrimeField32;
        let mut bytes = (0..256)
            .flat_map(|v| [F::from_usize(v), F::ZERO])
            .collect::<Vec<_>>();
        let mut powers = (0..32)
            .flat_map(|e| [F::from_usize(e), F::TWO.exp_u64(e as u64), F::ZERO, F::ZERO])
            .collect::<Vec<_>>();
        let mut hashes = std::collections::BTreeMap::new();
        for table in 0..custom {
            for row in 0..self.traces[table].common_main.height() {
                for (bus, messages) in local::row_messages(self, table, row).at_bus {
                    if !matches!(bus, 2 | 3 | HASH) {
                        continue;
                    }
                    for (msg, entries) in messages {
                        let count: F = entries.into_iter().map(|(_, count)| count).sum();
                        let index = msg[0].as_canonical_u32() as usize;
                        match bus {
                            2 if index < 256 && msg[1] == F::from_u8(8) => {
                                bytes[2 * index + 1] += count
                            }
                            2 if index < 32 && msg[1] == F::from_u8(5) => {
                                powers[4 * index + 3] += count
                            }
                            3 if index < 32 && msg[1] == powers[4 * index + 1] => {
                                powers[4 * index + 2] += count
                            }
                            HASH => {
                                let input: [F; 16] = msg[..16].try_into().unwrap();
                                *hashes.entry(input).or_insert(F::ZERO) += count;
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        let range = RangeCheckerBus::new(2);
        self.airs
            .push(Arc::new(RangeCheckerAir::<8> { bus: range }));
        self.traces
            .push(Ctx::simple_no_pis(RowMajorMatrix::new(bytes, 2)));
        self.airs.push(Arc::new(PowerCheckerAir::<2, 32> {
            pow_bus: PowerCheckerBus::new(3),
            range_bus: range,
        }));
        self.traces
            .push(Ctx::simple_no_pis(RowMajorMatrix::new(powers, 4)));
        let mut data = vec![];
        for (input, count) in hashes {
            data.push(-count);
            data.extend(input);
            data.extend(&hash::permute(input)[..8]);
        }
        let width = 25;
        data.resize((data.len() / width).next_power_of_two() * width, F::ZERO);
        self.airs.push(Arc::new(Provider {
            width,
            bus: HASH,
            weight: 0,
        }));
        self.traces
            .push(Ctx::simple_no_pis(RowMajorMatrix::new(data, width)));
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
        self.airs.push(Arc::new(Provider {
            width,
            bus,
            weight: u32::from(bus != HASH && bus != 0),
        }));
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
    // Check this local operation under the stated incoming and outgoing
    // private tuples. Include the complete byte, power and Poseidon2 domains.
    // Neighbouring intervals or path ranks are outside this unit fixture.
    fn bad_lookup_row(&self, id: usize, row: usize, bus: BusIndex) {
        let m = &self.traces[id].common_main;
        let data = m.values[row * m.width..(row + 1) * m.width].to_vec();
        let mut local = Fixture {
            airs: vec![self.airs[id].clone()],
            traces: vec![Ctx::simple(
                RowMajorMatrix::new(data, m.width),
                self.traces[id].public_values.clone(),
            )],
        };
        let boundary = local::row_messages(&local, 0, 0);
        for (b, messages) in boundary.at_bus {
            if !matches!(b, 2 | 3 | HASH) {
                for (fields, counts) in messages {
                    for (_, count) in counts {
                        local.provider(b, fields.len(), -count, vec![fields.clone()]);
                    }
                }
            }
        }
        local.add_lookup_tables(1);
        local.check_row(0);
        for other in [0, PV, 2, 3, HASH, END, PATH, TREE, DOUBLE] {
            if other != bus {
                local.balances(Some(other));
            }
        }
        rejected(
            || local.balances(Some(bus)),
            "LogUp multiset equality check failed",
        );
        assert!(!local.prove_and_verify());
    }
    fn finish_second_anchor_level(&mut self, b: Digest) {
        let row = self.row::<DoubleRow<F>>(5, 1);
        row.b = b;
        assert_eq!(row.dir, F::ZERO);
        row.m1 = hash::compress(&header(tag::NODE, F::ZERO), &b);
        row.o1 = hash::compress(&row.m1, &row.sibling);
        let after = row.o1;
        self.row::<DoubleRow<F>>(5, 2).b = after;
        for i in 0..3 {
            self.row::<DoubleRow<F>>(5, i).after = after;
        }
        self.traces[0].public_values[8..].copy_from_slice(&after);
    }
    fn bad_bus(mut self, bus: BusIndex) {
        if self.airs.len() == 11 {
            self.refresh_lookup_tables();
            for i in 0..6 {
                self.check_row(i);
            }
            for other in [0, PV, 2, 3, HASH, END, PATH, TREE, DOUBLE] {
                if other != bus {
                    self.balances(Some(other));
                }
            }
        }
        rejected(
            || self.balances(Some(bus)),
            "LogUp multiset equality check failed",
        );
        assert!(!self.prove_and_verify());
    }
    fn bad_row(self, i: usize) {
        for id in 0..self.airs.len() {
            if id != i {
                self.check_row(id);
            }
        }
        self.balances(None);
        rejected(|| self.check_row(i), &self.airs[i].name());
        assert!(!self.prove_and_verify());
    }
}
fn rejected(f: impl FnOnce(), expected: &str) {
    let err = catch_unwind(AssertUnwindSafe(f)).expect_err("invalid witness passed");
    let msg = err
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| err.downcast_ref::<&str>().copied())
        .unwrap();
    assert!(msg.contains(expected), "{msg}");
}
fn payloads() -> [[Digest; 3]; 3] {
    [ZERO, [F::ONE; 8], [F::TWO; 8]].map(|address| [address, ZERO, ZERO])
}
fn export_root() -> Digest {
    hash::export_tree(
        &payloads().map(|[address, info, axioms]| hash::core(&address, &info, &axioms)),
    )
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
    let row = f.row::<Statement<F>>(0, 0);
    row.depth = F::ZERO;
    row.anchor = ZERO;
    row.inner = hash::compress(&header(tag::NODE, F::ZERO), &row.anchor);
    row.replacement = hash::compress(&row.inner, &row.subtree);
    let (path, before, after) =
        double_path_trace(row.anchor, row.replacement, &[], &mut Requests::default()).unwrap();
    f.traces[5] = path;
    f.traces[0].public_values = [before, after].concat();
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
fn missing_fold_occurrence() {
    Fixture::new(1, &payloads(), export_root()).bad_bus(END);
}
#[test]
fn extra_fold_occurrence() {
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
    // Change the fixed sender for import limb 3 only.
    f.traces[6].common_main.values[3 * 5 + 4] += F::ONE;
    f.bad_bus(PV);
}
#[test]
fn header_last_core_does_not_open_at_a_leaf() {
    let payload = hash::compress(&hash::compress(&ZERO, &ZERO), &ZERO);
    let legacy = hash::compress(&header(tag::CORE, F::ZERO), &payload);
    reject_root_as_core(legacy);
}

#[test]
fn core_leaf_binds_info_and_axioms_in_order() {
    let mut payloads = payloads();
    payloads[0][1] = [F::ONE; 8];
    let root = hash::export_tree(&payloads.map(|[a, i, x]| hash::core(&a, &i, &x)));
    let mut f = Fixture::new(2, &payloads, root);
    let row = f.row::<LeafRow<F>>(3, 0);
    std::mem::swap(&mut row.info, &mut row.axioms);
    f.bad_lookup_row(3, 0, HASH);
}

#[test]
fn header_last_export_branch_fails_the_compression_lookup() {
    let mut f = Fixture::standard();
    let row = f.row::<BranchRow<F>>(4, 0);
    row.ki = hash::compress(&row.kl, &row.kr);
    row.k = hash::compress(&header(tag::EXPORT_NODE, F::ZERO), &row.ki);
    f.bad_lookup_row(4, 0, HASH);
}

fn reject_root_as_core(root: Digest) {
    let h = header(tag::CORE, F::ZERO);
    let q = ZERO;
    let first = hash::compress(&h, &q);
    let second = hash::compress(&first, &q);
    let actual = hash::compress(&second, &q);
    assert_ne!(actual, root);
    let x = hash::leaf(&root);
    // Isolate L44. Both stock provisions evaluate real compressions. The
    // substituted core's leaf and its entire singleton Tree tuple match.
    let mut data = vec![F::ONE, F::ZERO];
    data.extend([q, q, q, first, second].concat());
    data.extend(root);
    data.extend(x);
    let mut f = Fixture {
        airs: vec![tables()[3].clone()],
        traces: vec![AirProvingContext::simple(
            RowMajorMatrix::new(data, LeafRow::<u8>::width()),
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
            [h, q, first].concat(),
            [first, q, second].concat(),
            [second, q, actual].concat(),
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
        f.external(
            req,
            hash::import_fold(&[core]).unwrap(),
            hash::export_empty(),
        );
        for i in 0..6 {
            f.check_row(i);
        }
        f.balances(None);
    }
}
#[test]
fn live_padding_interaction() {
    let mut f = Fixture::standard();
    let leaf = *f.row::<LeafRow<F>>(3, 0);
    *f.row::<LeafRow<F>>(3, 3) = leaf;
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
    f.bad_lookup_row(2, 0, 2);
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
    f.bad_lookup_row(4, 1, 2);
}
#[test]
fn oversized_split_exponent() {
    let mut f = Fixture::standard();
    let row = f.row::<BranchRow<F>>(4, 1);
    row.e = F::from_usize(24);
    row.m = F::from_usize(1 << 24);
    row.n = [F::ONE, F::ZERO, F::from_usize(256)];
    row.gap = [F::ZERO; 3];
    row.slack = [F::from_u8(255); 3];
    f.bad_lookup_row(4, 1, 2);
}
#[test]
fn empty_flag_on_nonempty_tree() {
    let mut f = Fixture::standard();
    f.row::<Statement<F>>(0, 0).b = F::ZERO;
    // Remove the paired tree consistently with the empty flag. The statement
    // must still bind the nonempty K export root and its count.
    for id in [3, 4] {
        f.traces[id].common_main.values.fill(F::ZERO);
    }
    f.refresh_lookup_tables();
    f.bad_row(0);
}
#[test]
fn second_end_after_fold() {
    let mut f = Fixture::standard();
    f.row::<ImportRow<F>>(1, 3).end = F::ONE;
    // Even given an external demand for the extra end tuple, the physical
    // stream cannot restart after its first end.
    f.provider(END, 16, F::ONE, vec![vec![F::ZERO; 16]]);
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
    let context = row.context;
    row.leaf = context;
    row.d = F::ZERO;
    let paths = &mut f.traces[2].common_main;
    paths.values[..3 * paths.width].fill(F::ZERO);
    let done = f.row::<PathRow<F>>(2, 0);
    done.done = F::ONE;
    done.context = context;
    done.current = context;
    // The opening is valid at rank zero. Only the core-to-leaf hash disagrees.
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
        f.bad_lookup_row(if double { 5 } else { 2 }, 0, 2);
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
        let h = header(tag::NODE, F::ZERO);
        row.m1 = hash::compress(&h, &left);
        row.o1 = hash::compress(&row.m1, &right);
        let b = row.o1;
        f.finish_second_anchor_level(b);
        f.bad_bus(HASH);
    }
}
#[test]
fn anchor_has_one_rank_for_both_running_digests() {
    let mut f = Fixture::standard();
    // Take fold B's endpoint one level early. Fold A and the shared countdown continue.
    let early = f.row::<DoubleRow<F>>(5, 0).b;
    f.finish_second_anchor_level(early);
    f.check_row(5);
    f.bad_bus(DOUBLE);
}
#[test]
fn swapped_roots_change_the_anchor_demand() {
    let mut f = Fixture::new(0, &payloads(), export_root());
    let empty = hash::import_fold(&[]).unwrap();
    f.row::<Statement<F>>(0, 0).imports = empty;
    for (i, limb) in empty.into_iter().enumerate() {
        f.traces[6].common_main.values[5 * i + 4] = limb;
    }
    f.traces[0].public_values.rotate_left(8);
    f.row::<ImportRow<F>>(1, 0).context = f.traces[0].public_values[..8].try_into().unwrap();
    f.bad_bus(DOUBLE);
}
#[test]
fn false_append_result_rejects_on_compression() {
    let mut f = Fixture::standard();
    f.row::<Statement<F>>(0, 0).replacement = ZERO;
    f.bad_lookup_row(0, 0, HASH);
}
#[test]
fn self_import_and_both_orders_of_mutual_import_need_an_opening_at_empty() {
    let qs = payloads();
    let cores = qs.map(|[address, info, axioms]| hash::core(&address, &info, &axioms));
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
        f.external(
            req,
            hash::import_fold(&[cores[import]]).unwrap(),
            cores[export],
        );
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
    let mut req = Requests::default();
    let levels = [Level {
        sibling: b,
        current_on_right: false,
    }];
    let p = item_paths([(0, a, levels.as_slice())], hash::node(&a, &b), &mut req).unwrap();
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
    qs.push([ZERO; 3]);
    Fixture::new(2, &qs, export_root()).bad_bus(TREE);
}

#[test]
fn one_rerooted_import_disagrees_with_the_next_import() {
    let mut f = Fixture::standard();
    let row = f.row::<ImportRow<F>>(1, 0);
    let leaf = row.leaf;
    assert_ne!(row.context, leaf);
    row.context = leaf;
    row.d = F::ZERO;
    // The first import has a valid zero-level opening at its leaf. The next
    // import and the end row keep the statement's before root.
    let paths = &mut f.traces[2].common_main;
    paths.values[..3 * paths.width].fill(F::ZERO);
    let done = f.row::<PathRow<F>>(2, 0);
    done.done = F::ONE;
    done.current = leaf;
    done.context = leaf;
    f.refresh_lookup_tables();
    f.bad_row(1);
}

#[test]
fn end_bus_binds_the_import_path_context_to_before() {
    let mut f = Fixture::standard();
    let core = f.row::<ImportRow<F>>(1, 0).core;
    let leaf = hash::leaf(&core);
    let levels = [Level {
        sibling: hash::empty(),
        current_on_right: false,
    }];
    let other = hash::node(&leaf, &hash::empty());
    assert_ne!(&f.traces[0].public_values[..8], &other);
    let mut req = Requests::default();
    f.traces[2] = item_paths(
        [(0, leaf, levels.as_slice()), (1, leaf, levels.as_slice())],
        other,
        &mut req,
    )
    .unwrap();
    for i in 0..3 {
        let row = f.row::<ImportRow<F>>(1, i);
        row.context = other;
        if i < 2 {
            row.d = F::ONE;
        }
    }
    f.refresh_lookup_tables();
    for i in 0..6 {
        f.check_row(i);
    }
    for bus in [PV, 0, 2, 3, HASH, PATH, TREE, DOUBLE] {
        f.balances(Some(bus));
    }
    f.bad_bus(END);
}

#[test]
fn tree_bus_binds_accumulator_children_to_kernel_order() {
    let mut f = Fixture::standard();
    let row = f.row::<BranchRow<F>>(4, 1);
    assert_ne!(row.sl, row.sr);
    std::mem::swap(&mut row.sl, &mut row.sr);
    row.si = hash::compress(&header(tag::NODE, F::ZERO), &row.sl);
    row.subject = hash::compress(&row.si, &row.sr);
    f.refresh_lookup_tables();
    f.check_row(4);
    f.balances(Some(HASH));
    f.bad_bus(TREE);
}

#[test]
fn fill_requires_zero_intermediate_digest() {
    let (s, t, req) = trace::traces(&Boundary {
        before: ZERO,
        anchor: ZERO,
        anchor_path: &[],
        append: false,
        imports: &[],
        export_payloads: &[],
    })
    .unwrap();
    let mut f = Fixture {
        airs: tables(),
        traces: std::iter::once(s).chain(t).collect(),
    };
    f.external(req, hash::import_fold(&[]).unwrap(), hash::export_empty());
    f.check_row(0);
    f.row::<Statement<F>>(0, 0).inner[0] = F::ONE;
    f.balances(None);
    f.bad_row(0);
}
