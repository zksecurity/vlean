//! Every compression lookup of the production K key, read from the keygen constraint programs.
//!
//! The stock Poseidon2 table provides `(left, right, left8(P(left || right)))`. A lookup binds a
//! digest to `compress(left, right)` only if its message is `(left, right, digest - left)` with
//! the digest in eight trace cells of its own. The first test establishes that shape for every
//! lookup port of every AIR, without a trace. The second evaluates real rows and overwrites the
//! digest cells with the raw permutation half and with the feed-forward of the wrong operand.
use super::*;
use openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag;
use p3_field::PrimeField32;
use p3_matrix::Matrix;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use vlean_circuit::air::Bus;
use vlean_prove::kernel::interactions::eval_all;

type Dag = SymbolicConstraintsDag<F>;

struct Rng(u64);

impl Rng {
    fn field(&mut self) -> F {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        F::from_u32((self.0 >> 20) as u32 % F::ORDER_U32)
    }
    fn row(&mut self, width: usize) -> Vec<F> {
        (0..width).map(|_| self.field()).collect()
    }
}

fn raw(message: &[F]) -> [F; 8] {
    hash::permute(message[..16].try_into().unwrap())[..8]
        .try_into()
        .unwrap()
}

fn compress_ports(dag: &Dag) -> Vec<usize> {
    (0..dag.interactions.len())
        .filter(|&i| dag.interactions[i].bus_index == Bus::Compress.index())
        .collect()
}

fn message(dag: &Dag, values: &[F], port: usize) -> Vec<F> {
    dag.interactions[port]
        .message
        .iter()
        .map(|&i| values[i])
        .collect()
}

/// The eight trace cells holding the digest of each compression lookup of one AIR: the cells
/// `d` with `message[16 + i] + message[i] == d[i]` identically.
fn digest_cells(dag: &Dag, width: usize, pvs: usize, rng: &mut Rng) -> BTreeMap<usize, [usize; 8]> {
    let ports = compress_ports(dag);
    let nodes = &dag.constraints.nodes;
    let (local, next, public) = (rng.row(width), rng.row(width), rng.row(pvs));
    let base = eval_all(nodes, &local, &next, &public, false, false);
    let sums = |values: &[F], port: usize| -> [F; 8] {
        let m = message(dag, values, port);
        assert_eq!(m.len(), 24, "compression message length");
        std::array::from_fn(|i| m[16 + i] + m[i])
    };
    let mut cells: BTreeMap<usize, [Vec<usize>; 8]> = ports
        .iter()
        .map(|&p| (p, std::array::from_fn(|_| Vec::new())))
        .collect();
    for column in 0..width {
        let mut moved = local.clone();
        moved[column] += F::ONE;
        let values = eval_all(nodes, &moved, &next, &public, false, false);
        for &port in &ports {
            let (before, after) = (sums(&base, port), sums(&values, port));
            for limb in 0..8 {
                let slope = after[limb] - before[limb];
                if slope != F::ZERO {
                    assert_eq!(slope, F::ONE, "digest cell coefficient");
                    cells.get_mut(&port).unwrap()[limb].push(column);
                }
            }
        }
    }
    let found: BTreeMap<usize, [usize; 8]> = cells
        .into_iter()
        .map(|(port, limbs)| {
            (
                port,
                limbs.map(|columns| {
                    assert_eq!(columns.len(), 1, "one digest cell per limb");
                    columns[0]
                }),
            )
        })
        .collect();
    // The identity holds at fresh points, including other next rows and public values.
    for _ in 0..4 {
        let (local, next, public) = (rng.row(width), rng.row(width), rng.row(pvs));
        let values = eval_all(nodes, &local, &next, &public, false, false);
        for (&port, columns) in &found {
            assert_eq!(sums(&values, port), columns.map(|c| local[c]));
            let m = message(dag, &values, port);
            let mut moved = local.clone();
            for &c in columns {
                moved[c] += F::ONE;
            }
            let shifted = eval_all(nodes, &moved, &next, &public, false, false);
            // The digest cells do not feed the inputs of their own lookup.
            assert_eq!(message(dag, &shifted, port)[..16], m[..16]);
        }
    }
    for columns in found.values() {
        assert_eq!(columns.iter().collect::<BTreeSet<_>>().len(), 8);
    }
    found
}

fn folded_headers() -> BTreeMap<[u32; 8], String> {
    let mut known = BTreeMap::new();
    for tag in 1..=127u32 {
        if matches!(
            tag,
            hash::tag::ADDR_AXIOM
                ..=hash::tag::ADDR_OPAQUE | hash::tag::ADDR_MEMBER | hash::tag::ADDR_QUOT
        ) {
            continue;
        }
        for a in 0..=6u64 {
            for b in 0..=3u64 {
                for c in 0..=3u64 {
                    let digest = hash::hash_tagged(tag, &[a, b, c], &[]).unwrap();
                    known
                        .entry(hash::to_u32s(&digest))
                        .or_insert(format!("H({tag},{a},{b},{c})"));
                }
            }
        }
    }
    // Group admission folds the headers of the first inductive and its recursor.
    // All other declaration headers depend on a row value.
    for role in [hash::role::INDUCTIVE, hash::role::RECURSOR] {
        let fields = hash::address_fields(&[role, 0, 0]);
        let digest = hash::hash_tagged(hash::tag::ADDR_MEMBER, &fields, &[]).unwrap();
        known.insert(hash::to_u32s(&digest), format!("H(54,{fields:?})"));
    }
    // The recursor name suffix: a NAME_STR header holding the three code points of "rec".
    let suffix = hash::header(hash::tag::NAME_STR, &[3, 114, 101, 99]).unwrap();
    known.insert(
        hash::to_u32s(&hash::compress(&hash::ZERO, &suffix)),
        "H(33,3,'r','e','c')".into(),
    );
    known
}

#[test]
fn every_kernel_compression_lookup_sends_the_digest_minus_its_left_input() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let known = folded_headers();
    let (mut ports_total, mut starts_total, mut folded_total) = (0, 0, 0);
    let mut hashing_airs = 0;
    let mut unexplained = Vec::new();
    let mut free_tags = Vec::new();
    for (air, key) in vk.inner.per_air.iter().enumerate() {
        let name = circuit.air_name(air).unwrap().to_owned();
        let dag = &key.symbolic_constraints;
        // Only the Poseidon2 table may touch the stock permutation bus.
        let permute = dag
            .interactions
            .iter()
            .filter(|p| p.bus_index == vlean_circuit::air::Bus::Permute.index())
            .count();
        let ports = compress_ports(dag);
        if name == "poseidon2" {
            assert_eq!((permute, ports.len()), (1, 1));
            continue;
        }
        assert_eq!(permute, 0, "{name} uses the permutation bus");
        if ports.is_empty() {
            continue;
        }
        hashing_airs += 1;
        let width = key.params.width.common_main;
        let pvs = key.params.num_public_values;
        let cells = digest_cells(dag, width, pvs, &mut rng);
        assert_eq!(cells.len(), ports.len());
        // Every port, on a row of its own: the raw permutation half in the digest cells is
        // supplied only when the left input is ZERO, and the feed-forward of the right operand
        // only when both operands are equal.
        for (&port, columns) in &cells {
            let (local, next, public) = (rng.row(width), rng.row(width), rng.row(pvs));
            let evaluate =
                |row: &[F]| eval_all(&dag.constraints.nodes, row, &next, &public, false, false);
            let m = message(dag, &evaluate(&local), port);
            let permuted = raw(&m);
            for kind in 0..2 {
                let mut row = local.clone();
                for (i, &c) in columns.iter().enumerate() {
                    row[c] = permuted[i] + if kind == 1 { m[8 + i] } else { F::ZERO };
                }
                let changed = message(dag, &evaluate(&row), port);
                assert_eq!(changed[..16], m[..16]);
                let same = if kind == 0 {
                    m[..8].iter().all(|x| *x == F::ZERO)
                } else {
                    m[..8] == m[8..16]
                };
                assert_eq!(
                    changed[16..] == raw(&changed),
                    same,
                    "{name} port {port} kind {kind}"
                );
            }
        }
        let samples: Vec<Vec<F>> = (0..3)
            .map(|_| {
                eval_all(
                    &dag.constraints.nodes,
                    &rng.row(width),
                    &rng.row(width),
                    &rng.row(pvs),
                    false,
                    false,
                )
            })
            .collect();
        let (mut starts, mut folded) = (0, 0);
        for &port in &ports {
            let messages: Vec<_> = samples.iter().map(|v| message(dag, v, port)).collect();
            let left = |k: usize| messages[k][..8].to_vec();
            let constant = left(0) == left(1) && left(1) == left(2);
            if constant && left(0).iter().all(|x| *x == F::ZERO) {
                starts += 1;
                // The first limb of an absorbed header is its tag.
                let tags: Vec<u32> = messages.iter().map(|m| m[8].as_canonical_u32()).collect();
                if tags[0] != tags[1] || tags[1] != tags[2] {
                    free_tags.push(format!("{name} port {port}"));
                }
            } else if constant {
                folded += 1;
                let words: [u32; 8] = std::array::from_fn(|i| left(0)[i].as_canonical_u32());
                if !known.contains_key(&words) {
                    unexplained.push(format!("{name} port {port}: {words:?}"));
                }
            }
        }
        eprintln!(
            "{name}: width {width}, compress lookups {}, absorbing a variable header {starts}, \
             continuing a folded header {folded}",
            ports.len()
        );
        ports_total += ports.len();
        starts_total += starts;
        folded_total += folded;
    }
    eprintln!(
        "{hashing_airs} hashing AIRs, {ports_total} compress lookup ports, {starts_total} absorb \
         a variable header from ZERO, {folded_total} continue a folded constant header"
    );
    eprintln!("header absorptions whose tag limb is not constant: {free_tags:?}");
    assert!(
        unexplained.is_empty(),
        "constant left inputs: {unexplained:#?}"
    );
}

#[test]
fn kernel_rows_reject_the_raw_output_and_the_wrong_feed_forward_operand() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut cells: BTreeMap<usize, BTreeMap<usize, [usize; 8]>> = BTreeMap::new();
    let mut covered: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut all_ports = 0;
    for (air, key) in vk.inner.per_air.iter().enumerate() {
        let dag = &key.symbolic_constraints;
        if circuit.air_name(air) == Some("poseidon2") || compress_ports(dag).is_empty() {
            continue;
        }
        let found = digest_cells(
            dag,
            key.params.width.common_main,
            key.params.num_public_values,
            &mut rng,
        );
        all_ports += found.len();
        cells.insert(air, found);
    }
    for (label, source, names) in BATCHES {
        let cert = emit(source, names);
        let traces = circuit.traces(&cert, &vk).unwrap();
        let (mut lookups, mut starts, mut mutated) = (0usize, 0usize, 0usize);
        let mut inputs: HashSet<[u32; 16]> = HashSet::new();
        let mut lefts: HashSet<[u32; 8]> = HashSet::new();
        let mut start_rows: Vec<([u32; 16], [u32; 8])> = Vec::new();
        for (&air, ports) in &cells {
            let Some(trace) = &traces[air] else { continue };
            let dag = &vk.inner.per_air[air].symbolic_constraints;
            let nodes = &dag.constraints.nodes;
            let matrix = &trace.matrix;
            let height = matrix.height();
            let mut seen: BTreeMap<usize, usize> = BTreeMap::new();
            for r in 0..height {
                let local = matrix.row_slice(r).unwrap().to_vec();
                let next = matrix.row_slice((r + 1) % height).unwrap().to_vec();
                let flags = (r == 0, r + 1 == height);
                let evaluate =
                    |row: &[F]| eval_all(nodes, row, &next, &trace.public_values, flags.0, flags.1);
                let values = evaluate(&local);
                for (&port, columns) in ports {
                    if values[dag.interactions[port].count] == F::ZERO {
                        continue;
                    }
                    assert_eq!(values[dag.interactions[port].count], F::ONE);
                    let m = message(dag, &values, port);
                    let permuted = raw(&m);
                    assert_eq!(m[16..], permuted, "honest row is supplied");
                    let (left, right) = (&m[..8], &m[8..16]);
                    let digest: [F; 8] = columns.map(|c| local[c]);
                    assert_eq!(
                        digest,
                        hash::compress(left.try_into().unwrap(), right.try_into().unwrap())
                    );
                    lookups += 1;
                    let words: [u32; 16] = std::array::from_fn(|i| m[i].as_canonical_u32());
                    inputs.insert(words);
                    lefts.insert(std::array::from_fn(|i| words[i]));
                    if left.iter().all(|x| *x == F::ZERO) {
                        starts += 1;
                        start_rows.push((words, hash::to_u32s(&digest)));
                    }
                    covered.insert((air, port));
                    let count = seen.entry(port).or_default();
                    if *count >= 3 {
                        continue;
                    }
                    *count += 1;
                    mutated += 1;
                    let wrong: [[F; 8]; 2] =
                        [permuted, std::array::from_fn(|i| permuted[i] + right[i])];
                    for (kind, replacement) in wrong.into_iter().enumerate() {
                        let mut row = local.clone();
                        for (&c, value) in columns.iter().zip(replacement) {
                            row[c] = value;
                        }
                        let changed = message(dag, &evaluate(&row), port);
                        assert_eq!(changed[..16], m[..16]);
                        let supplied = changed[16..] == raw(&changed);
                        // The raw half is the digest exactly when the left input is ZERO, and
                        // the two operands give one feed-forward exactly when they are equal.
                        let same = if kind == 0 {
                            left.iter().all(|x| *x == F::ZERO)
                        } else {
                            left == right
                        };
                        assert_eq!(supplied, same, "{label}: AIR {air} port {port} kind {kind}");
                    }
                }
            }
        }
        // A header absorption whose state another compression continues is a lookup the
        // header-first encoding did not have. One that ends an object replaces its old
        // `compress(header, ZERO)`.
        let continued: HashSet<_> = start_rows
            .iter()
            .filter(|(_, digest)| lefts.contains(digest))
            .map(|(input, _)| *input)
            .collect();
        let continued_lookups = start_rows
            .iter()
            .filter(|(_, digest)| lefts.contains(digest))
            .count();
        eprintln!(
            "{label}: {lookups} compress lookups, {starts} from ZERO ({continued_lookups} \
             continued), {} distinct inputs ({} of them continued header absorptions), {mutated} \
             mutated",
            inputs.len(),
            continued.len()
        );
    }
    eprintln!(
        "honest rows reached {} of {all_ports} compress lookup ports",
        covered.len()
    );
}
