//! Exercise the generated join relations with independently supplied child statements.
//! A comparison checks the entire set of failing AIRs and buses.
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use vlean_hash::{self as hash, Digest};

#[derive(Clone)]
struct Fixture {
    rows: Vec<(usize, Window)>,
    children: Vec<[Digest; 2]>,
}

const PV: u16 = 15;
const RANGE: u16 = 17;
const HASH: u16 = 2;

#[derive(Debug, Ord, PartialOrd, Eq, PartialEq)]
enum Failure {
    Air(usize),
    Bus(u16),
}

impl Fixture {
    fn statement(children: Vec<[Digest; 2]>, mode: usize, before: Digest, after: Digest) -> Self {
        let mut w = Window::zero(39, 16);
        w.last = true;
        w.row[mode] = F::ONE;
        w.pv = [before, after].concat();
        for (slot, pair) in children.iter().enumerate() {
            w.row[7 + 16 * slot..23 + 16 * slot].copy_from_slice(&pair.concat());
        }
        Self {
            rows: vec![(1, w)],
            children,
        }
    }
    fn row(&mut self, table: usize, data: Vec<F>) {
        let mut w = Window::zero(data.len(), 0);
        w.row = data;
        self.rows.push((table, w));
    }
    fn check(&self, expected: &[Failure]) {
        let key = &keys().0;
        let mut failed = BTreeSet::new();
        let mut counts = BTreeMap::new();
        let mut add = |bus, fields: Vec<u32>, count: F| {
            *counts.entry((bus, fields)).or_insert(F::ZERO) += count;
        };
        for (slot, pair) in self.children.iter().enumerate() {
            add(key.sub.next_bus_idx(), vec![slot as u32, 0, 1], -F::ONE);
            for (j, x) in pair.iter().flatten().enumerate() {
                add(
                    PV,
                    vec![slot as u32, 1, j as u32, x.as_canonical_u32()],
                    F::ONE,
                );
            }
        }
        for (table, window) in &self.rows {
            if failures(key, *table, window) != 0 {
                failed.insert(Failure::Air(*table));
            }
            let d = dag(key, *table);
            for Message(bus, _, n, fields) in registered_messages(d, &window.values(d)) {
                if n == 0 {
                    continue;
                }
                // Free multiplicities: any stock byte and every Poseidon2 input
                // can be supplied. Determine its output independently of the witness.
                let valid_lookup = match bus {
                    RANGE => fields[0] < 256 && fields[1] == 8,
                    HASH => {
                        let input = from_fn(|i| F::from_u32(fields[i]));
                        hash::permute(input)[..8]
                            .iter()
                            .map(PrimeField32::as_canonical_u32)
                            .eq(fields[16..].iter().copied())
                    }
                    _ => false,
                };
                if !valid_lookup {
                    add(bus, fields, F::from_u32(n));
                }
            }
        }
        for ((bus, _), n) in counts {
            if n != F::ZERO {
                failed.insert(Failure::Bus(bus));
            }
        }
        assert_eq!(
            failed.iter().collect::<Vec<_>>(),
            expected.iter().collect::<Vec<_>>()
        );
    }
}

fn digest(n: u8) -> Digest {
    [F::from_u8(n); 8]
}

fn replace(binary: bool, levels: &[vlean_link::Level]) -> Fixture {
    let (a, b) = (digest(1), digest(2));
    let (path, d, f) =
        vlean_link::double_path_trace(a, b, levels, &mut Default::default()).unwrap();
    let mut x = if binary {
        Fixture::statement(vec![[digest(3), d], [a, b]], 0, digest(3), f)
    } else {
        Fixture::statement(vec![[a, b]], 1, d, f)
    };
    x.rows[0].1.row[3] = F::from_usize(levels.len());
    for row in path.common_main.values.chunks_exact(76) {
        x.row(42, row.to_vec());
    }
    x
}

#[test]
fn replace_binds_both_verified_statements_and_arity() {
    let x = replace(true, &[]);
    x.check(&[]);
    for slot in 0..2 {
        for limb in 0..16 {
            let mut bad = x.clone();
            bad.children[slot][limb / 8][limb % 8] += F::ONE;
            // Only the indexed PV supply differs.
            bad.check(&[Failure::Bus(PV)]);
        }
    }
    let mut swapped = x.clone();
    swapped.children.swap(0, 1);
    swapped.check(&[Failure::Bus(PV)]);
    for mut bad in [x.clone(), replace(false, &[])] {
        if bad.children.len() == 2 {
            bad.children.pop();
        } else {
            bad.children.push([digest(8), digest(9)]);
        }
        // The fixed statement disagrees on both indexed PVs and consistency.
        bad.check(&[Failure::Bus(PV), Failure::Bus(keys().0.sub.next_bus_idx())]);
    }
    // Propagate a different middle root through the child supply, statement
    // and double-path target. Only the first terminal equality rejects.
    let mut bad = x;
    bad.children[0][1][0] += F::ONE;
    bad.rows[0].1.row[15] += F::ONE;
    bad.rows[1].1.row[4] += F::ONE;
    bad.check(&[Failure::Air(42)]);
    // The second terminal equality independently binds the public after root.
    let mut bad = replace(false, &[]);
    bad.rows[0].1.pv[8] += F::ONE;
    bad.rows[1].1.row[12] += F::ONE;
    bad.check(&[Failure::Air(42)]);
}

fn rearrange() -> Fixture {
    let x = digest(1);
    let empty = hash::empty();
    let out = hash::node(&x, &empty);
    let mut f = Fixture::statement(vec![[digest(2), x]], 2, digest(2), out);
    f.rows[0].1.row[4] = F::TWO;
    let mut tag = hash::ZERO;
    tag[0] = F::from_u8(83);
    for (kind, idx, root) in [(2, 0, out), (1, 0, x), (0, 1, empty)] {
        let mut row = F::zero_vec(51);
        row[kind] = F::ONE;
        row[3] = F::from_usize(idx);
        row[11..19].copy_from_slice(&root);
        row[19..27].copy_from_slice(&x);
        if kind == 2 {
            row[27..35].copy_from_slice(&x);
            row[35..43].copy_from_slice(&empty);
            row[43..].copy_from_slice(&hash::compress(&tag, &x));
        }
        f.row(44, row);
    }
    let path = vlean_link::item_paths([(0, x, &[][..])], x, &mut Default::default()).unwrap();
    f.row(43, path.common_main.values);
    f
}

#[test]
fn every_open_item_consumes_one_path_to_its_child() {
    let path = Failure::Bus(keys().0.sub.next_bus_idx() + 2);
    let honest = rearrange();
    honest.check(&[]);
    let mut bad = honest.clone();
    bad.rows.pop();
    bad.check(std::slice::from_ref(&path));
    bad.rows
        .extend([honest.rows[4].clone(), honest.rows[4].clone()]);
    bad.check(std::slice::from_ref(&path));
    let mut bad = honest.clone();
    // A locally valid terminal for a different root leaves the Path bus unmatched.
    bad.rows[4].1.row[5] += F::ONE;
    bad.rows[4].1.row[13] += F::ONE;
    bad.check(&[path]);
    let mut bad = honest;
    // Mark the opened nonempty item empty, consistently removing its path.
    bad.rows[2].1.row[0..2].swap(0, 1);
    bad.rows.pop();
    bad.check(&[Failure::Air(44)]);
}

#[test]
fn item_occurrences_require_a_root_and_positive_splits() {
    let item = Failure::Bus(keys().0.sub.next_bus_idx() + 5);
    let honest = rearrange();
    let mut bad = honest.clone();
    // Detached empty leaf has no item demand.
    bad.rows.push(honest.rows[3].clone());
    bad.check(std::slice::from_ref(&item));
    // A valid Replace statement leaves the entire rearrangement detached.
    let mut bad = replace(false, &[]);
    bad.rows.extend_from_slice(&honest.rows[1..]);
    bad.check(std::slice::from_ref(&item));
    for high in [false, true] {
        let mut bad = honest.clone();
        // A field encoding of a zero-size child (or wrapped byte split).
        // Check the production branch's range demand independently of its
        // neighbours, whose interval indices also depend on the split.
        bad.rows[1].1.row[if high { 7 } else { 5 }] = -F::ONE;
        let branch = &bad.rows[1].1;
        assert_eq!(failures(&keys().0, 44, branch), 0);
        let invalid: Vec<_> = messages(&keys().0, 44, branch, RANGE)
            .into_iter()
            .filter(|m| m.3[0] >= 256)
            .collect();
        assert_eq!(invalid.len(), 1);
    }
}
