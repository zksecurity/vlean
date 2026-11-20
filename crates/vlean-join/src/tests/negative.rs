//! Exercise the generated join relations with independently supplied child statements.
//! A comparison checks the entire set of failing AIRs and buses.
mod backend;
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use vlean_hash::{self as hash, Digest};

#[derive(Clone)]
struct Fixture {
    rows: Vec<(usize, Window)>,
    children: Vec<[Digest; 2]>,
    item_boundary: Vec<(Vec<F>, F)>,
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
            item_boundary: vec![],
        }
    }
    fn row(&mut self, table: usize, data: Vec<F>) {
        let mut w = Window::zero(data.len(), 0);
        w.row = data;
        self.rows.push((table, w));
    }
    fn check(&self, expected: &[Failure]) {
        for key in [&keys().0, &keys().1] {
            self.check_key(key, expected);
        }
    }
    fn check_key(&self, key: &JoinKey, expected: &[Failure]) {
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
        for (fields, n) in &self.item_boundary {
            add(
                key.sub.next_bus_idx() + 5,
                fields.iter().map(PrimeField32::as_canonical_u32).collect(),
                *n,
            );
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
                    RANGE => matches!(fields.as_slice(), [0..=255, 8] | [0..=31, 5]),
                    18 => {
                        fields[0] < 32
                            && fields[1] == F::TWO.exp_u64(u64::from(fields[0])).as_canonical_u32()
                    }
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
        let outcome = if expected.is_empty() {
            backend::Outcome::Accept
        } else if expected.iter().any(|f| matches!(f, Failure::Bus(_))) {
            backend::Outcome::Bus
        } else {
            backend::Outcome::Equation
        };
        assert_eq!(self.backend_outcome(key), outcome);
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
    for row in path.common_main.values.as_chunks::<76>().0 {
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
    // Isolate the branch with fixed messages for both neighbours. Test zero
    // and a field-wrapped sum, supplying the exact implied child intervals so
    // that only the byte domain can reject. The positive split uses the same
    // boundary construction and a real proof.
    for (m, q) in [(F::ONE, F::ONE), (F::ZERO, F::ONE), (-F::ONE, F::TWO)] {
        let mut branch = honest.rows[1].clone();
        branch.1.row[5] = m - F::ONE;
        branch.1.row[8] = q - F::ONE;
        let r = &branch.1.row;
        let msg = |i, n, x: &[F]| [&[i, n][..], x, &r[19..27]].concat();
        let item_boundary = vec![
            (msg(F::ZERO, m + q, &r[11..19]), F::ONE),
            (msg(F::ZERO, m, &r[27..35]), -F::ONE),
            (msg(m, q, &r[35..43]), -F::ONE),
        ];
        Fixture {
            rows: vec![branch],
            children: vec![],
            item_boundary,
        }
        .check(if m == F::ONE {
            &[]
        } else {
            &[Failure::Bus(RANGE)]
        });
    }
}

#[test]
fn replacement_uses_one_sibling_and_direction_for_both_folds() {
    let sibling = digest(4);
    let honest = replace(
        false,
        &[vlean_link::Level {
            sibling,
            current_on_right: true,
        }],
    );
    honest.check(&[]);
    for (left, right) in [(digest(5), digest(2)), (digest(2), sibling)] {
        let mut bad = honest.clone();
        let mut tag = hash::ZERO;
        tag[0] = F::from_u8(83);
        let mid = hash::compress(&tag, &left);
        let out = hash::compress(&mid, &right);
        bad.rows[1].1.row[52..60].copy_from_slice(&mid);
        bad.rows[1].1.row[68..76].copy_from_slice(&out);
        bad.rows[1].1.row[12..20].copy_from_slice(&out);
        bad.rows[2].1.row[12..20].copy_from_slice(&out);
        bad.rows[2].1.row[28..36].copy_from_slice(&out);
        bad.rows[0].1.pv[8..].copy_from_slice(&out);
        // Both endpoints and countdowns are consistent. Only the compress
        // lookup for the replacement fold knows about the common inputs.
        bad.check(&[Failure::Bus(HASH)]);
    }
}

#[test]
fn changed_node_children_in_paths_and_item_branch() {
    // Same two pairs as the independent B1 regression vector.
    let e = hash::empty();
    let a = hash::from_u32s([
        1629995124, 1120604224, 705501914, 514223362, 639568149, 1050435869, 434738081, 205496909,
    ]);
    let b = hash::from_u32s([
        853955587, 1909980850, 754997894, 52534326, 1573947224, 1158638738, 1513305811, 54240979,
    ]);
    assert_eq!(hash::compress(&e, &e), hash::compress(&a, &b));
    let target = hash::node(&e, &e);
    let actual = hash::node(&a, &b);
    assert_ne!(target, actual);
    let levels = [vlean_link::Level {
        sibling: b,
        current_on_right: false,
    }];
    let mut req = Default::default();
    let (double, _, _) = vlean_link::double_path_trace(a, a, &levels, &mut req).unwrap();
    let mut f = Fixture::statement(vec![[a, a]], 1, target, actual);
    f.rows[0].1.row[3] = F::ONE;
    for row in double.common_main.values.as_chunks::<76>().0 {
        let mut r = row.to_vec();
        r[4..12].copy_from_slice(&target);
        f.row(42, r);
    }
    // Terminal rank zero compares the old target with the new fold.
    f.check(&[Failure::Air(42)]);
    let single = vlean_link::item_paths([(0, a, &levels[..])], actual, &mut req).unwrap();
    let mut f = Fixture::statement(vec![[digest(9), target]], 2, digest(9), a);
    f.rows[0].1.row[4] = F::ONE;
    let mut open = F::zero_vec(51);
    open[1] = F::ONE;
    open[4] = F::ONE;
    open[11..19].copy_from_slice(&a);
    open[19..27].copy_from_slice(&target);
    f.row(44, open);
    for row in single.common_main.values.as_chunks::<45>().0 {
        let mut r = row.to_vec();
        r[5..13].copy_from_slice(&target);
        f.row(43, r);
    }
    f.check(&[Failure::Air(43)]);
    // Both children open to the verified child's actual root. Recompute the
    // intermediate with a, but claim the fixed target as the branch digest.
    let mut f = Fixture::statement(vec![[digest(9), actual]], 2, digest(9), target);
    f.rows[0].1.row[4] = F::TWO;
    let mut parent = F::zero_vec(51);
    parent[2] = F::ONE;
    let mut header = hash::ZERO;
    header[0] = F::from_u8(83);
    for (chunk, value) in parent[11..].as_chunks_mut::<8>().0.iter_mut().zip([
        target,
        actual,
        a,
        b,
        hash::compress(&header, &a),
    ]) {
        chunk.copy_from_slice(&value);
    }
    f.row(44, parent);
    for (i, (leaf, sibling)) in [(a, b), (b, a)].into_iter().enumerate() {
        let mut child = F::zero_vec(51);
        child[1] = F::ONE;
        child[3] = F::from_usize(i);
        child[4] = F::ONE;
        child[11..19].copy_from_slice(&leaf);
        child[19..27].copy_from_slice(&actual);
        f.row(44, child);
        let levels = [vlean_link::Level {
            sibling,
            current_on_right: i == 1,
        }];
        let path = vlean_link::item_paths([(i, leaf, &levels[..])], actual, &mut req).unwrap();
        for row in path.common_main.values.as_chunks::<45>().0 {
            f.row(43, row.to_vec());
        }
    }
    f.check(&[Failure::Bus(HASH)]);
}

#[test]
fn mode_selectors_are_boolean_and_partition_the_live_statement() {
    let key = &keys().0;
    for mode in 0..3 {
        let fixture = match mode {
            0 => replace(true, &[]),
            1 => replace(false, &[]),
            _ => rearrange(),
        };
        fixture.check(&[]);
        let mut stmt = fixture.rows[0].1.clone();
        // With all mode bits cleared, the first-row equation alone rejects.
        stmt.row[mode] = F::ZERO;
        assert_eq!(failures(key, 1, &stmt), 1);
        stmt.row[mode] = F::TWO;
        assert!(failures(key, 1, &stmt) > 0);
    }
}

#[test]
fn rearrange_authenticates_after_and_rejects_a_second_mode() {
    let mut changed = rearrange();
    changed.children[0][1][3] += F::ONE;
    changed.check(&[Failure::Bus(PV)]);
    let mut two = replace(false, &[]);
    two.rows[0].1.row[2] = F::ONE;
    let consistency = keys().0.sub.next_bus_idx();
    two.check(&[
        Failure::Air(1),
        Failure::Bus(PV),
        Failure::Bus(consistency),
        Failure::Bus(consistency + 5),
    ]);
}

#[test]
fn switching_between_rearrange_and_lift_changes_the_fixed_statement() {
    let original = rearrange();
    original.check(&[]);
    // Keep the child's C -> X and the public C -> node(X,E). A unary
    // zero-level Replace consumes the child but fails its after equality.
    let [c, x] = original.children[0];
    let output = hash::node(&x, &hash::empty());
    let mut bad = Fixture::statement(original.children.clone(), 1, c, output);
    let (term, _, _) = vlean_link::double_path_trace(c, x, &[], &mut Default::default()).unwrap();
    let mut row = term.common_main.values;
    row[12..20].copy_from_slice(&output);
    bad.row(42, row);
    bad.check(&[Failure::Air(42)]);
    // A unary Replace in the left subtree has before=node(C,E).
    // Rearrange over the same child and in the same public context has
    // a valid item tree for its after but fails the V=A0 equation.
    let sibling = hash::empty();
    let levels = [vlean_link::Level {
        sibling,
        current_on_right: false,
    }];
    let (path, outer, after) =
        vlean_link::double_path_trace(c, x, &levels, &mut Default::default()).unwrap();
    let mut honest = Fixture::statement(original.children.clone(), 1, outer, after);
    honest.rows[0].1.row[3] = F::ONE;
    for row in path.common_main.values.as_chunks::<76>().0 {
        honest.row(42, row.to_vec());
    }
    honest.check(&[]);
    let mut bad = original;
    bad.rows[0].1.pv = honest.rows[0].1.pv.clone();
    bad.check(&[Failure::Air(1)]);
}

#[test]
fn both_slots_bind_every_key_limb_and_depth_profile() {
    let (first, rec) = keys();
    for (flag, depth) in [(0, 0), (1, 0), (2, 1), (2, 2)] {
        let key = if flag == 0 { first } else { rec };
        for slot in 0..2 {
            let mut w = key_window(flag, depth);
            w.row[0] = F::from_usize(slot);
            w.first = slot == 0;
            w.last = true;
            // With the authenticated child PV sender fixed, changing any
            // single received limb disagrees on its own indexed PV tuple.
            for k in 0..66 {
                let recv = messages(key, 0, &w, PV);
                assert_eq!(
                    recv[k],
                    message(
                        PV,
                        1,
                        -F::ONE,
                        &[w.row[0], F::ZERO, F::from_usize(k), w.row[5 + k]]
                    )
                );
                let mut other = w.clone();
                other.row[5 + k] += F::ONE;
                assert_ne!(messages(key, 0, &other, PV)[k], recv[k]);
            }
            for start in [1, 17, 33, 50] {
                for k in start..start + 16 {
                    // Replacing a child's pair limb in both its authenticated
                    // PV and row encounters the copy or unset equation.
                    w.row[5 + k] += F::ONE;
                    assert_eq!(failures(key, 0, &w), 1);
                    w.row[5 + k] -= F::ONE;
                }
            }
            w.row[54] += F::ONE;
            assert_eq!(failures(key, 0, &w), 1);
        }
    }
}

#[test]
fn frame_and_rebuild_are_checked_before_recursion() {
    let (first, recursive) = keys();
    // Generate a different frame from existing AIR definitions with the two path
    // tables in reverse registration order. Exercise both checks on complete keys.
    let engine = Engine::new(internal_params_with_100_bits_security());
    let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
    let mut airs = join_airs(&recursive.sub, recursive.flag);
    airs.swap(42, 43);
    for (i, air) in airs.into_iter().enumerate() {
        if i < 42 {
            builder.add_required_air(air);
        } else {
            builder.add_air(air);
        }
    }
    let different = builder.generate_pk().unwrap();
    // The height bounds also depend on registration order and are compared first.
    assert_ne!(
        different.trace_height_constraints,
        recursive.pk.trace_height_constraints
    );
    assert_eq!(
        check_frame(&recursive.pk, &different)
            .unwrap_err()
            .to_string(),
        "join system or height bounds differ"
    );
    assert!(check_rebuild(&recursive.pk.get_vk(), &different.get_vk()).is_err());
    let mut other = recursive.pk.clone();
    check_frame(&first.pk, &other).unwrap();
    // A rotation mismatch changes verifier frame semantics at the same width.
    other.per_air[42].vk.params.need_rot ^= true;
    assert!(check_frame(&first.pk, &other)
        .unwrap_err()
        .to_string()
        .contains("frame differs at AIR 42"));
    let vk = recursive.pk.get_vk();
    check_rebuild(&vk, &vk).unwrap();
    // Whole-key equality also covers the pre-hash and the expression DAG.
    let mut rebuilt = vk.clone();
    rebuilt.pre_hash[0] += F::ONE;
    assert!(check_rebuild(&vk, &rebuilt).is_err());
    let mut rebuilt = vk.clone();
    rebuilt.inner.per_air[1]
        .symbolic_constraints
        .constraints
        .constraint_idx
        .swap(0, 1);
    assert!(check_rebuild(&vk, &rebuilt).is_err());
}

#[test]
fn recursive_join_rejects_children_of_different_kinds() {
    let key = &keys().1;
    let mut rows = [key_window(1, 0), key_window(2, 1)];
    rows[1].row[0] = F::ONE;
    let actual = rows
        .clone()
        .map(|w| (w.row[5..].to_vec(), F::zero_vec(8), F::zero_vec(8)));
    assert_eq!(
        backend::profile(key, &rows, &actual),
        backend::Outcome::Equation
    );
}

#[test]
fn profile_proofs_reject_changed_child_metadata_at_either_index() {
    use backend::{profile, Outcome};
    let (first, recursive) = keys();
    for (flag, depth, source, introduced) in [
        (0, 0, 1, 17),
        (1, 0, 17, 33),
        (2, 1, 33, 50),
        (2, 2, 50, 50),
    ] {
        let key = if flag == 0 { first } else { recursive };
        let mut window = key_window(flag, depth);
        // Distinct nonzero values in all copied and introduced limbs make a
        // cache or pre-hash selected from a neighbouring pair distinguishable.
        for offset in [1, 17, 33, 50] {
            for k in offset..offset + 16 {
                if offset <= introduced {
                    window.pv[k] = F::from_usize(100 + k);
                }
                if offset <= source {
                    window.row[5 + k] = F::from_usize(100 + k);
                }
            }
        }
        let mut rows = [window.clone(), window];
        rows[1].row[0] = F::ONE;
        let auth = (
            rows[0].row[5..].to_vec(),
            rows[0].pv[source..source + 8].to_vec(),
            rows[0].pv[introduced + 8..introduced + 16].to_vec(),
        );
        let actual = [auth.clone(), auth];
        assert_eq!(profile(key, &rows, &actual), Outcome::Accept);
        for i in 0..2 {
            // The cache and pre-hash buses independently authenticate this slot.
            let mut bad = actual.clone();
            bad[i].1[6] += F::ONE;
            assert_eq!(profile(key, &rows, &bad), Outcome::Bus);
            let mut bad = actual.clone();
            bad[i].2[7] += F::ONE;
            assert_eq!(profile(key, &rows, &bad), Outcome::Bus);
            // Changing a copied or unset limb in both the row and PV sender
            // balances all buses and leaves a nonzero scalar residual. Pick a
            // pre-hash limb so the per-child actual cache remains constant.
            for k in [9, 25, 41, 58, 49, 0] {
                let mut bad = actual.clone();
                let mut invalid = rows.clone();
                invalid[i].row[5 + k] += F::ONE;
                bad[i].0[k] += F::ONE;
                assert_eq!(profile(key, &invalid, &bad), Outcome::Equation);
            }
        }
    }
}
