//! Evaluate the generated VK, including rotated columns, on concrete field
//! inputs. The independent formulas use the serialized layouts in section 10.7.
use super::*;
use openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use std::{array::from_fn, sync::OnceLock};
use vlean_hash::F;
use vlean_prove::kernel::interactions::eval_all;

fn keys() -> &'static (JoinKey, JoinKey) {
    static KEYS: OnceLock<(JoinKey, JoinKey)> = OnceLock::new();
    KEYS.get_or_init(|| generate_keys().unwrap())
}
#[test]
fn recursion_poseidon2_provides_raw_output_for_feed_forward() {
    let (j0, j) = keys();
    // J0 verifies L, and J was constructed over J0.
    check_compression(j0.child(), 43); // L Path AIR
    check_compression(j.child(), 44); // J0 Item AIR
}

fn check_compression(key: &Vk, consumer_air: usize) {
    use openvm_recursion_circuit::batch_constraint::expr_eval::default_poseidon2_sub_chip;

    // In both consumers, the two node compressions are the only 24-limb lookups.
    let mut lookups = key.inner.per_air[consumer_air]
        .symbolic_constraints
        .interactions
        .iter()
        .filter(|slot| slot.message.len() == 24);
    let first_lookup = lookups.next().unwrap();
    assert_eq!(first_lookup.bus_index, lookups.next().unwrap().bus_index);
    assert!(lookups.next().is_none());

    let dag = &key.inner.per_air[17].symbolic_constraints;
    let chip = default_poseidon2_sub_chip::<F>();
    let mut node = from_fn(F::from_usize);
    node[..8].copy_from_slice(&vlean_hash::header(vlean_hash::tag::NODE, &[]).unwrap());
    let mut seed = 0x53e2_6d91_u32;
    let random_inputs = (0..4).map(|_| {
        from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            F::from_u32(seed)
        })
    });
    for input in [
        [F::ZERO; 16],
        from_fn(F::from_usize),
        from_fn(|i| -F::from_usize(i * i + 1)),
        node,
    ]
    .into_iter()
    .chain(random_inputs)
    {
        let native = vlean_hash::compress(
            input[..8].try_into().unwrap(),
            input[8..].try_into().unwrap(),
        );
        let mut row = chip.generate_trace(vec![input]).values;
        row.extend([F::ZERO, F::ONE]); // one compression, zero permutation lookups
        let values = vlean_prove::kernel::interactions::eval_all(
            &dag.constraints.nodes,
            &row,
            &row,
            &[],
            true,
            true,
        );
        assert!(dag
            .constraints
            .constraint_idx
            .iter()
            .all(|&i| values[i] == F::ZERO));
        let mut active = dag
            .interactions
            .iter()
            .filter(|slot| values[slot.count] != F::ZERO);
        let compression = active.next().unwrap();
        assert!(active.next().is_none());
        assert_eq!(values[compression.count], -F::ONE);
        assert_eq!(compression.bus_index, first_lookup.bus_index);
        let message: Vec<_> = compression.message.iter().map(|&i| values[i]).collect();
        let raw: [F; 8] = from_fn(|i| native[i] - input[i]);
        assert_eq!(message, [input.as_slice(), &raw].concat());
    }
}

#[derive(Clone)]
struct Window {
    row: Vec<F>,
    next: Vec<F>,
    pv: Vec<F>,
    first: bool,
    last: bool,
}
impl Window {
    fn zero(w: usize, p: usize) -> Self {
        Self {
            row: F::zero_vec(w),
            next: F::zero_vec(w),
            pv: F::zero_vec(p),
            first: true,
            last: false,
        }
    }
    fn values(&self, dag: &SymbolicConstraintsDag<F>) -> Vec<F> {
        eval_all(
            &dag.constraints.nodes,
            &self.row,
            &self.next,
            &self.pv,
            self.first,
            self.last,
        )
    }
}
fn key_equations(t: &Window, flag: u8) -> Vec<F> {
    let [i, v, l, j, u] = t.row[..5].try_into().unwrap();
    let h = v - l - j - u;
    let c = &t.row[5..];
    let p = &t.pv;
    let nv = t.next[1];
    let first = F::from_bool(t.first);
    let tr = F::from_bool(!t.last);
    let mut eq = vec![
        v.bool_check(),
        l.bool_check(),
        j.bool_check(),
        u.bool_check(),
        h.bool_check(),
        first * (v - F::ONE),
        first * i,
        tr * (v - nv).bool_check(),
        tr * nv * (t.next[0] - i - F::ONE),
        tr * nv * (t.next[5] - c[0]),
        v * i.bool_check(),
        p[0] - F::from_u8(flag),
        l - F::from_u8(2 - flag) * v,
        v * c[0] - j - F::TWO * (u + h),
        v * c[49] - u - F::TWO * h,
        v * p[49] - j - F::TWO * (u + h),
    ];
    for (offset, copy, zero_child, zero_parent) in [
        (1, v, None, None),
        (17, v - l, Some(l), None),
        (33, u + h, Some(l + j), Some(l)),
        (50, h, Some(v - h), Some(l + j)),
    ] {
        for k in offset..offset + 16 {
            eq.push(copy * (p[k] - c[k]));
            if let Some(on) = zero_child {
                eq.push(on * c[k]);
            }
            if let Some(on) = zero_parent {
                eq.push(on * p[k]);
            }
        }
    }
    eq
}
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone)]
struct Message(u16, u32, u32, Vec<u32>);
fn message(bus: u16, weight: u32, count: F, fields: &[F]) -> Message {
    Message(
        bus,
        weight,
        count.as_canonical_u32(),
        fields.iter().map(PrimeField32::as_canonical_u32).collect(),
    )
}
fn key_messages(t: &Window, base: u16) -> Vec<Message> {
    let r = &t.row;
    let p = &t.pv;
    let mut msgs = vec![];
    let z = F::ZERO;
    let one = F::ONE;

    let mut add = |bus, weight, count, data: &[F]| msgs.push(message(bus, weight, count, data));

    let (i, v, l, j, u) = (r[0], r[1], r[2], r[3], r[4]);
    let h = v - l - j - u;
    let c = &r[5..];
    for (idx, &x) in c.iter().enumerate() {
        add(15, 1, -v, &[i, z, F::from_usize(idx), x]);
    }

    let actual: [F; 8] = from_fn(|k| l * c[1 + k] + j * c[17 + k] + u * c[33 + k] + h * c[50 + k]);
    add(
        35,
        1,
        -v,
        &[&[i, F::from_u8(3), z, z][..], &actual].concat(),
    );
    let pre: [F; 8] = from_fn(|k| l * p[25 + k] + j * p[41 + k] + (u + h) * p[58 + k]);
    add(36, 1, -v, &[&[i][..], &pre].concat());
    add(base, 0, -v, &[i, z, one]);
    msgs
}
fn registered_messages(dag: &SymbolicConstraintsDag<F>, values: &[F]) -> Vec<Message> {
    dag.interactions
        .iter()
        .map(|i| {
            message(
                i.bus_index,
                i.count_weight,
                values[i.count],
                &i.message.iter().map(|&n| values[n]).collect::<Vec<_>>(),
            )
        })
        .collect()
}
fn sorted<T: Ord>(mut v: Vec<T>) -> Vec<T> {
    v.sort();
    v
}
fn unpack(bytes: &[F]) -> F {
    bytes
        .iter()
        .rev()
        .fold(F::ZERO, |acc, b| acc * F::from_u32(256) + *b)
}
fn table_oracle(table: usize, t: &Window, base: u16) -> (Vec<F>, Vec<Message>) {
    let r = &t.row;
    let pv = &t.pv;
    let one = F::ONE;
    let z = F::ZERO;
    let mut eq = Vec::new();
    let mut msgs = Vec::new();
    let mut send = |bus, count, parts: &[&[F]]| msgs.push(message(bus, 1, count, &parts.concat()));
    let tag = vlean_hash::hash_tagged(vlean_hash::tag::NODE, &[], &[]).unwrap();
    let raw = |output: &[F], left: &[F]| -> [F; 8] { from_fn(|i| output[i] - left[i]) };
    match table {
        1 => {
            let [two, unary, a, k] = r[..4].try_into().unwrap();
            let v = two + unary + a;
            eq.extend([
                two.bool_check(),
                unary.bool_check(),
                a.bool_check(),
                v.bool_check(),
                F::from_bool(t.first) * (v - one),
                F::from_bool(!t.last) * (t.next[0] + t.next[1] + t.next[2]),
                a * k,
            ]);
            eq.extend(r[23..].iter().map(|&x| (unary + a) * x));
            eq.extend(r[4..7].iter().map(|&x| (unary + two) * x));
            eq.extend((0..8).map(|j| (two + a) * (r[7 + j] - pv[j])));
            for (i, on) in [(0, v), (1, two)] {
                let idx = F::from_usize(i);
                send(base, on, &[&[idx, z, one]]);
                for j in 0..16 {
                    send(15, -on, &[&[idx, one, F::from_usize(j), r[7 + 16 * i + j]]]);
                }
            }
            for &x in &r[4..7] {
                send(17, a, &[&[x, F::from_u8(8)]]);
            }
            send(base + 4, two, &[&[k], &r[23..], &r[15..23], &pv[8..]]);
            send(base + 4, unary, &[&[k], &r[7..23], pv]);
            send(base + 5, a, &[&[z, unpack(&r[4..7])], &pv[8..], &r[15..23]]);
        }
        44 => {
            let [empty, open, branch, i, k] = r[..5].try_into().unwrap();
            let leaf = empty + open;
            let live = leaf + branch;
            let (m, q) = (one + unpack(&r[5..8]), one + unpack(&r[8..11]));
            let (x, target, l, right, mid) =
                (&r[11..19], &r[19..27], &r[27..35], &r[35..43], &r[43..]);
            eq.extend([
                empty.bool_check(),
                open.bool_check(),
                branch.bool_check(),
                live.bool_check(),
                (branch + empty) * k,
            ]);
            eq.extend(r[5..11].iter().chain(&r[27..]).map(|&x| leaf * x));
            eq.extend(
                x.iter()
                    .zip(vlean_hash::empty())
                    .map(|(x, e)| empty * (*x - e)),
            );
            for &b in &r[5..11] {
                send(17, branch, &[&[b, F::from_u8(8)]]);
            }
            send(
                base + 5,
                -live,
                &[
                    &[i, one + branch + unpack(&r[5..8]) + unpack(&r[8..11])],
                    x,
                    target,
                ],
            );
            send(base + 5, branch, &[&[i, m], l, target]);
            send(base + 5, branch, &[&[i + m, q], right, target]);
            send(base + 2, open, &[&[i, k], x, target]);
            send(2, branch, &[&tag, l, &raw(mid, &tag)]);
            send(2, branch, &[mid, right, &raw(x, mid)]);
        }
        42 | 43 => {
            let (step, done) = (r[0], r[1]);
            let live = step + done;
            let single = table == 43;
            let idx = 2 + usize::from(single);
            let rank = r[idx];
            let dir = r[idx + 1];
            let ds = r[idx + 2..].as_chunks::<8>().0;
            eq.extend([
                step.bool_check(),
                done.bool_check(),
                live.bool_check(),
                step * dir.bool_check(),
                done * rank,
                done * dir,
            ]);
            send(17, step, &[&[rank - one, F::from_u8(8)]]);
            let (sib, folds) = if single {
                send(base + 2, -live, &[&[r[2], rank], &ds[1], &ds[0]]);
                send(base + 2, step, &[&[r[2], rank - one], &ds[4], &ds[0]]);
                (&ds[2], vec![(&ds[1], &ds[0], &ds[3], &ds[4])])
            } else {
                send(base + 4, -live, &[&[rank], &ds[2], &ds[3], &ds[0], &ds[1]]);
                send(
                    base + 4,
                    step,
                    &[&[rank - one], &ds[7], &ds[8], &ds[0], &ds[1]],
                );
                (
                    &ds[4],
                    vec![
                        (&ds[2], &ds[0], &ds[5], &ds[7]),
                        (&ds[3], &ds[1], &ds[6], &ds[8]),
                    ],
                )
            };
            eq.extend(sib.iter().map(|&x| done * x));
            for (a, target, mid, out) in folds {
                eq.extend((0..8).map(|j| done * (a[j] - target[j])));
                eq.extend(mid.iter().chain(out).map(|&x| done * x));
                let left: [F; 8] = from_fn(|j| (one - dir) * a[j] + dir * sib[j]);
                let right: [F; 8] = from_fn(|j| dir * a[j] + (one - dir) * sib[j]);
                send(2, step, &[&tag, &left, &raw(mid, &tag)]);
                send(2, step, &[mid, &right, &raw(out, mid)]);
            }
        }
        _ => unreachable!(),
    }
    (eq, msgs)
}
// Each test compares nonzero equation evaluations and signed bus tuples. A
// zero-valued equation contributes nothing. Thus detecting a deletion needs a
// probe on which that specific equation or signed count is nonzero.
#[test]
fn single_deletion_audit() {
    let tables = &[0, 1, 42, 43, 44];
    let (first, rec) = keys();
    for key in [first, rec] {
        for &table in tables {
            let v = &key.proving_key().per_air[table].vk;
            let dag = &v.symbolic_constraints;
            let mut seen =
                vec![false; dag.constraints.constraint_idx.len() + dag.interactions.len()];
            for seed in 1..=4 {
                let mut t = Window::zero(v.params.width.common_main, v.params.num_public_values);
                let mut state = seed as u64;
                for x in t.row.iter_mut().chain(&mut t.next).chain(&mut t.pv) {
                    state = (48271 * state) % 2147483647;
                    *x = F::from_u64(state);
                }
                t.first = seed % 2 == 0;
                t.last = seed >= 3;
                let vals = t.values(dag);
                let base = key.sub().next_bus_idx();
                let (independent, oracle_messages) = if table == 0 {
                    (key_equations(&t, key.flag()), key_messages(&t, base))
                } else {
                    table_oracle(table, &t, base)
                };
                let terms = |idx: &[usize]| {
                    sorted(
                        idx.iter()
                            .map(|&n| vals[n].as_canonical_u32())
                            .filter(|&x| x != 0)
                            .collect(),
                    )
                };
                let expected = sorted(
                    independent
                        .into_iter()
                        .map(|v| v.as_canonical_u32())
                        .filter(|&x| x != 0)
                        .collect(),
                );
                assert_eq!(
                    terms(&dag.constraints.constraint_idx),
                    expected,
                    "row oracle at AIR {table}"
                );
                for (k, covered) in seen[..dag.constraints.constraint_idx.len()]
                    .iter_mut()
                    .enumerate()
                {
                    let mut indices = dag.constraints.constraint_idx.clone();
                    indices.remove(k);
                    *covered |= terms(&indices) != expected;
                }
                let active = |messages: Vec<Message>| {
                    sorted(messages.into_iter().filter(|m| m.2 != 0).collect())
                };
                let expected = active(oracle_messages);
                let observed = registered_messages(dag, &vals);
                assert_eq!(
                    active(observed.clone()),
                    expected,
                    "bus oracle at AIR {table}"
                );
                for (k, covered) in seen[dag.constraints.constraint_idx.len()..]
                    .iter_mut()
                    .enumerate()
                {
                    let mut variant = dag.clone();
                    variant.interactions.remove(k);
                    *covered |= active(registered_messages(&variant, &vals)) != expected;
                }
            }
            assert!(seen.iter().all(|&x| x), "undetected AIR {table} deletion");
        }
    }
}

fn dag(key: &JoinKey, table: usize) -> &SymbolicConstraintsDag<F> {
    &key.proving_key().per_air[table].vk.symbolic_constraints
}
fn failures(key: &JoinKey, table: usize, t: &Window) -> usize {
    let d = dag(key, table);
    let values = t.values(d);
    d.constraints
        .constraint_idx
        .iter()
        .filter(|&&i| values[i] != F::ZERO)
        .count()
}
fn messages(key: &JoinKey, table: usize, t: &Window, bus: u16) -> Vec<Message> {
    let d = dag(key, table);
    registered_messages(d, &t.values(d))
        .into_iter()
        .filter(|m| m.0 == bus && m.2 != 0)
        .collect()
}
fn key_window(flag: u8, depth: u32) -> Window {
    let mut t = Window::zero(71, 66);
    let d = F::from_u32(depth);
    t.row[1] = F::ONE;
    t.row[2] = F::from_bool(flag == 0);
    t.row[3] = F::from_bool(flag == 1);
    t.row[4] = F::from_bool(flag == 2 && depth == 1);
    t.row[5] = F::from_u8(flag);
    t.row[54] = d;
    t.pv[0] = if flag == 0 { F::ONE } else { F::TWO };
    t.pv[49] = F::from_u8(flag);
    t
}
#[test]
fn child_cache_and_prehash_follow_each_profile() {
    let (first, rec) = keys();
    let z = F::ZERO;
    for (flag, d, source, introduce) in [
        (0, 0, 1, 17),
        (1, 0, 17, 33),
        (2, 1, 33, 50),
        (2, 2, 50, 50),
    ] {
        let key = if flag == 0 { first } else { rec };
        for slot in [0, 1] {
            let mut t = key_window(flag, d);
            t.first = slot == 0;
            t.last = slot == 1;
            t.row[0] = F::from_usize(slot);
            for k in 0..16 {
                let x = F::from_usize(1000 + k);
                t.row[5 + source + k] = x;
                t.pv[source + k] = x;
                if source != introduce {
                    t.pv[introduce + k] = F::from_usize(2000 + k);
                }
            }
            assert_eq!(failures(key, 0, &t), 0);
            // Keep the verified PV sender and all row equations consistent.
            // An actual cache (or verified pre-hash) differing in any one
            // authenticated limb is now the only changed external sender.
            for (bus, start, header) in [
                (35, source, vec![t.row[0], F::from_u8(3), z, z]),
                (36, introduce + 8, vec![t.row[0]]),
            ] {
                let actual = messages(key, 0, &t, bus);
                let expected = [header.as_slice(), &t.pv[start..start + 8]].concat();
                assert_eq!(actual, [message(bus, 1, -F::ONE, &expected)]);
                for k in 0..8 {
                    // Keep the stock sender fixed. Change the propagated pair and
                    // the corresponding child limb whenever its profile copies it.
                    let mut changed = t.clone();
                    changed.pv[start + k] += F::ONE;
                    if bus == 35 || (flag == 2 && d == 2) {
                        changed.row[5 + start + k] += F::ONE;
                    }
                    assert_eq!(failures(key, 0, &changed), 0);
                    assert_ne!(
                        messages(key, 0, &changed, bus),
                        [message(bus, 1, -F::ONE, &expected)]
                    );
                }
            }
        }
    }
}
#[test]
fn layer_flag_and_unused_slots() {
    let (first, rec) = keys();
    for (flag, d, key, start) in [(0, 0, first, 33), (1, 0, rec, 50), (2, 1, rec, 50)] {
        let mut t = key_window(flag, d);
        assert_eq!(failures(key, 0, &t), 0);
        t.row[5] = F::from_bool(flag == 0);
        assert_eq!(failures(key, 0, &t), 1);
        t.row[5] = F::from_u8(flag);
        for k in 0..16 {
            if flag == 2 {
                t.row[5 + start + k] = F::ONE;
            } else {
                t.pv[start + k] = F::ONE;
            }
            assert_eq!(failures(key, 0, &t), 1);
            if flag == 2 {
                t.row[5 + start + k] = F::ZERO;
            } else {
                t.pv[start + k] = F::ZERO;
            }
        }
    }
    // Isolate the adjacent-child transition in AIR 0 with two live slots.
    let mut row = key_window(1, 0);
    row.last = false;
    row.next = key_window(2, 1).row;
    row.next[0] = F::ONE;
    assert_eq!(failures(rec, 0, &row), 1);
    row.next[5] = F::ONE;
    assert_eq!(failures(rec, 0, &row), 0);
    let mut link = key_window(0, 0);
    link.pv[0] = F::TWO;
    assert_ne!(failures(rec, 0, &link), 0);
    let mut join = key_window(1, 0);
    join.pv[0] = F::ONE;
    assert_ne!(failures(first, 0, &join), 0);
}
#[test]
fn public_depth_is_forced_for_each_child_profile() {
    let (first, recursive) = keys();
    for (flag, d, expected) in [(0, 0, 0), (1, 0, 1), (2, 1, 2), (2, 2, 2)] {
        let key = if flag == 0 { first } else { recursive };
        let mut row = key_window(flag, d);
        for candidate in [0, 1, 2, 3, 255, 256, 257] {
            row.pv[49] = F::from_u32(candidate);
            assert_eq!(failures(key, 0, &row), usize::from(candidate != expected));
        }
    }
}
#[test]
fn inventories_match_section_10_11() {
    let expected = [
        (71, 69, 160),
        (39, 40, 34),
        (2, 1, 2),
        (36, 26, 16),
        (29, 17, 41),
        (24, 14, 46),
        (33, 14, 60),
        (41, 10, 65),
        (25, 3, 65),
        (17, 5, 48),
        (17, 3, 25),
        (16, 3, 31),
        (32, 7, 68),
        (37, 13, 94),
        (25, 10, 42),
        (40, 8, 83),
        (44, 17, 84),
        (301, 2, 282),
        (38, 6, 22),
        (46, 78, 128),
        (8, 4, 18),
        (2, 1, 3),
        (26, 19, 19),
        (46, 30, 38),
        (45, 21, 59),
        (10, 7, 17),
        (63, 22, 98),
        (27, 13, 54),
        (57, 21, 69),
        (35, 17, 57),
        (51, 8, 89),
        (16, 5, 24),
        (46, 31, 28),
        (38, 19, 47),
        (32, 5, 51),
        (89, 13, 145),
        (28, 4, 42),
        (31, 4, 15),
        (34, 13, 19),
        (45, 5, 120),
        (4, 2, 5),
        (16, 2, 44),
        (76, 7, 62),
        (45, 5, 38),
        (51, 12, 43),
    ];
    for key in [&keys().0, &keys().1] {
        assert_eq!(expected.len(), key.proving_key().per_air.len());
        for (i, (a, want)) in key.proving_key().per_air.iter().zip(expected).enumerate() {
            let v = &a.vk;
            assert_eq!(
                (
                    v.params.width.total_width(),
                    v.num_interactions(),
                    v.symbolic_constraints.constraints.constraint_idx.len()
                ),
                want,
                "AIR {i}"
            );
        }
        assert!(key.soundness_bits() >= 100.0);
    }
}

mod negative;

#[test]
fn link_pin_must_match_the_kernel_recorded_at_key_generation() -> Result<()> {
    let (first, recursive) = keys();
    let engine = Engine::new(openvm_stark_sdk::config::app_params_with_100_bits_security(
        24,
    ));
    let mut airs = vlean_circuit::KernelCircuit::new().airs();
    // A wider range table changes its terminal constant and preserves the frame.
    airs[0] = Arc::new(vlean_circuit::RangeAir {
        bits: 17,
        // The 16-bit range bus of the kernel circuit.
        bus: 0,
    });
    let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
    for (i, air) in airs.into_iter().enumerate() {
        if matches!(
            i,
            vlean_circuit::RANGE16_AIR
                | vlean_circuit::RANGE12_AIR
                | vlean_circuit::IMPORTS_AIR
                | vlean_circuit::EXPORTS_AIR
        ) {
            builder.add_required_air(air);
        } else {
            builder.add_air(air);
        }
    }
    let pk = builder.generate_pk()?;
    let vk = pk.get_vk();
    let other = LinkProver::new(Arc::new(vk.clone()))?;
    assert_eq!(other.proving_key().vk_pre_hash, first.child().pre_hash);
    assert_ne!(
        other.kernel_pin().cached_commit,
        first.kernel().cached_commit
    );
    assert_eq!(
        expected_keys(&other, first, recursive)
            .unwrap_err()
            .to_string(),
        "link kernel pin"
    );
    let fixture = include_str!("../../../../tests/lean/InitSelected.ndjson");
    let mut source = vlean_import::Import::new();
    source.read(std::io::Cursor::new(fixture))?;
    let (env, ds) =
        vlean_trace::env::load(std::io::Cursor::new(fixture)).map_err(eyre::Report::msg)?;
    let base = vlean_trace::certificate::Boundary::from_export(&env, &ds, &mut source)?;
    let cert = vlean_trace::certificate::emit_selected(env, ds, base, &["id".into()])?;
    let checked = vlean_refcheck::check(&cert)?;
    assert!(checked.imports.is_empty());
    assert_eq!(checked.exports.len(), 1);
    let x = &checked.exports[0];
    let payload = [x.address, x.info, x.axioms].map(vlean_hash::from_u32s);
    let mut traces = vlean_circuit::KernelCircuit::new().traces(&cert, &vk)?;
    // The additional range values have lookup multiplicity zero.
    let range = &mut traces[0].as_mut().unwrap().matrix;
    for i in (1 << 16)..(1 << 17) {
        range.values.extend([F::from_usize(i), F::ZERO]);
    }
    let k = vlean_prove::prove(&engine, &pk, &traces)?;
    let empty = vlean_hash::empty();
    let l = other.prove(
        &k,
        &vlean_prove::Boundary {
            before: empty,
            anchor: empty,
            anchor_path: &[],
            append: false,
            imports: &[],
            export_payloads: &[payload],
        },
    )?;
    let j0 = first.prove(&[l], Mode::Replace(&[]))?;
    let after = vlean_hash::leaf(&vlean_hash::core(
        &vlean_hash::from_u32s(x.address),
        &vlean_hash::from_u32s(x.info),
        &vlean_hash::from_u32s(x.axioms),
    ));
    assert_eq!(j0.public_values[0][1..9], other.kernel_pin().cached_commit);
    assert_eq!(j0.public_values[0][9..17], other.kernel_pin().vk_pre_hash);
    let trusted_vk = first.proving_key().get_vk();
    Engine::new(trusted_vk.inner.params.clone())
        .verify(&trusted_vk, &j0)
        .map_err(|e| eyre::eyre!("J0 STARK: {e:?}"))?;
    let keys = VerifyingKeys::derive(first, recursive)?;
    assert_eq!(
        verify_root(&keys, &j0, Before::Empty, after)
            .unwrap_err()
            .to_string(),
        "root key pair at 1"
    );
    Ok(())
}

#[test]
fn judgment_boundary_production_key_pins() -> Result<()> {
    let record: serde_json::Value =
        serde_json::from_str(include_str!("tests/production_key_pins.json"))?;
    let (first, recursive) = keys();
    let pins = generated_pins(first, recursive)?;
    let pairs = [
        ("K", pins.kernel),
        ("L", pins.link),
        ("J0", pins.join_for_link),
        ("J", pins.join_recursive),
    ];
    // With `VLEAN_BLESS` set, record the generated pins instead of comparing them.
    if std::env::var_os("VLEAN_BLESS").is_some() {
        let words = |digest| {
            let words: Vec<_> = vlean_hash::to_u32s(digest)
                .iter()
                .map(u32::to_string)
                .collect();
            format!("[{}]", words.join(", "))
        };
        let lines: Vec<_> = pairs
            .iter()
            .map(|(name, pair)| {
                format!(
                    "  \"{name}\": {{\n    \"cache\": {},\n    \"pre_hash\": {}\n  }}",
                    words(&pair.cached_commit),
                    words(&pair.vk_pre_hash),
                )
            })
            .collect();
        std::fs::write(
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/tests/join/tests/production_key_pins.json"
            ),
            format!("{{\n{}\n}}\n", lines.join(",\n")),
        )?;
        return Ok(());
    }
    for (name, pair) in pairs {
        let expected = &record[name];
        assert_eq!(
            serde_json::json!(vlean_hash::to_u32s(&pair.cached_commit)),
            expected["cache"],
            "{name}"
        );
        assert_eq!(
            serde_json::json!(vlean_hash::to_u32s(&pair.vk_pre_hash)),
            expected["pre_hash"],
            "{name}"
        );
    }
    Ok(())
}

/// The final verifier reads these bytes and generates no keys.
#[test]
fn embedded_keys_match_the_circuits() -> Result<()> {
    let (first, recursive) = keys();
    let generated = VerifyingKeys::derive(first, recursive)?;
    // With `VLEAN_BLESS` set, record the generated keys instead of comparing them.
    if std::env::var_os("VLEAN_BLESS").is_some() {
        std::fs::write(
            concat!(env!("CARGO_MANIFEST_DIR"), "/src/verifying_keys.bin"),
            generated.to_bytes()?,
        )?;
        return Ok(());
    }
    assert!(
        generated.is_embedded()?,
        "verifying_keys.bin does not match the circuits: run this test with VLEAN_BLESS=1"
    );
    Ok(())
}
