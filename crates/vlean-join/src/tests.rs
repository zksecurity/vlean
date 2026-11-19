//! Evaluate the generated VK, including rotated columns, on concrete field
//! inputs. The independent formulas use the serialized layouts in section 10.7.
use super::*;
use openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use std::{array::from_fn, sync::OnceLock};
use vlean_spike::{interactions::eval_all, F};

fn keys() -> &'static (JoinKey, JoinKey) {
    static KEYS: OnceLock<(JoinKey, JoinKey)> = OnceLock::new();
    KEYS.get_or_init(|| {
        let (_, kernel) = vlean_circuit::KernelCircuit::new()
            .keygen(&Engine::new(app_params_with_100_bits_security(24)));
        generate_keys(Arc::new(kernel)).unwrap()
    })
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
    let [i, v, l, j, u, inv] = t.row[..6].try_into().unwrap();
    let h = v - l - j - u;
    let c = &t.row[14..];
    let p = &t.pv;
    let d = c[49];
    let g = F::from_u8(flag - 1);
    let first = F::from_bool(t.first);
    let trans = F::from_bool(!t.last);
    let nv = t.next[1];
    let diff = p[49] - g - d;
    let mut eq = vec![
        v.bool_check(),
        l.bool_check(),
        j.bool_check(),
        u.bool_check(),
        h.bool_check(),
        (F::ONE - v) * inv,
        first * (v - F::ONE),
        first * i,
        trans * (v - nv).bool_check(),
        trans * nv * (t.next[0] - i - F::ONE),
        v * i.bool_check(),
        v * c[0] - j - F::TWO * (u + h),
        (l + j) * d,
        u * (d - F::ONE),
        d * (d - F::ONE) * inv - h,
        trans * nv * (t.next[14] - c[0]),
        p[0] - F::from_u8(flag),
        l - (F::ONE - g) * v,
        l * p[49],
        j * (p[49] - F::ONE),
        v * (diff
            - t.row[6..14]
                .iter()
                .enumerate()
                .map(|(k, &bit)| bit * F::from_usize(1 << k))
                .sum::<F>()),
        first * diff * (p[49] - g - t.next[63]),
        first * (F::ONE - nv) * diff,
    ];
    eq.extend(t.row[6..14].iter().map(F::bool_check));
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
fn statement_equations(t: &Window) -> Vec<F> {
    let [a, b, v, w, k] = t.row[..5].try_into().unwrap();
    let absent = F::ONE - v;
    let first = F::from_bool(t.first);
    let last = F::from_bool(t.last);
    let mut eq = vec![
        a.bool_check(),
        b.bool_check(),
        (a + b).bool_check(),
        v.bool_check(),
        w.bool_check(),
        first * (a - F::ONE),
        first * b,
        (F::ONE - last) * t.next[0],
        (F::ONE - last) * (t.next[1] - a),
        last * a,
        a * (v - F::ONE),
        (F::ONE - a - b) * v,
        w * (v - F::ONE),
        (F::ONE - w) * k,
    ];
    for (k, e) in vlean_hash::empty().into_iter().enumerate() {
        eq.extend([
            (v - w) * (t.row[13 + k] - t.pv[8 + k]),
            b * absent * (t.row[5 + k] - e),
            a * (F::ONE - t.next[2]) * (t.row[5 + k] - t.pv[k]),
        ]);
    }
    eq
}
fn path_equations(r: &[F]) -> Vec<F> {
    let live = r[0] + r[1];
    let mut eq = vec![
        r[0].bool_check(),
        r[1].bool_check(),
        live.bool_check(),
        live * r[4].bool_check(),
        r[1] * (r[3] - F::ONE),
    ];
    eq.extend((0..8).map(|k| r[1] * (r[37 + k] - r[5 + k])));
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
fn expected_messages(table: usize, t: &Window, base: u16) -> Vec<Message> {
    let r = &t.row;
    let p = &t.pv;
    let mut msgs = vec![];
    let z = F::ZERO;
    let one = F::ONE;
    let eight = F::from_u8(8);
    let mut add = |bus, weight, count, data: &[F]| msgs.push(message(bus, weight, count, data));
    match table {
        0 => {
            let (i, v, l, j, u) = (r[0], r[1], r[2], r[3], r[4]);
            let h = v - l - j - u;
            let c = &r[14..];
            for (idx, &x) in c.iter().enumerate() {
                add(15, 1, -v, &[i, z, F::from_usize(idx), x]);
            }
            add(17, 1, v, &[c[49], eight]);
            let actual: [F; 8] =
                from_fn(|k| l * c[1 + k] + j * c[17 + k] + u * c[33 + k] + h * c[50 + k]);
            add(
                35,
                1,
                -v,
                &[&[i, F::from_u8(3), z, z][..], &actual].concat(),
            );
            let pre: [F; 8] = from_fn(|k| l * p[25 + k] + j * p[41 + k] + (u + h) * p[58 + k]);
            add(36, 1, -v, &[&[i][..], &pre].concat());
            add(base, 0, -v, &[i, z, one]);
        }
        1 => {
            let [a, b, v, w, k] = r[..5].try_into().unwrap();
            for (idx, &x) in r[5..21].iter().enumerate() {
                add(15, 1, -v, &[b, one, F::from_usize(idx), x]);
            }
            add(base, 1, v, &[b, z, one]);
            add(17, 1, w, &[k - one, eight]);
            add(
                base + 2,
                1,
                w,
                &[&[-one - b, k][..], &r[13..21], &p[8..]].concat(),
            );
            let half = [&r[21..25], &t.next[21..25]].concat();
            let on = a * t.next[2];
            let mut tag = [z; 8];
            tag[0] = F::from_u32(vlean_hash::tag::NODE);
            add(2, 1, on, &[&r[5..13], &t.next[5..13], &half].concat());
            add(2, 1, on, &[&tag[..], &half, &p[..8]].concat());
        }
        43 => {
            let live = r[0] + r[1];
            let (ctx, cur, sib, inner, out) =
                (&r[5..13], &r[13..21], &r[21..29], &r[29..37], &r[37..45]);
            add(17, 1, r[0], &[r[3] - F::TWO, eight]);
            add(base + 2, 1, -live, &[&r[2..4], cur, ctx].concat());
            add(
                base + 2,
                1,
                r[0],
                &[&[r[2], r[3] - one][..], out, ctx].concat(),
            );
            let left: [F; 8] = from_fn(|k| (one - r[4]) * cur[k] + r[4] * sib[k]);
            let right: [F; 8] = from_fn(|k| (one - r[4]) * sib[k] + r[4] * cur[k]);
            let mut tag = [z; 8];
            tag[0] = F::from_u32(vlean_hash::tag::NODE);
            add(2, 1, live, &[&left[..], &right, inner].concat());
            add(2, 1, live, &[&tag[..], inner, out].concat());
        }
        42 | 44 => (),
        _ => unreachable!(),
    }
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
// Each test compares nonzero equation evaluations and signed bus tuples. A
// zero-valued equation contributes nothing. Thus detecting a deletion needs a
// probe on which that specific equation or signed count is nonzero.
#[test]
fn single_deletion_audit() {
    audit_tables(&[0, 1, 42, 44]);
}

#[test]
#[ignore = "superseded by DESIGN.md section 10.11; rewritten in B2"]
fn legacy_path_single_deletion_audit() {
    audit_tables(&[43]);
}

fn audit_tables(tables: &[usize]) {
    let (first, rec) = keys();
    for key in [first, rec] {
        for &table in tables {
            let v = &key.pk.per_air[table].vk;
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
                let independent = match table {
                    0 => key_equations(&t, key.flag),
                    1 => statement_equations(&t),
                    43 => path_equations(&t.row),
                    _ => vec![t.row[0]],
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
                let expected = active(expected_messages(table, &t, key.sub.next_bus_idx()));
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
    &key.pk.per_air[table].vk.symbolic_constraints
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
    let mut t = Window::zero(80, 66);
    let d = F::from_u32(depth);
    t.row[1] = F::ONE;
    t.row[2] = F::from_bool(flag == 0);
    t.row[3] = F::from_bool(flag == 1);
    t.row[4] = F::from_bool(flag == 2 && depth == 1);
    t.row[5] = (d * (d - F::ONE)).try_inverse().unwrap_or(F::ZERO);
    t.row[14] = F::from_u8(flag);
    t.row[63] = d;
    t.pv[0] = if flag == 0 { F::ONE } else { F::TWO };
    t.pv[49] = d + F::from_bool(flag != 0);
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
        (2, 3, 50, 50),
    ] {
        let key = if flag == 0 { first } else { rec };
        for slot in [0, 1] {
            let mut t = key_window(flag, d);
            t.first = slot == 0;
            t.last = slot == 1;
            t.row[0] = F::from_usize(slot);
            for k in 0..16 {
                let x = F::from_usize(1000 + k);
                t.row[14 + source + k] = x;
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
                    let mut other = expected.clone();
                    other[header.len() + k] += F::ONE;
                    assert_ne!(actual, [message(bus, 1, -F::ONE, &other)]);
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
        t.row[14] = F::from_bool(flag == 0);
        assert_eq!(failures(key, 0, &t), 1);
        t.row[14] = F::from_u8(flag);
        for k in 0..16 {
            if flag == 2 {
                t.row[14 + start + k] = F::ONE;
            } else {
                t.pv[start + k] = F::ONE;
            }
            assert_eq!(failures(key, 0, &t), 1);
            if flag == 2 {
                t.row[14 + start + k] = F::ZERO;
            } else {
                t.pv[start + k] = F::ZERO;
            }
        }
    }
    let mut link = key_window(0, 0);
    link.pv[0] = F::TWO;
    assert_ne!(failures(rec, 0, &link), 0);
    let mut join = key_window(1, 0);
    join.pv[0] = F::ONE;
    assert_ne!(failures(first, 0, &join), 0);
}
#[test]
fn maximum_and_terminal_depth() {
    let key = &keys().1;
    for depth in [255, 256, 257] {
        let t = key_window(2, depth);
        assert_eq!(failures(key, 0, &t), 0);
        assert_eq!(
            messages(key, 0, &t, 17),
            [message(17, 1, F::ONE, &[F::from_u32(depth), F::from_u8(8)])]
        );
        // Actual RangeCheckerAir<8> has exactly the values 0..255.
        assert_eq!((0..256).any(|x| x == depth), depth == 255);
    }
    let mut small = key_window(2, 1);
    let mut large = key_window(2, 2);
    large.first = false;
    large.last = true;
    large.row[0] = F::ONE;
    small.next = large.row.clone();
    small.pv[49] = F::from_u8(3);
    small.row[6] = F::ONE;
    assert_eq!(failures(key, 0, &small) + failures(key, 0, &large), 0);
    small.pv[49] = F::TWO;
    large.pv[49] = F::TWO;
    small.row[6] = F::ZERO;
    assert_eq!(failures(key, 0, &small), 0);
    assert_eq!(failures(key, 0, &large), 1);
}
#[test]
fn live_padding_and_absent_left() {
    let (first, _) = keys();
    let mut third = key_window(0, 0);
    third.first = false;
    third.last = true;
    third.row[0] = F::TWO;
    assert_eq!(messages(first, 0, &third, 15).len(), 66);
    assert_eq!(failures(first, 0, &third), 1);
    let mut absent = Window::zero(25, 16);
    absent.row[0] = F::ONE;
    absent.next[1] = F::ONE;
    absent.next[2] = F::ONE;
    assert_eq!(failures(first, 1, &absent), 1);
    let mut reversed = Window::zero(25, 16);
    reversed.row[1] = F::ONE;
    reversed.row[2] = F::ONE;
    reversed.next[0] = F::ONE;
    assert_ne!(failures(first, 1, &reversed), 0);
}
fn statement(binary: bool) -> Window {
    let mut t = Window::zero(25, 16);
    t.row[0] = F::ONE;
    t.row[2] = F::ONE;
    t.next[1] = F::ONE;
    t.next[2] = F::from_bool(binary);
    let x = std::array::from_fn(|i| F::from_usize(100 + i));
    let right = vlean_hash::empty();
    let inner = vlean_hash::compress(&x, &right);
    t.row[5..13].copy_from_slice(&x);
    t.next[5..13].copy_from_slice(&right);
    t.row[21..].copy_from_slice(&inner[..4]);
    t.next[21..].copy_from_slice(&inner[4..]);
    t.pv[..8].copy_from_slice(&if binary {
        // The legacy binary statement still uses its section 10.7 header-last node.
        vlean_hash::compress(
            &vlean_hash::header(vlean_hash::tag::NODE, &[]).unwrap(),
            &inner,
        )
    } else {
        x
    });
    t
}
fn invalid_compressions(msgs: &[Message]) -> usize {
    msgs.iter()
        .filter(|msg| {
            let f: Vec<_> = msg.3.iter().map(|&x| F::from_u32(x)).collect();
            vlean_hash::compress(f[..8].try_into().unwrap(), f[8..16].try_into().unwrap())
                != f[16..]
        })
        .count()
}
#[test]
fn missing_or_unproved_subject_and_unary_substitution() {
    let key = &keys().0;
    let mut t = statement(true);
    assert_eq!(invalid_compressions(&messages(key, 1, &t, 2)), 0);
    for replacement in [
        t.row[5..13].try_into().unwrap(),
        vlean_hash::node(&vlean_hash::empty(), &vlean_hash::empty()),
    ] {
        t.pv[..8].copy_from_slice(&replacement);
        assert_eq!(failures(key, 1, &t), 0);
        assert_eq!(invalid_compressions(&messages(key, 1, &t, 2)), 1);
    }
    let mut unary = statement(false);
    let original: [F; 8] = unary.pv[..8].try_into().unwrap();
    let spurious_parent = vlean_hash::node(&original, &vlean_hash::empty());
    unary.pv[..8].copy_from_slice(&spurious_parent);
    let changed = original
        .iter()
        .zip(spurious_parent)
        .filter(|(x, y)| **x != *y)
        .count();
    assert!(changed > 0);
    assert_eq!(failures(key, 1, &unary), changed);
    unary.pv[..8].copy_from_slice(&original);
    assert!(messages(key, 1, &unary, 2).is_empty());
    for k in 0..8 {
        unary.pv[k] += F::ONE;
        assert_eq!(failures(key, 1, &unary), 1);
        unary.pv[k] -= F::ONE;
    }
}
#[test]
fn weakening_root_rank_and_slot() {
    let key = &keys().0;
    let base = key.sub.next_bus_idx();
    let bus = base + 2;
    let child = vlean_hash::empty();
    let parent = vlean_hash::node(&child, &child);
    let mut stmt = statement(true);
    stmt.row[3] = F::ONE;
    stmt.row[4] = F::ONE;
    stmt.row[13..21].copy_from_slice(&child);
    stmt.pv[8..].copy_from_slice(&parent);
    let level = vlean_link::Level {
        sibling: child,
        current_on_right: false,
    };
    let (path, _) = vlean_link::weakening_trace(&[(child, &[level])], parent).unwrap();
    let mut step = Window::zero(45, 0);
    step.row.copy_from_slice(&path.common_main.values[..45]);
    assert_eq!(failures(key, 43, &step), 0);
    let provided = messages(key, 43, &step, bus);
    let correct = messages(key, 1, &stmt, bus);
    assert_eq!(provided[0].3, correct[0].3);
    for field in [4, 8] {
        // rank or endpoint of a locally consistent statement
        let mut other = stmt.clone();
        if field == 4 {
            other.row[4] += F::ONE;
        } else {
            other.pv[8] += F::ONE;
        }
        assert_eq!(failures(key, 1, &other), 0);
        assert_ne!(messages(key, 1, &other, bus)[0].3, provided[0].3);
    }
    stmt.first = false;
    stmt.last = true;
    stmt.row[0] = F::ZERO;
    stmt.row[1] = F::ONE;
    assert_eq!(failures(key, 1, &stmt), 0);
    let right = messages(key, 1, &stmt, bus);
    assert_eq!(right[0].3[0], (-F::TWO).as_canonical_u32());
    assert_ne!(right[0].3, provided[0].3);
}
fn import_range_accepts(s: u8, t: u8, importer_is_right: bool) -> bool {
    let dag = &keys().0.child.inner.per_air[42].symbolic_constraints;
    // One long import followed by its fold end. Keep the tagged leaf, NODE
    // path, fold and field subtraction consistent even for a negative gap.
    let mut a = Window::zero(52, 0);
    a.row[1] = F::ONE;
    a.row[4] = F::from_u8(s);
    a.row[5] = F::ONE;
    a.row[6] = F::from_u8(t);
    a.row[9] = F::from_u8(s) - F::from_u8(t) - F::ONE;
    let batch_cores = [
        vlean_hash::core(&vlean_hash::ZERO, &vlean_hash::ZERO, &vlean_hash::ZERO),
        vlean_hash::core(&vlean_hash::empty(), &vlean_hash::ZERO, &vlean_hash::ZERO),
    ];
    let own = usize::from(importer_is_right);
    let core = batch_cores[1 - own];
    let leaf = vlean_hash::leaf(&core);
    let sibling = vlean_hash::leaf(&batch_cores[own]);
    let ctxt = if importer_is_right {
        vlean_hash::node(&leaf, &sibling)
    } else {
        vlean_hash::node(&sibling, &leaf)
    };
    let path = [vlean_link::Level {
        sibling,
        current_on_right: !importer_is_right,
    }];
    vlean_link::weakening_trace(&[(leaf, &path)], ctxt).unwrap();
    let acc = vlean_hash::compress(&vlean_hash::ZERO, &core);
    a.row[12..20].copy_from_slice(&ctxt);
    a.row[28..36].copy_from_slice(&core);
    a.row[36..44].copy_from_slice(&acc);
    a.row[44..52].copy_from_slice(&leaf);
    a.next[2] = F::ONE;
    a.next[3] = F::ONE;
    a.next[4] = a.row[4];
    a.next[12..20].copy_from_slice(&ctxt);
    a.next[20..28].copy_from_slice(&acc);
    let vals = a.values(dag);
    assert!(dag
        .constraints
        .constraint_idx
        .iter()
        .all(|&i| vals[i] == F::ZERO));
    let messages = registered_messages(dag, &vals);
    assert_eq!(
        invalid_compressions(
            &messages
                .iter()
                .filter(|m| m.0 == 2 && m.2 != 0)
                .cloned()
                .collect::<Vec<_>>()
        ),
        0
    );
    messages
        .iter()
        .filter(|m| m.0 == 17 && m.2 != 0)
        .all(|m| m.3[0] < 256 && m.3[1] == 8)
}
#[test]
#[ignore = "superseded by DESIGN.md section 10.11; rewritten in B2"]
fn sibling_import_requires_strict_descent() {
    assert!(import_range_accepts(2, 1, false));
    assert!(!import_range_accepts(2, 2, false));
    assert!(!import_range_accepts(2, 3, false));
}
#[test]
#[ignore = "superseded by DESIGN.md section 10.11; rewritten in B2"]
fn mutually_importing_batches() {
    for (a, b) in [(1, 2), (2, 1), (1, 1)] {
        let forward = import_range_accepts(a, b, false);
        let reverse = import_range_accepts(b, a, true);
        assert!(!(forward && reverse));
    }
}
