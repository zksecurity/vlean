//! Numerical specification of the six custom tables on arbitrary row windows.
//! Compare multisets, including duplicate equations and identical lookup calls.
use super::*;
use p3_field::PrimeField32;
use std::array::from_fn;
use vlean_prove::kernel::interactions::eval_all;

type Message = (u16, u32, u32, Vec<u32>);
#[derive(Default)]
struct Oracle {
    equations: Vec<F>,
    messages: Vec<Message>,
}
impl Oracle {
    fn send(&mut self, bus: u16, count: F, fields: &[&[F]]) {
        self.messages.push((
            bus,
            1,
            count.as_canonical_u32(),
            fields
                .iter()
                .flat_map(|s| s.iter().map(PrimeField32::as_canonical_u32))
                .collect(),
        ));
    }
    // The stock table supplies the raw permutation half, the output minus x.
    fn hash(&mut self, count: F, x: &[F], y: &[F], out: &[F]) {
        let raw: Vec<F> = out.iter().zip(x).map(|(o, x)| *o - *x).collect();
        self.send(4, count, &[x, y, &raw]);
    }
    fn byte(&mut self, count: F, x: F) {
        self.send(2, count, &[&[x, F::from_u8(8)]]);
    }
    fn equal(&mut self, g: F, a: &[F], b: &[F]) {
        assert_eq!(a.len(), b.len());
        self.equations
            .extend(a.iter().zip(b).map(|(x, y)| g * (*x - *y)));
    }
    fn zero(&mut self, g: F, a: &[F]) {
        self.equations.extend(a.iter().map(|x| g * *x));
    }
}
fn u(bytes: &[F]) -> F {
    bytes
        .iter()
        .rev()
        .fold(F::ZERO, |v, x| v * F::from_u32(256) + *x)
}
fn tag(k: u8) -> Digest {
    let mut h = hash::ZERO;
    h[0] = F::from_u8(k);
    h
}
// The state after absorbing the header of tag k with no scalars from ZERO.
fn seed(k: u8) -> Digest {
    hash::compress(&hash::ZERO, &tag(k))
}
fn oracle(id: usize, r: &[F], next: &[F], pv: &[F], first: F, last: F) -> Oracle {
    let mut o = Oracle::default();
    let one = F::ONE;
    let v = r[0];
    let tr = one - last;
    o.equations.push(v.bool_check());
    match id {
        0 => {
            let b = r[1];
            let inv = r[2];
            let n = u(&r[3..6]);
            let append = r[6];
            let empty = v - b;
            let fill = v - append;
            o.equations.extend([
                first * (v - one),
                tr * next[0],
                b.bool_check(),
                b * (v - one),
                append.bool_check(),
                append * (v - one),
                v * (n * inv - b),
                empty * n,
                empty * inv,
            ]);
            let (i, k, x, d, m, b2) = (
                &r[8..16],
                &r[16..24],
                &r[24..32],
                &r[32..40],
                &r[40..48],
                &r[48..56],
            );
            o.equal(empty, k, &hash::export_empty());
            o.equal(empty, x, &hash::empty());
            o.zero(fill, m);
            o.equal(fill, b2, x);
            o.send(0, v, &[&[F::ZERO; 3]]);
            for (air, digest) in [(2, i), (3, k)] {
                for (j, y) in digest.iter().enumerate() {
                    o.send(
                        1,
                        -v,
                        &[&[F::ZERO, F::from_usize(air), F::from_usize(j), *y]],
                    );
                }
            }
            for y in &r[3..6] {
                o.byte(v, *y);
            }
            o.send(5, v, &[&pv[..8], i]);
            o.send(7, b, &[&[F::ZERO, n], k, x]);
            o.hash(append, &seed(83), d, m);
            o.hash(append, m, x, b2);
            o.send(8, v, &[&r[7..8], d, b2, pv]);
        }
        1 => {
            let end = r[1];
            let live = v + end;
            let (total, i, depth) = (r[2], r[3], r[4]);
            let (ctx, a, c, b, l) = (&r[5..13], &r[13..21], &r[21..29], &r[29..37], &r[37..45]);
            let start = r[45];
            o.equations.extend([
                end.bool_check(),
                live.bool_check(),
                first * live * i,
                tr * (next[0] + next[1] - v),
                last * v,
                tr * v * (next[3] - i - one),
                tr * v * (next[2] - total),
                end * (i - total),
                end * depth,
                first * (start - one),
                tr * next[45],
            ]);
            let mut counted = tag(87);
            counted[1] = total;
            o.equal(tr * v, &next[13..21], b);
            o.equal(tr * v, &next[5..13], ctx);
            o.zero(end, &r[21..45]);
            o.hash(start, &hash::ZERO, &counted, a);
            o.hash(v, a, c, b);
            o.hash(v, &seed(82), c, l);
            o.send(6, v, &[&[i, depth], l, ctx]);
            o.send(5, -end, &[ctx, a]);
        }
        2 | 5 => {
            let double = id == 5;
            let (rank, dir, digests) = if double {
                (r[2], r[3], &r[4..])
            } else {
                (r[3], r[4], &r[5..])
            };
            let d: Vec<&[F]> = digests
                .as_chunks::<8>()
                .0
                .iter()
                .map(|a| a.as_slice())
                .collect();
            let done = r[1];
            let live = v + done;
            o.equations.extend([
                done.bool_check(),
                live.bool_check(),
                v * dir.bool_check(),
                done * dir,
                done * rank,
            ]);
            let (sibling, folds) = if double {
                o.send(8, -live, &[&[rank], d[2], d[3], d[0], d[1]]);
                o.send(8, v, &[&[rank - one], d[7], d[8], d[0], d[1]]);
                (
                    d[4],
                    vec![(d[2], d[0], d[5], d[7]), (d[3], d[1], d[6], d[8])],
                )
            } else {
                o.send(6, -live, &[&[r[2], rank], d[1], d[0]]);
                o.send(6, v, &[&[r[2], rank - one], d[4], d[0]]);
                (d[2], vec![(d[1], d[0], d[3], d[4])])
            };
            o.zero(done, sibling);
            o.byte(v, rank - one);
            for (a, t, m, out) in folds {
                o.equal(done, a, t);
                o.zero(done, m);
                o.zero(done, out);
                let left: Digest = from_fn(|i| (one - dir) * a[i] + dir * sibling[i]);
                let right: Digest = from_fn(|i| dir * a[i] + (one - dir) * sibling[i]);
                o.hash(v, &seed(83), &left, m);
                o.hash(v, m, &right, out);
            }
        }
        3 => {
            let [address, info, axioms, first, second, core, leaf] = r[2..].as_chunks::<8>().0
            else {
                unreachable!()
            };
            o.hash(v, &seed(81), address, first);
            o.hash(v, first, info, second);
            o.hash(v, second, axioms, core);
            o.hash(v, &seed(82), core, leaf);
            o.send(7, -v, &[&[r[1], one], core, leaf]);
        }
        4 => {
            let (i, e, m, n) = (r[1], r[2], r[3], u(&r[4..7]));
            o.equations.extend([
                v * (u(&r[7..10]) - n + m + one),
                v * (u(&r[10..13]) - m - m + n),
            ]);
            for x in &r[4..13] {
                o.byte(v, *x);
            }
            o.byte(v, F::from_u8(23) - e);
            o.send(3, v, &[&[e, m]]);
            let d: Vec<&[F]> = r[13..]
                .as_chunks::<8>()
                .0
                .iter()
                .map(|a| a.as_slice())
                .collect();
            o.send(7, -v, &[&[i, n], d[6], d[7]]);
            o.send(7, v, &[&[i, m], d[0], d[2]]);
            o.send(7, v, &[&[i + m, n - m], d[1], d[3]]);
            o.hash(v, &seed(85), d[0], d[4]);
            o.hash(v, d[4], d[1], d[6]);
            o.hash(v, &seed(83), d[2], d[5]);
            o.hash(v, d[5], d[3], d[7]);
        }
        _ => unreachable!(),
    }
    o
}
#[test]
fn every_registered_constraint_and_interaction_has_a_deletion_probe() {
    use openvm_stark_backend::keygen::MultiStarkKeygenBuilder;
    let engine = Engine::new(leaf_params_with_100_bits_security());
    let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
    for a in super::negative::tables() {
        builder.add_air(a);
    }
    let pk = builder.generate_pk().unwrap();
    for (id, a) in pk.per_air.iter().enumerate() {
        let vk = &a.vk;
        let dag = &vk.symbolic_constraints;
        let indices = &dag.constraints.constraint_idx;
        let mut detected = vec![false; indices.len() + dag.interactions.len()];
        for seed in 1..=4 {
            let mut state = seed;
            let mut sample = || {
                state = (48271 * state) % 2147483647;
                F::from_u64(state)
            };
            let mut vector = |n| (0..n).map(|_| sample()).collect::<Vec<_>>();
            let row = vector(vk.params.width.common_main);
            let next = vector(row.len());
            let pv = vector(vk.params.num_public_values);
            let first = seed % 2 == 0;
            let last = seed >= 3;
            let expected = oracle(
                id,
                &row,
                &next,
                &pv,
                F::from_bool(first),
                F::from_bool(last),
            );
            let values = eval_all(&dag.constraints.nodes, &row, &next, &pv, first, last);
            let sorted = |xs: Vec<F>| {
                let mut v: Vec<_> = xs
                    .into_iter()
                    .map(|x| x.as_canonical_u32())
                    .filter(|x| *x != 0)
                    .collect();
                v.sort();
                v
            };
            let expected_eq = sorted(expected.equations);
            let terms = |idx: &[usize]| sorted(idx.iter().map(|&j| values[j]).collect());
            assert_eq!(terms(indices), expected_eq, "AIR {id} equations");
            for (j, covered) in detected[..indices.len()].iter_mut().enumerate() {
                let mut mutant = indices.clone();
                mutant.remove(j);
                *covered |= terms(&mutant) != expected_eq;
            }
            let active = |mut v: Vec<Message>| {
                v.retain(|m| m.2 != 0);
                v.sort();
                v
            };
            let expected_msg = active(expected.messages);
            let registered =
                |d: &openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag<F>| {
                    d.interactions
                        .iter()
                        .map(|x| {
                            (
                                x.bus_index,
                                x.count_weight,
                                values[x.count].as_canonical_u32(),
                                x.message
                                    .iter()
                                    .map(|&i| values[i].as_canonical_u32())
                                    .collect(),
                            )
                        })
                        .collect()
                };
            assert_eq!(active(registered(dag)), expected_msg, "AIR {id} messages");
            for j in 0..dag.interactions.len() {
                let mut mutant = dag.clone();
                mutant.interactions.remove(j);
                detected[indices.len() + j] |= active(registered(&mutant)) != expected_msg;
            }
        }
        assert!(detected.iter().all(|d| *d), "missed deletion at AIR {id}");
    }
}

#[test]
fn generated_key_inventory_matches_section_10_10() {
    let (_, kernel) = vlean_circuit::KernelCircuit::new()
        .keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let link = LinkProver::new(Arc::new(kernel)).unwrap();
    // Index order (total width, slots, scalar equations).
    let expected = [
        (71, 70, 218),
        (56, 25, 42),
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
        (58, 78, 102),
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
        (47, 31, 30),
        (38, 19, 47),
        (32, 5, 51),
        (89, 13, 145),
        (28, 4, 42),
        (31, 4, 15),
        (34, 13, 19),
        (45, 5, 120),
        (4, 2, 5),
        (16, 2, 44),
        (46, 5, 52),
        (45, 5, 38),
        (58, 5, 1),
        (77, 18, 3),
        (76, 7, 62),
    ];
    assert_eq!(link.proving_key().per_air.len(), expected.len());
    let mut total = (0, 0, 0);
    for (id, (a, expected)) in link.proving_key().per_air.iter().zip(expected).enumerate() {
        let v = &a.vk;
        let d = &v.symbolic_constraints;
        let actual = (
            v.params.width.total_width(),
            d.interactions.len(),
            d.constraints.constraint_idx.len(),
        );
        assert_eq!(actual, expected, "AIR {id}");
        total.0 += actual.0;
        total.1 += actual.1;
        total.2 += actual.2;
        assert_eq!(v.is_required, id < 42);
        let custom = id == 1 || id >= 42;
        assert!(v.max_constraint_degree <= if custom { 3 } else { 4 });
        assert_eq!(
            v.params.num_public_values,
            match id {
                0 => 66,
                1 => 16,
                _ => 0,
            }
        );
        for i in &d.interactions {
            assert!(i.message.len() <= 127 && i.count_weight <= 1);
            if custom {
                assert!(i.message.len() <= 33);
                assert_eq!(i.count_weight, 1);
            }
        }
    }
    assert_eq!(total, (1994, 638, 2655));
    assert!(link.soundness_bits() >= 100.);
}
