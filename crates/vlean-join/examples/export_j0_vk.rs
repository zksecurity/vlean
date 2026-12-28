//! Export the application-facing AIRs of J0 (default), J (--recursive), L (--link), or K (--kernel OUTPUT_DIRECTORY).
#[path = "export_j0_vk/kernel.rs"]
mod kernel;
#[path = "export_j0_vk/link.rs"]
mod link;
#[path = "export_j0_vk/root_samples.rs"]
mod root_samples;
use std::{fmt::Write as _, io::Write as _, mem::offset_of, ops::RangeInclusive};

use eyre::{ensure, eyre, Result, WrapErr};
use openvm_recursion_circuit::system::AggregationSubCircuit;
use openvm_stark_backend::{
    air_builders::symbolic::{symbolic_variable::Entry, SymbolicExpressionNode as Node},
    interaction::BusIndex,
    keygen::types::StarkVerifyingKey,
    prover::stacked_pcs::StackedLayout,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_hash::{tag, Digest, F};
use vlean_join::air::ItemRow;

type AirKey = StarkVerifyingKey<F, Digest>;

const MODELED: [usize; 8] = [0, 1, 2, 21, 40, 42, 43, 44];
const SETUP_TAGS: [u32; 6] = [
    tag::NODE,
    tag::EMPTY,
    tag::CORE,
    tag::LEAF,
    tag::EXPORT_NODE,
    tag::EXPORT_EMPTY,
];

fn setup_seeds() -> Result<[Digest; SETUP_TAGS.len()]> {
    let mut seeds = [vlean_hash::ZERO; SETUP_TAGS.len()];
    for (seed, tag) in seeds.iter_mut().zip(SETUP_TAGS) {
        *seed = vlean_hash::hash_tagged(tag, &[], &[])?;
        ensure!(
            *seed == vlean_hash::compress(&vlean_hash::ZERO, &vlean_hash::header(tag, &[])?),
            "unexpected setup compression for tag {tag}"
        );
    }
    ensure!(
        seeds[1] == vlean_hash::empty() && seeds[5] == vlean_hash::export_empty(),
        "empty tree digests differ from setup seeds"
    );
    Ok(seeds)
}

struct Bus {
    name: &'static str,
    index: BusIndex,
    arity: usize,
}

const COMPRESS: Bus = Bus {
    name: "compressBus",
    index: 2,
    arity: 24,
};
const PV: Bus = Bus {
    name: "pvBus",
    index: 15,
    arity: 4,
};
const RANGE: Bus = Bus {
    name: "rangeBus",
    index: 17,
    arity: 2,
};
const POWER: Bus = Bus {
    name: "powerBus",
    index: 18,
    arity: 2,
};
const CACHE: Bus = Bus {
    name: "cachedCommitBus",
    index: 35,
    arity: 12,
};
const PRE_HASH: Bus = Bus {
    name: "preHashBus",
    index: 36,
    arity: 9,
};
const CONSISTENCY: Bus = Bus {
    name: "consistencyBus",
    index: 80,
    arity: 3,
};
const PATH: Bus = Bus {
    name: "pathBus",
    index: 82,
    arity: 18,
};
const DOUBLE: Bus = Bus {
    name: "doubleBus",
    index: 84,
    arity: 33,
};
const ITEM: Bus = Bus {
    name: "itemBus",
    index: 85,
    arity: 18,
};
const BUSES: &[&Bus] = &[
    &COMPRESS,
    &PV,
    &RANGE,
    &POWER,
    &CACHE,
    &PRE_HASH,
    &CONSISTENCY,
    &PATH,
    &DOUBLE,
    &ITEM,
];

type Register = (usize, usize, BusIndex, usize, u32, bool);

/// The cuts into the stock recursion verifier are valid only for this register
/// inventory. In particular, the range providers are AIRs 21 and 40, and the
/// stock verifier also uses the range, power and compression tables itself.
fn check_registers(airs: &[AirKey]) -> Result<Vec<Register>> {
    let mut expected = Vec::new();
    let mut add = |air, slots: RangeInclusive<usize>, bus: &Bus, weight, negated| {
        expected.extend(slots.map(|slot| (air, slot, bus.index, bus.arity, weight, negated)));
    };
    add(0, 0..=65, &PV, 1, true);
    add(0, 66..=66, &CACHE, 1, true);
    add(0, 67..=67, &PRE_HASH, 1, true);
    add(0, 68..=68, &CONSISTENCY, 0, true);
    add(1, 0..=15, &PV, 1, true);
    add(1, 16..=16, &CONSISTENCY, 1, false);
    add(1, 17..=32, &PV, 1, true);
    add(1, 33..=33, &CONSISTENCY, 1, false);
    add(1, 34..=36, &RANGE, 1, false);
    add(1, 37..=38, &DOUBLE, 1, false);
    add(1, 39..=39, &ITEM, 1, false);
    add(2, 0..=0, &CONSISTENCY, 1, false);
    // SymbolicExpressionAir, ExpressionClaimAir, Poseidon2Air, MerkleVerifyAir.
    add(3, 4..=4, &PV, 1, true);
    add(3, 17..=17, &PV, 1, true);
    add(12, 6..=6, &POWER, 1, false);
    add(17, 1..=1, &COMPRESS, 0, true);
    add(18, 5..=5, &COMPRESS, 1, false);
    // ProofShapeAir and PublicValuesAir.
    add(19, 2..=3, &RANGE, 1, false);
    add(19, 44..=44, &RANGE, 1, false);
    add(19, 46..=46, &POWER, 1, false);
    add(19, 52..=52, &CACHE, 1, false);
    add(19, 54..=54, &PRE_HASH, 1, false);
    add(19, 56..=66, &RANGE, 1, false);
    add(19, 67..=67, &POWER, 1, false);
    add(19, 68..=70, &RANGE, 1, false);
    add(19, 77..=77, &RANGE, 1, false);
    add(20, 1..=2, &PV, 1, false);
    add(21, 0..=0, &RANGE, 0, true);
    // NonInitialOpenedValuesAir.
    add(36, 2..=2, &COMPRESS, 1, false);
    add(40, 0..=0, &POWER, 0, true);
    add(40, 1..=1, &RANGE, 0, true);
    add(42, 0..=0, &DOUBLE, 1, true);
    add(42, 1..=1, &RANGE, 1, false);
    add(42, 2..=5, &COMPRESS, 1, false);
    add(42, 6..=6, &DOUBLE, 1, false);
    add(43, 0..=0, &PATH, 1, true);
    add(43, 1..=1, &RANGE, 1, false);
    add(43, 2..=3, &COMPRESS, 1, false);
    add(43, 4..=4, &PATH, 1, false);
    add(44, 0..=5, &RANGE, 1, false);
    add(44, 6..=6, &ITEM, 1, true);
    add(44, 7..=8, &ITEM, 1, false);
    add(44, 9..=9, &PATH, 1, false);
    add(44, 10..=11, &COMPRESS, 1, false);

    let actual = registers(airs, &MODELED, BUSES)?;
    for i in 0..actual.len().max(expected.len()) {
        ensure!(
            actual.get(i) == expected.get(i),
            "J0 register changed (AIR, slot, bus, arity, weight, negated): expected {:?}, got {:?}",
            expected.get(i),
            actual.get(i)
        );
    }
    Ok(actual
        .into_iter()
        .filter(|x| !MODELED.contains(&x.0))
        .collect())
}

fn registers(airs: &[AirKey], modeled: &[usize], buses: &[&Bus]) -> Result<Vec<Register>> {
    let mut actual = Vec::new();
    for (air, key) in airs.iter().enumerate() {
        let d = &key.symbolic_constraints;
        for (slot, x) in d.interactions.iter().enumerate() {
            if modeled.contains(&air) || buses.iter().any(|b| b.index == x.bus_index) {
                let root = d.constraints.nodes.get(x.count).ok_or_else(|| {
                    eyre!("missing count expression in AIR {air} register {slot}")
                })?;
                actual.push((
                    air,
                    slot,
                    x.bus_index,
                    x.message.len(),
                    x.count_weight,
                    matches!(root, Node::Neg { .. }),
                ));
            }
        }
    }
    Ok(actual)
}

fn references(node: &Node<F>) -> Vec<usize> {
    match *node {
        Node::Add {
            left_idx,
            right_idx,
            ..
        }
        | Node::Sub {
            left_idx,
            right_idx,
            ..
        }
        | Node::Mul {
            left_idx,
            right_idx,
            ..
        } => vec![left_idx, right_idx],
        Node::Neg { idx, .. } => vec![idx],
        _ => Vec::new(),
    }
}

fn is_cur(node: &Node<F>, col: usize) -> bool {
    matches!(node, Node::Variable(v) if v.entry == (Entry::Main { part_index: 0, offset: 0 }) && v.index == col)
}

/// Recover only the concrete node and empty literals with their audited uses.
/// The original values can be substituted back by passing `concreteSetup`.
fn setup_slots(
    air: usize,
    key: &AirKey,
    uses: &[usize],
    node_seed: &Digest,
    empty_seed: &Digest,
) -> Result<Vec<Option<usize>>> {
    let d = &key.symbolic_constraints;
    let nodes = &d.constraints.nodes;
    let mut params = vec![None; nodes.len()];
    let compress_slots: &[usize] = match air {
        42 => &[2, 4],
        43 => &[2],
        44 => &[10],
        _ => &[],
    };
    if let Some(&first_slot) = compress_slots.first() {
        for (limb, &value) in node_seed.iter().enumerate() {
            let index = d.interactions[first_slot].message[limb];
            ensure!(
                nodes[index] == Node::Constant(value) && params[index].is_none(),
                "node limb {limb} is not a distinct seed literal"
            );
            for &slot in compress_slots {
                let m = &d.interactions[slot].message;
                ensure!(m[limb] == index && matches!(nodes[m[16 + limb]], Node::Sub { right_idx, .. } if right_idx == index), "node limb {limb} appears outside the expected compression input/feed-forward register {slot}");
            }
            // Every compression register uses the literal in its input and in its
            // feed-forward subtraction. Different registers may share the subtraction.
            let subtractions = compress_slots
                .iter()
                .map(|&s| d.interactions[s].message[16 + limb])
                .collect::<std::collections::BTreeSet<_>>();
            ensure!(
                uses[index] == compress_slots.len() + subtractions.len(),
                "unexpected use of node seed limb {limb}"
            );
            params[index] = Some(limb);
        }
    }
    if air == 44 {
        for (limb, &value) in empty_seed.iter().enumerate() {
            let col = offset_of!(ItemRow<u8>, x) + limb;
            let selector = offset_of!(ItemRow<u8>, empty);
            let index = d
                .constraints
                .constraint_idx
                .iter()
                .find_map(|&root| {
                    let Node::Mul {
                        left_idx,
                        right_idx,
                        ..
                    } = nodes[root]
                    else {
                        return None;
                    };
                    if !is_cur(&nodes[left_idx], selector) {
                        return None;
                    }
                    let Node::Sub {
                        left_idx,
                        right_idx,
                        ..
                    } = nodes[right_idx]
                    else {
                        return None;
                    };
                    (is_cur(&nodes[left_idx], col) && nodes[right_idx] == Node::Constant(value))
                        .then_some(right_idx)
                })
                .ok_or_else(|| {
                    eyre!("empty limb {limb} has no matching selector-gated constraint")
                })?;
            ensure!(
                uses[index] == 1 && params[index].is_none(),
                "unexpected use of empty seed limb {limb}"
            );
            params[index] = Some(8 + limb);
        }
    }
    Ok(params)
}

fn render_air(out: &mut String, air: usize, key: &AirKey, seeds: &[Digest]) -> Result<()> {
    render_air_with(out, air, key, BUSES, seeds, |uses| {
        setup_slots(air, key, uses, &seeds[0], &seeds[1])
    })
}

fn render_air_with(
    out: &mut String,
    air: usize,
    key: &AirKey,
    buses: &[&Bus],
    seeds: &[Digest],
    slots: impl FnOnce(&[usize]) -> Result<Vec<Option<usize>>>,
) -> Result<()> {
    let d = &key.symbolic_constraints;
    let nodes = &d.constraints.nodes;
    let mut uses = vec![0; nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        for child in references(node) {
            ensure!(
                child < index,
                "non-topological expression reference at {index}"
            );
            uses[child] += 1;
        }
    }
    for &root in d.constraints.constraint_idx.iter().chain(
        d.interactions
            .iter()
            .flat_map(|x| x.message.iter().chain(std::iter::once(&x.count))),
    ) {
        *uses
            .get_mut(root)
            .ok_or_else(|| eyre!("missing expression root {root}"))? += 1;
    }
    let params = slots(&uses)?;
    let mut expressions: Vec<String> = Vec::with_capacity(nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        let expr = match *node {
            Node::Variable(v) => {
                let col = v.index;
                match v.entry {
                    Entry::Main {
                        part_index: 0,
                        offset: 0,
                    } if col < key.params.width.common_main => format!("(.cur {col})"),
                    Entry::Main {
                        part_index: 0,
                        offset: 1,
                    } if col < key.params.width.common_main && key.params.need_rot => {
                        format!("(.next {col})")
                    }
                    Entry::Public if col < key.params.num_public_values => format!("(.pv {col})"),
                    Entry::Main { .. }
                    | Entry::Public
                    | Entry::Preprocessed { .. }
                    | Entry::Challenge => {
                        return Err(eyre!("unsupported variable at node {i}: {v:?}"))
                    }
                }
            }
            Node::IsFirstRow => ".first".into(),
            Node::IsLastRow => ".last".into(),
            Node::IsTransition => ".transition".into(),
            Node::Constant(f) => match params[i] {
                Some(slot) => format!("(.param {slot})"),
                None => {
                    ensure!(
                        !seeds
                            .iter()
                            .any(|seed| seed.contains(&f) || seed.contains(&-f)),
                        "unparameterized setup limb at AIR {air} node {i}"
                    );
                    format!("(.lit {})", f.as_canonical_u32())
                }
            },
            Node::Add {
                left_idx,
                right_idx,
                ..
            } => format!(
                "(.add {} {})",
                expressions[left_idx], expressions[right_idx]
            ),
            Node::Sub {
                left_idx,
                right_idx,
                ..
            } => format!(
                "(.sub {} {})",
                expressions[left_idx], expressions[right_idx]
            ),
            Node::Mul {
                left_idx,
                right_idx,
                ..
            } => format!(
                "(.mul {} {})",
                expressions[left_idx], expressions[right_idx]
            ),
            Node::Neg { idx, .. } => format!("(.neg {})", expressions[idx]),
        };
        if uses[i] > 1 && !references(node).is_empty() {
            let name = format!("a{air}e{i}");
            writeln!(out, "private abbrev {name} : Expr := {expr}")?;
            expressions.push(name);
        } else {
            expressions.push(expr);
        }
    }
    writeln!(
        out,
        "\ndef air{air} : Air where\n  id := {air}\n  zeros := ["
    )?;
    let constraints = d
        .constraints
        .constraint_idx
        .iter()
        .map(|&i| expressions[i].as_str())
        .collect::<Vec<_>>();
    writeln!(out, "    {}]", constraints.join(",\n    "))?;
    writeln!(out, "  interactions := [")?;
    for (slot, x) in d.interactions.iter().enumerate() {
        let bus = buses
            .iter()
            .find(|b| b.index == x.bus_index)
            .ok_or_else(|| eyre!("unknown local bus {}", x.bus_index))?;
        let message = x
            .message
            .iter()
            .map(|&i| expressions[i].as_str())
            .collect::<Vec<_>>();
        let comma = if slot + 1 == d.interactions.len() {
            "]"
        } else {
            ","
        };
        writeln!(
            out,
            "    ⟨{}, [{}], {}, {}⟩{}",
            bus.name,
            message.join(", "),
            expressions[x.count],
            x.count_weight,
            comma
        )?;
    }
    writeln!(out)?;
    Ok(())
}

fn check_ranges(airs: &[AirKey], modeled: &[usize]) -> Result<()> {
    for (air, slot, bits, mult) in [(21, 0, 8, 1), (40, 1, 5, 3)] {
        let d = &airs[air].symbolic_constraints;
        let nodes = &d.constraints.nodes;
        let x = d
            .interactions
            .get(slot)
            .ok_or_else(|| eyre!("missing AIR {air} range provider at slot {slot}"))?;
        ensure!(
            x.bus_index == RANGE.index
                && x.message.len() == RANGE.arity
                && is_cur(&nodes[x.message[0]], 0)
                && nodes[x.message[1]] == Node::Constant(F::from_u32(bits)),
            "unexpected AIR {air} range provider message"
        );
        ensure!(
            matches!(nodes[x.count], Node::Neg { idx, .. } if is_cur(&nodes[idx], mult)),
            "unexpected AIR {air} range multiplicity"
        );
    }
    for &air in modeled {
        if matches!(air, 21 | 40) {
            continue;
        }
        let d = &airs[air].symbolic_constraints;
        for x in d.interactions.iter().filter(|x| x.bus_index == RANGE.index) {
            ensure!(
                x.message.len() == RANGE.arity
                    && d.constraints.nodes[x.message[1]] == Node::Constant(F::from_u32(8)),
                "AIR {air} range request is not a byte lookup"
            );
        }
    }
    Ok(())
}

/// Evaluate all roots and signed registers before export, including disabled ones.
/// The Lean check uses these same inputs and the concrete setup slots.
fn sample_rows(
    airs: &[AirKey],
    modeled: &[(usize, u64)],
    accepting_row: impl Fn(usize, u64, &mut [F], &mut [F], &mut [F]),
    expect_active: impl Fn(usize, BusIndex) -> bool,
) -> Result<Vec<serde_json::Value>> {
    let mut cases = Vec::new();
    for &(i, accepting) in modeled {
        let air = &airs[i];
        let dag = &air.symbolic_constraints;
        let mut active = vec![false; dag.interactions.len()];
        for seed in 0..10 + accepting {
            let mut state = seed;
            let mut vector = |n| {
                (0..n)
                    .map(|_| {
                        state = 48271 * state % 2147483647;
                        if seed == 1 {
                            -F::ONE
                        } else {
                            F::from_u64(state)
                        }
                    })
                    .collect::<Vec<_>>()
            };
            let first = seed >= 10 || seed & 1 == 0;
            let last = seed < 10 && seed & 2 == 0;
            let mut cur = vector(air.params.width.common_main);
            let mut next = if first && last {
                cur.clone()
            } else {
                vector(cur.len())
            };
            let mut pv = vector(air.params.num_public_values);
            // End each series with accepting first rows and a transition.
            if seed >= 10 {
                cur.fill(F::ZERO);
                next.fill(F::ZERO);
                pv.fill(F::ZERO);
                accepting_row(i, seed - 10, &mut cur, &mut next, &mut pv);
            }
            let values = vlean_prove::kernel::interactions::eval_all(
                &dag.constraints.nodes,
                &cur,
                &next,
                &pv,
                first,
                last,
            );
            let value = |&idx: &usize| values[idx].as_canonical_u32();
            let zeros: Vec<_> = dag.constraints.constraint_idx.iter().map(value).collect();
            let events: Vec<_> = dag
                .interactions
                .iter()
                .map(|x| {
                    let mut event = vec![u32::from(x.bus_index), value(&x.count)];
                    event.extend(x.message.iter().map(value));
                    event
                })
                .collect();
            if seed >= 10 {
                ensure!(
                    zeros.iter().all(|&x| x == 0),
                    "invalid accepting sample {seed} for AIR {i}"
                );
                for (seen, e) in active.iter_mut().zip(&events) {
                    *seen |= e[1] != 0;
                }
            }
            cases.push(serde_json::json!({
                "air": i, "cur": words(&cur), "next": words(&next), "pv": words(&pv),
                "first": first, "last": last, "zeros": zeros, "events": events,
            }));
        }
        for (slot, (seen, interaction)) in active.into_iter().zip(&dag.interactions).enumerate() {
            ensure!(
                seen == expect_active(i, interaction.bus_index),
                "unexpected active register coverage for AIR {i} slot {slot}"
            );
        }
    }
    Ok(cases)
}

fn words(xs: &[F]) -> Vec<u32> {
    xs.iter().map(|x| x.as_canonical_u32()).collect()
}

fn stock_sample(air: usize, cur: &mut [F], next: &mut [F]) {
    match air {
        2 => next[0] = F::ONE, // unused values still advance the index
        21 => {
            cur[1] = F::TWO;
            next[0] = F::ONE;
        }
        40 => {
            cur[1..].copy_from_slice(&[F::ONE, F::ONE, F::TWO]);
            next[..2].copy_from_slice(&[F::ONE, F::TWO]);
        }
        _ => unreachable!(),
    }
}

fn samples(airs: &[AirKey], skip: usize, max_log: usize, flag: u32) -> Result<()> {
    let modeled = MODELED.map(|i| {
        (
            i,
            match i {
                0 if flag == 2 => 2,
                1 => 3,
                44 => 2,
                _ => 1,
            },
        )
    });
    let cases = sample_rows(
        airs,
        &modeled,
        |i, mode, cur, next, pv| {
            match i {
                0 => {
                    pv[0] = F::from_u32(flag);
                    cur[1] = F::ONE;
                    if flag == 1 {
                        cur[2] = F::ONE; // live link child
                    } else {
                        cur[3 + mode as usize] = F::ONE; // J0 or J child
                        cur[5] = F::from_u64(1 + mode);
                        cur[54] = F::from_u64(mode);
                        pv[49] = cur[5];
                    }
                }
                1 => {
                    cur[mode as usize] = F::ONE; // binary, unary, Rearrange
                    if mode == 2 {
                        cur[4] = F::ONE; // item count
                    }
                }
                2 | 21 | 40 => stock_sample(i, cur, next),
                42 | 43 => {
                    cur[0] = F::ONE; // step at the largest valid rank
                    cur[if i == 42 { 2 } else { 3 }] = F::from_u32(256);
                }
                44 => cur[if mode == 0 { 2 } else { 1 }] = F::ONE, // branch, open
                _ => unreachable!(),
            }
        },
        // UnsetPvsAir forces its sole multiplicity to zero.
        |i, _| i != 2,
    )?;
    // Compare the interpreter's cell count with the backend's column layout.
    // Include all-short, all-tall, absent optional and mixed-height traces.
    let mut layouts = Vec::new();
    for seed in 0..12u64 {
        let mut state = seed;
        let mut heights = Vec::new();
        let mut common = Vec::new();
        let mut cached = 0;
        for air in airs {
            state = 48271 * state % 2147483647;
            if !air.is_required && state.is_multiple_of(2) {
                heights.push(None);
                continue;
            }
            let h = if seed == 1 {
                max_log
            } else {
                state as usize % (max_log + 1)
            };
            heights.push(Some(h));
            common.push((air.params.width.common_main, h));
            for &w in &air.params.width.cached_mains {
                cached += StackedLayout::new(skip, max_log, vec![(w, h)])?.width();
            }
        }
        common.sort_by_key(|&(_, h)| std::cmp::Reverse(h));
        let width = StackedLayout::new(skip, max_log, common)?.width() + cached;
        layouts.push(serde_json::json!({ "heights": heights, "width": width }));
    }
    let data = serde_json::json!({
        "zero": words(&vlean_hash::ZERO),
        "leaf": words(&vlean_hash::header(vlean_hash::tag::LEAF, &[])?),
        "layouts": layouts,
        "cases": cases,
    });
    serde_json::to_writer(std::io::stdout().lock(), &data)?;
    Ok(())
}

fn join_arity(i: usize) -> usize {
    match i {
        0 => 66,
        1 => 16,
        _ => 0,
    }
}

// AIR 20 sends each child public value twice. Each public variable in
// the authenticated child DAG consumes one copy on AIR 3.
fn check_child_values(airs: &[AirKey], arity_at: impl Fn(usize) -> usize) -> Result<()> {
    for (i, air) in airs.iter().enumerate() {
        let arity = arity_at(i);
        let mut reads = Vec::new();
        for node in &air.symbolic_constraints.constraints.nodes {
            if let Node::Variable(v) = node {
                if v.entry == Entry::Public {
                    reads.push(v.index);
                }
            }
        }
        reads.sort_unstable();
        ensure!(
            air.params.num_public_values == arity
                && (arity == 0 || air.is_required)
                && reads.into_iter().eq(0..arity),
            "unexpected public variable inventory in child AIR {i}"
        );
    }
    Ok(())
}

// generate_keys checks the entire join frame, height constraints, setup
// parameters and recursive fixed point. Check the actual constraints too
// before sharing any of the J0 application AIRs in the recursive export.
fn recursive_export(
    first: &vlean_join::JoinKey,
    recursive: &vlean_join::JoinKey,
    pins: &serde_json::Value,
    sample: bool,
) -> Result<()> {
    ensure!(
        recursive.flag() == 2 && recursive.sub().next_bus_idx() == CONSISTENCY.index,
        "unexpected recursive join or bus allocation"
    );
    let vk = recursive.proving_key().get_vk();
    let airs = &vk.inner.per_air;
    let j0 = first.proving_key().get_vk();
    // The Lean circuit inherits the whole J0 frame and stock bound.
    vlean_join::check_frame(first.proving_key(), recursive.proving_key())?;
    ensure!(
        check_registers(airs)? == check_registers(&j0.inner.per_air)?
            && interaction_slots(airs) == interaction_slots(&j0.inner.per_air),
        "J and J0 stock metadata differ"
    );
    check_ranges(airs, &MODELED)?;
    for &i in &MODELED[1..] {
        ensure!(
            bincode::serialize(&airs[i])? == bincode::serialize(&j0.inner.per_air[i])?,
            "J and J0 application AIR {i} differ"
        );
    }
    for flag in [1, 2] {
        check_child_values(&recursive.child_vk(flag)?.inner.per_air, join_arity)?;
    }
    if sample {
        return samples(
            airs,
            vk.inner.params.l_skip,
            vk.inner.params.log_stacked_height(),
            2,
        );
    }
    let expected = vlean_join::generated_pins(first, recursive)?;
    let mut out = String::new();
    writeln!(out, "/- Generated by `cargo run --locked --release --quiet -p vlean-join --example export_j0_vk -- --recursive`. -/\nimport Proof.J0.Encoding\n\nset_option autoImplicit false\nnamespace VLean.J.Generated\nopen VLean.Swirl VLean.EndToEnd VLean.J0.Generated\n")?;
    writeln!(out, "/-- Concrete production pins, indexed by the key whose DAG is committed. -/\ndef concretePin : Kind → Pin")?;
    for (key, pin) in [
        ("K", expected.kernel),
        ("L", expected.link),
        ("J0", expected.join_for_link),
        ("J", expected.join_recursive),
    ] {
        let cache = vlean_hash::to_u32s(&pin.cached_commit);
        let pre_hash = vlean_hash::to_u32s(&pin.vk_pre_hash);
        ensure!(
            serde_json::json!(cache) == pins[key]["cache"]
                && serde_json::json!(pre_hash) == pins[key]["pre_hash"],
            "{key} differs from its production pin"
        );
        writeln!(out, "  | .{key} => ⟨#v{cache:?}, #v{pre_hash:?}⟩")?;
    }
    render_air(&mut out, 0, &airs[0], &setup_seeds()?)?;
    let shared = MODELED[1..]
        .iter()
        .map(|i| format!("J0.Generated.air{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(out, "def recursiveCircuit : RecursiveCircuit :=\n  {{ J0.Encoding.recursiveCircuit with\n    circuit := {{ J0.Generated.circuit with airs := [J.Generated.air0, {shared}] }} }}\n\nend VLean.J.Generated")?;
    std::io::stdout().lock().write_all(out.as_bytes())?;
    Ok(())
}

fn interaction_slots(airs: &[AirKey]) -> usize {
    airs.iter()
        .map(|air| air.symbolic_constraints.interactions.len())
        .sum()
}

fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    if args.next().is_some_and(|arg| arg == "--kernel") {
        let dir = args
            .next()
            .ok_or_else(|| eyre!("--kernel requires an output directory"))?;
        ensure!(args.next().is_none(), "--kernel takes one output directory");
        return kernel::export(std::path::Path::new(&dir));
    }
    let (first, recursive) = vlean_join::generate_keys()?;
    ensure!(
        first.flag() == 1 && first.sub().next_bus_idx() == CONSISTENCY.index,
        "unexpected J0 layer or bus allocation"
    );
    let pk = first.proving_key();
    let vk = pk.get_vk();
    let pins: serde_json::Value =
        serde_json::from_str(include_str!("../tests/join/tests/production_key_pins.json"))?;
    ensure!(
        serde_json::json!(vlean_hash::to_u32s(&vk.pre_hash)) == pins["J0"]["pre_hash"],
        "J0 pre-hash differs from the production pin"
    );
    // J0's pre-hash does not cover the link DAG in the cached partition.
    // Commit that key with the same engine as the consumer.
    let link = first.child_pin(0)?;
    ensure!(
        serde_json::json!(vlean_hash::to_u32s(&link.cached_commit)) == pins["L"]["cache"]
            && serde_json::json!(vlean_hash::to_u32s(&link.vk_pre_hash)) == pins["L"]["pre_hash"],
        "link key differs from the production pin"
    );
    check_child_values(&first.child().inner.per_air, join_arity)?;
    let airs = &vk.inner.per_air;
    ensure!(
        airs.len() == 45 && pk.per_air.len() == airs.len(),
        "unexpected J0 AIR count"
    );
    let params = &vk.inner.params;
    let max_log = params.log_stacked_height();
    ensure!(params.l_skip <= max_log, "skip exceeds the maximum height");
    // The upper bound on the number of stock events in Proof.J0.Reference.Boundary
    // even allows all interaction slots at the maximum height.
    ensure!(
        interaction_slots(airs) <= 1024 && max_log <= 19,
        "recheck the J0 stock event bound"
    );
    if let Some(arg) = std::env::args().nth(1) {
        if arg == "--link" {
            return link::export(&first, false);
        }
        if arg == "--link-samples" {
            return link::export(&first, true);
        }
        if arg == "--root-samples" {
            return root_samples::export(&vlean_join::generated_pins(&first, &recursive)?);
        }
        if arg == "--recursive" || arg == "--recursive-samples" {
            return recursive_export(&first, &recursive, &pins, arg == "--recursive-samples");
        }
        ensure!(arg == "--samples", "unknown argument {arg}");
        return samples(airs, params.l_skip, max_log, 1);
    }
    let max_height = 1u64 << max_log;
    for limit in &vk.inner.trace_height_constraints {
        ensure!(
            limit.coefficients.len() == airs.len()
                && limit
                    .coefficients
                    .iter()
                    .map(|&c| u64::from(c))
                    .sum::<u64>()
                    .checked_mul(max_height)
                    .is_some(),
            "unsupported height constraint"
        );
    }

    let mut out = String::new();
    writeln!(out, "/- Generated by `cargo run --locked --release --quiet -p vlean-join --example export_j0_vk`. -/\nimport Spec.Swirl.Expr\n\nset_option autoImplicit false\nnamespace VLean.J0.Generated\nopen VLean.Swirl\n")?;
    writeln!(out, "/-- Production J0 VK pre-hash, for identifying the exported key. -/\ndef vkPreHash : Array F := #{:?}\n", vlean_hash::to_u32s(&vk.pre_hash))?;
    for bus in BUSES {
        writeln!(out, "def {} : Nat := {}", bus.name, bus.index)?;
    }
    let node_header = vlean_hash::header(vlean_hash::tag::NODE, &[])?;
    let empty_header = vlean_hash::header(vlean_hash::tag::EMPTY, &[])?;
    let seeds = setup_seeds()?;
    writeln!(out, "\n/-- The right inputs to the two setup compressions with left input zero. -/\ndef nodeHeader : Array F := #{:?}\ndef emptyHeader : Array F := #{:?}", vlean_hash::to_u32s(&node_header), vlean_hash::to_u32s(&empty_header))?;
    let concrete = [
        vlean_hash::to_u32s(&seeds[0]),
        vlean_hash::to_u32s(&seeds[1]),
    ]
    .concat();
    writeln!(out, "\n/-- Production values for the setup slots. Ideal setup recomputes these slots. -/\ndef concreteSetup : Array F := #{concrete:?}\n")?;

    writeln!(out, "def shapes : List AirShape := [")?;
    for (i, a) in airs.iter().enumerate() {
        let w = &a.params.width;
        let expected_arity = join_arity(i);
        ensure!(
            a.preprocessed_data.is_none()
                && w.preprocessed.is_none()
                && w.cached_mains.len() == usize::from(i == 3)
                && w.cached_mains.iter().all(|&x| x > 0)
                && w.common_main > 0,
            "unsupported J0 commitment shape at AIR {i}"
        );
        ensure!(
            a.params.num_public_values == expected_arity && a.is_required == (i < 42),
            "unexpected J0 public value or omission layout at AIR {i}"
        );
        let comma = if i + 1 == airs.len() { "]" } else { "," };
        writeln!(
            out,
            "  ⟨{}, {}, {:?}, {}, {}⟩{comma} -- {i} {}",
            a.is_required,
            w.common_main,
            w.cached_mains,
            a.params.num_public_values,
            a.params.need_rot,
            pk.per_air[i].air_name
        )?;
    }
    writeln!(out)?;
    let boundary = check_registers(airs)?;
    check_ranges(airs, &MODELED)?;
    writeln!(out, "/-- AIR, slot, bus, arity, height weight and whether the count root is negated. -/\ndef boundaryRegisters : List (Nat × Nat × Nat × Nat × Nat × Bool) := [")?;
    for (j, &(air, slot, bus, arity, weight, negated)) in boundary.iter().enumerate() {
        let comma = if j + 1 == boundary.len() { "]" } else { "," };
        writeln!(
            out,
            "  ({air}, {slot}, {bus}, {arity}, {weight}, {negated}){comma}"
        )?;
    }
    writeln!(out)?;
    for i in MODELED {
        render_air(&mut out, i, &airs[i], &seeds).wrap_err_with(|| format!("AIR {i}"))?;
    }

    let modeled = MODELED.map(|i| format!("air{i}")).join(", ");
    writeln!(out, "def circuit : Circuit where\n  shapes := shapes\n  airs := [{modeled}]\n  skipLog := {}\n  maxLog := {max_log}\n  maxStackWidth := {}\n  limits := [", params.l_skip, params.w_stack)?;
    for (i, limit) in vk.inner.trace_height_constraints.iter().enumerate() {
        let comma = if i + 1 == vk.inner.trace_height_constraints.len() {
            "]"
        } else {
            ","
        };
        writeln!(
            out,
            "    ⟨{:?}, {}⟩{comma}",
            limit.coefficients, limit.threshold
        )?;
    }
    writeln!(out, "\nend VLean.J0.Generated")?;
    std::io::stdout().lock().write_all(out.as_bytes())?;
    Ok(())
}
