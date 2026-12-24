//! The production link. Keep VerifierPvsAir in the local trace because it
//! provides the consistency tuple consumed by StatementAir and UnsetPvsAir.
use super::*;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use vlean_circuit::{Engine, KernelCircuit, EXPORTS_AIR, IMPORTS_AIR};
use vlean_hash::tag;
use vlean_link::air::Statement;

const LOCAL: [usize; 10] = [0, 1, 2, 21, 40, 42, 43, 44, 45, 46];
const END: Bus = Bus {
    name: "endBus",
    index: 81,
    arity: 16,
};
const TREE: Bus = Bus {
    name: "treeBus",
    index: 83,
    arity: 18,
};
const PORTS: &[&Bus] = &[
    &COMPRESS,
    &PV,
    &RANGE,
    &POWER,
    &CACHE,
    &PRE_HASH,
    &CONSISTENCY,
    &END,
    &PATH,
    &TREE,
    &DOUBLE,
];

// The first two digests have the same slots as in the two join circuits.
const TAGS: [u32; 6] = [
    tag::NODE,
    tag::EMPTY,
    tag::CORE,
    tag::LEAF,
    tag::EXPORT_NODE,
    tag::EXPORT_EMPTY,
];

fn seed_index(tag: u32) -> usize {
    TAGS.iter().position(|&t| t == tag).unwrap() * 8
}

fn setup(air: usize, key: &AirKey, uses: &[usize], seeds: &[Digest]) -> Result<Vec<Option<usize>>> {
    let d = &key.symbolic_constraints;
    let nodes = &d.constraints.nodes;
    let mut params = vec![None; nodes.len()];
    let mut expected = vec![0; nodes.len()];
    let mut mark = |index: usize, tag: u32, limb: usize, count: usize| -> Result<()> {
        let start = seed_index(tag);
        let slot = start + limb;
        ensure!(
            nodes[index] == Node::Constant(seeds[start / 8][limb])
                && params[index].is_none_or(|old| old == slot),
            "AIR {air} expected tag {tag} limb {limb} at node {index}"
        );
        expected[index] += count;
        params[index] = Some(slot);
        Ok(())
    };
    // These are the only compression requests with a precomputed left input.
    let starts: &[(usize, u32)] = match air {
        1 => &[(22, tag::NODE)],
        42 => &[(2, tag::LEAF)],
        43 => &[(2, tag::NODE)],
        44 => &[(0, tag::CORE), (3, tag::LEAF)],
        45 => &[(14, tag::EXPORT_NODE), (16, tag::NODE)],
        46 => &[(2, tag::NODE), (4, tag::NODE)],
        _ => &[],
    };
    let mut subtractions = std::collections::BTreeSet::new();
    for &(slot, tag) in starts {
        let reg = &d.interactions[slot];
        ensure!(
            reg.bus_index == COMPRESS.index && reg.message.len() == 24,
            "AIR {air} slot {slot} is not a compression"
        );
        for limb in 0..8 {
            let index = reg.message[limb];
            let sub = reg.message[16 + limb];
            ensure!(
                matches!(nodes[sub],Node::Sub{right_idx,..} if right_idx == index),
                "AIR {air} slot {slot} lacks feed-forward subtraction"
            );
            mark(index, tag, limb, 1 + usize::from(subtractions.insert(sub)))?;
        }
    }
    if air == 1 {
        for (start, tag) in [
            (offset_of!(Statement<u8>, exports), tag::EXPORT_EMPTY),
            (offset_of!(Statement<u8>, subtree), tag::EMPTY),
        ] {
            for limb in 0..8 {
                let index = d
                    .constraints
                    .constraint_idx
                    .iter()
                    .find_map(|&root| {
                        let Node::Mul {
                            left_idx: gate,
                            right_idx: eq,
                            ..
                        } = nodes[root]
                        else {
                            return None;
                        };
                        let Node::Sub {
                            left_idx: v,
                            right_idx: b,
                            ..
                        } = nodes[gate]
                        else {
                            return None;
                        };
                        let Node::Sub {
                            left_idx: col,
                            right_idx: literal,
                            ..
                        } = nodes[eq]
                        else {
                            return None;
                        };
                        (is_cur(&nodes[v], offset_of!(Statement<u8>, v))
                            && is_cur(&nodes[b], offset_of!(Statement<u8>, b))
                            && is_cur(&nodes[col], start + limb))
                        .then_some(literal)
                    })
                    .ok_or_else(|| eyre!("missing empty case for tag {tag} limb {limb}"))?;
                mark(index, tag, limb, 1)?;
            }
        }
    }
    for (index, node) in nodes.iter().enumerate() {
        if let Node::Constant(x) = node {
            if seeds.iter().any(|seed| seed.contains(x)) {
                ensure!(
                    params[index].is_some() && expected[index] == uses[index],
                    "unexpected use of setup constant at AIR {air} node {index}"
                );
            }
        }
    }
    Ok(params)
}

pub(super) fn export(first: &vlean_join::JoinKey) -> Result<()> {
    let vk = first.child();
    let airs = &vk.inner.per_air;
    let params = &vk.inner.params;
    let max_log = params.log_stacked_height();
    ensure!(
        airs.len() == 47 && params.l_skip <= max_log && max_log < 32,
        "unexpected link shape"
    );
    // Match the exact child DAG, including the inventory of public variable reads.
    let (_, kernel) =
        KernelCircuit::new().keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let link = vlean_link::LinkKey::new(std::sync::Arc::new(kernel))?;
    ensure!(
        bincode::serialize(&link.proving_key().get_vk())? == bincode::serialize(vk.as_ref())?,
        "link VK differs from the one consumed by J0"
    );
    check_child_values(&link.kernel().inner.per_air, |i| {
        if matches!(i, IMPORTS_AIR | EXPORTS_AIR) {
            8
        } else {
            0
        }
    })?;

    // Check *all* shared registers, including the two additional link buses.
    // The omitted AIRs must have the same cut as the inspected J0 verifier.
    let regs = registers(airs, &LOCAL, PORTS)?;
    let boundary: Vec<_> = regs
        .iter()
        .copied()
        .filter(|r| !LOCAL.contains(&r.0))
        .collect();
    ensure!(
        boundary == check_registers(&first.proving_key().get_vk().inner.per_air)?,
        "link verifier has a different register inventory"
    );
    for &(air, _, index, arity, _, _) in &regs {
        ensure!(
            PORTS
                .iter()
                .any(|bus| bus.index == index && bus.arity == arity),
            "unknown bus or arity at AIR {air}, bus {index}"
        );
    }
    check_ranges(airs, &LOCAL)?;
    let stock_slots = boundary
        .iter()
        .filter(|r| [COMPRESS.index, RANGE.index, POWER.index].contains(&r.2))
        .count();
    let bound = (stock_slots as u64) << max_log;
    ensure!(
        bound < u64::from(F::ORDER_U32),
        "recheck the link lookup bound"
    );

    let mut out = String::new();
    writeln!(out, "/- Generated by `cargo run --locked --release --quiet -p vlean-join --example export_j0_vk -- --link`. -/\nimport Spec.EndToEnd.Oracle\nimport Spec.Swirl.Recursive\n\nset_option autoImplicit false\nnamespace VLean.L.Generated\nopen VLean.Swirl VLean.EndToEnd\n")?;
    for bus in PORTS {
        writeln!(out, "def {} : Nat := {}", bus.name, bus.index)?;
    }
    let seeds = TAGS
        .map(|tag| vlean_hash::hash_tagged(tag, &[], &[]))
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    writeln!(
        out,
        "\n/-- NODE, EMPTY, CORE, LEAF, EXPORT_NODE and EXPORT_EMPTY, in AIR parameter order. -/"
    )?;
    writeln!(
        out,
        "def setupParams (node empty : Digest) : OracleComp forwardSpec (Array F) := do"
    )?;
    writeln!(out, "  let mut params := node.toArray ++ empty.toArray")?;
    for &tag in &TAGS[2..] {
        writeln!(out, "  params := params ++ (← header {tag}).toArray")?;
    }
    writeln!(out, "  return params\n")?;
    writeln!(out, "def shapes : List AirShape := [")?;
    for (i, a) in airs.iter().enumerate() {
        let w = &a.params.width;
        ensure!(
            a.preprocessed_data.is_none()
                && w.preprocessed.is_none()
                && w.cached_mains.len() == usize::from(i == 3)
                && w.cached_mains.iter().all(|&x| x > 0)
                && w.common_main > 0
                && a.params.num_public_values == join_arity(i)
                && a.is_required == (i < 42),
            "unsupported link shape at AIR {i}"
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
            link.proving_key().per_air[i].air_name
        )?;
    }
    writeln!(out)?;
    for i in LOCAL {
        render_air_with(&mut out, i, &airs[i], PORTS, |uses| {
            setup(i, &airs[i], uses, &seeds)
        })?;
    }
    let modeled = LOCAL.map(|i| format!("air{i}")).join(", ");
    writeln!(out, "def circuit : Circuit where\n  shapes := shapes\n  airs := [{modeled}]\n  skipLog := {}\n  maxLog := {max_log}\n  maxStackWidth := {}\n  limits := [", params.l_skip, params.w_stack)?;
    let limits = &vk.inner.trace_height_constraints;
    for (i, limit) in limits.iter().enumerate() {
        ensure!(
            limit.coefficients.len() == airs.len(),
            "malformed height limit"
        );
        if i > 0 {
            writeln!(out, ",")?;
        }
        write!(out, "    ⟨{:?}, {}⟩", limit.coefficients, limit.threshold)?;
    }
    writeln!(out, "]\n")?;
    writeln!(out, "def recursiveCircuit : RecursiveCircuit where\n  circuit := circuit\n  compressBus := compressBus\n  stockLimit := {stock_slots} * 2^{max_log}\n  pvBus := pvBus\n  preHashBus := preHashBus\n  cachePort := none\n  lookupBuses := [rangeBus, powerBus]\n\nend VLean.L.Generated")?;
    std::io::stdout().lock().write_all(out.as_bytes())?;
    Ok(())
}
