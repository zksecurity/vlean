//! Built as an example in a disposable copy of vlean-join by check_k_provenance.py.
use std::{
    env,
    fs::File,
    io::{BufReader, BufWriter},
};

use eyre::{ensure, eyre, Result};
use openvm_stark_backend::{
    air_builders::symbolic::SymbolicExpressionNode as Node, keygen::types::MultiStarkVerifyingKey,
    StarkEngine,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeCharacteristicRing;
use vlean_circuit::{Engine, KernelCircuit, SC};
use vlean_hash::F;

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let kernel = KernelCircuit::new();
    let (_, actual) = kernel.keygen(&Engine::new(app_params_with_100_bits_security(24)));
    match args.as_slice() {
        [mode, snapshot] if mode == "record" => {
            bincode::serialize_into(BufWriter::new(File::create(snapshot)?), &actual)?;
            Ok(())
        }
        [mode, snapshot, substitutions] if mode == "compare" => {
            let expected = bincode::deserialize_from(BufReader::new(File::open(snapshot)?))?;
            compare(expected, actual, &std::fs::read_to_string(substitutions)?)
        }
        _ => Err(eyre!(
            "usage: compare_vk record VK | compare VK SUBSTITUTIONS"
        )),
    }
}

fn compare(
    mut expected: MultiStarkVerifyingKey<SC>,
    actual: MultiStarkVerifyingKey<SC>,
    substitutions: &str,
) -> Result<()> {
    let mut slot_count = 0;
    for line in substitutions.lines() {
        let values = line
            .split_whitespace()
            .map(str::parse::<u32>)
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let [air, index, concrete, tagged]: [u32; 4] = values
            .try_into()
            .map_err(|_| eyre!("bad substitution: {line}"))?;
        let nodes = &mut expected.inner.per_air[air as usize]
            .symbolic_constraints
            .constraints
            .nodes;
        let node = nodes
            .get_mut(index as usize)
            .ok_or_else(|| eyre!("bad node: {line}"))?;
        ensure!(
            *node == Node::Constant(F::from_u32(concrete)),
            "incorrect concrete slot AIR {air} node {index}: {node:?}"
        );
        *node = Node::Constant(F::from_u32(tagged));
        slot_count += 1;
    }

    let airs = &expected.inner.per_air;
    ensure!(
        airs.len() == 256 && airs.len() == actual.inner.per_air.len(),
        "AIR count changed"
    );
    let mut nodes = 0;
    let mut roots = 0;
    let mut interactions = 0;
    for (air, (expected, actual)) in airs.iter().zip(&actual.inner.per_air).enumerate() {
        let left = &expected.symbolic_constraints;
        let right = &actual.symbolic_constraints;
        for (i, (a, b)) in left
            .constraints
            .nodes
            .iter()
            .zip(&right.constraints.nodes)
            .enumerate()
        {
            ensure!(
                a == b,
                "AIR {air} node {i}: expected {a:?}, tagged rebuild produced {b:?}"
            );
        }
        ensure!(
            left.constraints.nodes.len() == right.constraints.nodes.len(),
            "AIR {air} node count changed"
        );
        ensure!(
            left.constraints.constraint_idx == right.constraints.constraint_idx,
            "AIR {air} constraint roots changed"
        );
        ensure!(
            left.interactions == right.interactions,
            "AIR {air} interactions changed"
        );
        ensure!(
            bincode::serialize(expected)? == bincode::serialize(actual)?,
            "AIR {air} key metadata changed"
        );
        nodes += left.constraints.nodes.len();
        roots += left.constraints.constraint_idx.len();
        interactions += left.interactions.len();
    }
    // The pre-hash commits to coefficient values and is expected to change.
    ensure!(
        bincode::serialize(&expected.inner)? == bincode::serialize(&actual.inner)?,
        "K key parameters or height limits changed"
    );
    println!("Matched {slot_count} slots, {nodes} nodes, {roots} roots and {interactions} interactions across {} AIRs", airs.len());
    Ok(())
}
