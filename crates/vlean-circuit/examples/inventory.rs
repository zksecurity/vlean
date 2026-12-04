//! Print the kernel AIR inventory: per AIR its main width, interactions and constraints, and the
//! members of every selector group (DESIGN.md sections 8.12 and 8.13).
//!
//! `cargo run --release -p vlean-circuit --example inventory`

use openvm_stark_backend::{soundness::SoundnessCalculator, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use vlean_circuit::Engine;
use vlean_circuit::KernelCircuit;

fn main() {
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine);
    let level = SoundnessCalculator::calculate_from_vk(&vk);
    println!(
        "app(24) key-specific soundness: {:.6} bits (WHIR shift/final {:.6}, query {:.6})",
        level.total_bits, level.whir_details.shift_rbr_bits, level.whir_details.query_bits
    );
    let per_air = &vk.inner.per_air;
    let stats = |i: usize| {
        let air = &per_air[i];
        (
            air.params.width.main_width(),
            air.symbolic_constraints.interactions.len(),
            air.symbolic_constraints.constraints.constraint_idx.len(),
        )
    };
    println!("index\tname\tcolumns\tinteractions\tconstraints\tmembers");
    for i in 0..per_air.len() {
        let (columns, interactions, constraints) = stats(i);
        let members = circuit
            .group_members(i)
            .map(|m| format!("{}: {}", m.len(), m.join(" ")))
            .unwrap_or_default();
        println!(
            "{i}\t{}\t{columns}\t{interactions}\t{constraints}\t{members}",
            circuit.air_name(i).unwrap()
        );
    }
    let all: Vec<_> = (0..per_air.len()).map(stats).collect();
    let groups = (0..per_air.len())
        .filter(|&i| circuit.group_members(i).is_some())
        .count();
    println!(
        "total: {} AIRs ({groups} groups), {} main columns, {} interactions, {} constraints",
        all.len(),
        all.iter().map(|s| s.0).sum::<usize>(),
        all.iter().map(|s| s.1).sum::<usize>(),
        all.iter().map(|s| s.2).sum::<usize>(),
    );
    println!(
        "per-AIR maxima: {} columns, {} interactions, {} constraints",
        all.iter().map(|s| s.0).max().unwrap(),
        all.iter().map(|s| s.1).max().unwrap(),
        all.iter().map(|s| s.2).max().unwrap(),
    );
}
