//! Emit the locally generated pins and key-specific security terms.
use eyre::Result;
use openvm_stark_backend::{soundness::SoundnessCalculator, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use openvm_verify_stark_host::pvs::VkCommit;
use serde_json::json;
use std::{collections::BTreeSet, sync::Arc};
use vlean_circuit::Engine;
use vlean_hash::F;
fn main() -> Result<()> {
    let (_, vk) = vlean_circuit::KernelCircuit::new()
        .keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let vk = Arc::new(vk);
    let (first, recursive) = vlean_join::generate_keys()?;
    let link = vlean_link::LinkKey::new(vk.clone())?;
    let pins = vlean_join::expected_keys(&link, &first, &recursive)?;
    let pair = |p: VkCommit<F>| json!({"cache":vlean_hash::to_u32s(&p.cached_commit),"pre_hash":vlean_hash::to_u32s(&p.vk_pre_hash)});
    let terms = |key: &vlean_join::Vk| {
        let s = SoundnessCalculator::calculate_from_vk(key);
        json!({"logup":s.logup_bits,"gkr_sumcheck":s.gkr_sumcheck_bits,"gkr_batching":s.gkr_batching_bits,"zerocheck":s.zerocheck_sumcheck_bits,"constraint_batching":s.constraint_batching_bits,"stacked_reduction":s.stacked_reduction_bits,"whir":s.whir_bits,"whir_ood":s.whir_details.ood_rbr_bits,"total":s.total_bits})
    };
    let inventory = |key: &vlean_join::Vk| {
        key.inner
            .per_air
            .iter()
            .map(|v| {
                [
                    v.params.width.total_width(),
                    v.num_interactions(),
                    v.symbolic_constraints.constraints.constraint_idx.len(),
                ]
            })
            .collect::<Vec<_>>()
    };
    let dag_rows = |vk: &vlean_join::Vk| -> usize {
        vk.inner
            .per_air
            .iter()
            .map(|a| {
                let d = &a.symbolic_constraints;
                a.unused_variables.len()
                    + d.constraints.nodes.len()
                    + d.interactions
                        .iter()
                        .map(|slot| slot.message.len() + 2)
                        .sum::<usize>()
            })
            .sum()
    };
    let kernel_buses: BTreeSet<_> = vk
        .inner
        .per_air
        .iter()
        .flat_map(|air| {
            air.symbolic_constraints
                .interactions
                .iter()
                .map(|slot| slot.bus_index)
        })
        .collect();
    let l = link.proving_key().get_vk();
    let j0 = first.proving_key().get_vk();
    let j = recursive.proving_key().get_vk();
    let report = json!({
        "cached_expression_rows": {"K":dag_rows(&vk), "L":dag_rows(&l), "J0":dag_rows(&j0), "J":dag_rows(&j)},
        "K": pair(pins.kernel),
        "L": pair(pins.link),
        "J0": pair(pins.join_for_link),
        "J": pair(pins.join_recursive),
        "K_bus_count": kernel_buses.len(),
        "K_bits": terms(&vk),
        "L_bits": terms(&l),
        "J0_bits": terms(&j0),
        "J_bits": terms(&j),
        "K_inventory": inventory(&vk),
        "L_inventory": inventory(&l),
        "J0_inventory": inventory(&j0),
        "J_inventory": inventory(&j)
    });
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}
