//! Emit the locally generated pins and key-specific security terms.
use eyre::Result;
use openvm_stark_backend::{soundness::SoundnessCalculator, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use openvm_verify_stark_host::pvs::VkCommit;
use serde_json::json;
use std::sync::Arc;
use vlean_spike::{Engine, F};
fn main() -> Result<()> {
    let (_, vk) = vlean_circuit::KernelCircuit::new()
        .keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let vk = Arc::new(vk);
    let (first, recursive) = vlean_join::generate_keys(vk.clone())?;
    let link = vlean_link::LinkProver::new(vk)?;
    let pins = vlean_join::expected_keys(&link, &first, &recursive)?;
    let pair = |p: VkCommit<F>| json!({"cache":vlean_hash::to_u32s(&p.cached_commit),"pre_hash":vlean_hash::to_u32s(&p.vk_pre_hash)});
    let terms = |key: &vlean_join::JoinKey| {
        let s = SoundnessCalculator::calculate_from_vk(&key.proving_key().get_vk());
        json!({"logup":s.logup_bits,"gkr_sumcheck":s.gkr_sumcheck_bits,"gkr_batching":s.gkr_batching_bits,"zerocheck":s.zerocheck_sumcheck_bits,"constraint_batching":s.constraint_batching_bits,"stacked_reduction":s.stacked_reduction_bits,"whir":s.whir_bits,"whir_ood":s.whir_details.ood_rbr_bits,"total":s.total_bits})
    };
    let inventory = |key: &vlean_join::JoinKey| {
        key.proving_key()
            .per_air
            .iter()
            .map(|a| {
                let v = &a.vk;
                [
                    v.params.width.total_width(),
                    v.num_interactions(),
                    v.symbolic_constraints.constraints.constraint_idx.len(),
                ]
            })
            .collect::<Vec<_>>()
    };
    let dag_rows = |vk: vlean_join::Vk| -> usize {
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
    println!(
        "{}",
        serde_json::to_string_pretty(
            &json!({"cached_expression_rows":{"L":dag_rows(link.pk.get_vk()),"J0":dag_rows(first.proving_key().get_vk()),"J":dag_rows(recursive.proving_key().get_vk())},"K":pair(pins.kernel),"L":pair(pins.link),"J0":pair(pins.join_for_link),"J":pair(pins.join_recursive),"J0_bits":terms(&first),"J_bits":terms(&recursive),"J0_inventory":inventory(&first),"J_inventory":inventory(&recursive)})
        )?
    );
    Ok(())
}
