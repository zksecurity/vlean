use eyre::Result;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use std::sync::Arc;
use vlean_spike::Engine;
fn main() -> Result<()> {
    let (_, vk) = vlean_circuit::KernelCircuit::new()
        .keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let (first, recursive) = vlean_join::generate_keys(Arc::new(vk))?;
    for key in [first, recursive] {
        println!(
            "{} bits, pre-hash {:?}",
            key.soundness_bits,
            key.proving_key().vk_pre_hash
        );
    }
    Ok(())
}
