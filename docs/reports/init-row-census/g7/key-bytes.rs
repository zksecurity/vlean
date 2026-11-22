//! Serialize the four production proving keys and their verifying keys.
use eyre::Result;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use std::{fs, path::PathBuf, sync::Arc};
use vlean_spike::Engine;

fn main() -> Result<()> {
    let out = PathBuf::from(std::env::args_os().nth(1).expect("key output directory"));
    let (kernel, vk) = vlean_circuit::KernelCircuit::new()
        .keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let link = vlean_link::LinkProver::new(Arc::new(vk))?;
    let (first, recursive) = vlean_join::generate_keys()?;
    for (name, pk) in [("K", &kernel), ("L", &link.pk),
                       ("J0", first.proving_key()), ("J",recursive.proving_key())] {
        fs::write(out.join(format!("{name}.pk")), bincode::serialize(pk)?)?;
        fs::write(out.join(format!("{name}.vk")), bincode::serialize(&pk.get_vk())?)?;
    }
    Ok(())
}
