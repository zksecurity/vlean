use eyre::{ensure, Result};
use openvm_stark_backend::{
    keygen::types::MultiStarkVerifyingKey, test_utils::test_system_params_small, StarkEngine,
};
use vlean_circuit::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, PRIMS_AIR};
use vlean_refcheck::CheckedBatch;
use vlean_spike::{kernel::circuit::proving_ctx, Engine, SC};

pub struct Debugger(Engine, KernelCircuit, MultiStarkVerifyingKey<SC>);
impl Debugger {
    pub fn new() -> Self {
        let engine = Engine::new(test_system_params_small(2, 17, 3));
        let circuit = KernelCircuit::new();
        let (_, vk) = circuit.keygen(&engine);
        Self(engine, circuit, vk)
    }
    pub fn check(&self, cert: &vlean_cert::Certificate, batch: &CheckedBatch) -> Result<()> {
        let traces = self.1.traces(cert, &self.2)?;
        self.0.debug(&self.1.airs(), &proving_ctx(&traces));
        for (id, expected) in [
            (IMPORTS_AIR, batch.import_chain),
            (EXPORTS_AIR, batch.export_root),
            (PRIMS_AIR, batch.prims),
        ] {
            ensure!(
                traces[id].as_ref().unwrap().public_values == vlean_hash::from_u32s(expected),
                "AIR public commitment mismatch at {id}"
            );
        }
        Ok(())
    }
}
