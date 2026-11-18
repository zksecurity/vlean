//! The naive kernel circuit. A proof states that the exported cores
//! are valid conditional on the imported cores and the configured primitives.
mod air;
mod axiom;
mod boundary;
mod hash_air;
mod hash_witness;
mod literal;
mod normalize;
mod rule;
mod store;
mod witness;

#[cfg(test)]
mod tests;

use std::sync::Arc;

use openvm_poseidon2_air::{Poseidon2Config, Poseidon2SubChip};
use openvm_stark_backend::{
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    AirRef, StarkEngine,
};
use vlean_hash::F;
use vlean_spike::{
    kernel::airs::{kernel_poseidon2_air, RangeAir},
    Engine, SC,
};

use air::{Bus, Spec};

/// Index of each required public-value AIR in the verifying key.
pub const IMPORTS_AIR: usize = 2;
pub const EXPORTS_AIR: usize = 3;
pub const PRIMS_AIR: usize = 4;

/// Exclusive bound on IDs, ranks and the natural fields of the native circuit.
pub const INTEGER_LIMIT: u32 = 1 << 28;

pub struct KernelCircuit {
    specs: Vec<Arc<Spec>>,
    poseidon: Poseidon2SubChip<F, 1>,
}

impl Default for KernelCircuit {
    fn default() -> Self {
        Self::new()
    }
}

impl KernelCircuit {
    pub fn new() -> Self {
        use store::*;
        let mut specs = vec![
            boundary::imports_air(),
            boundary::exports_air(),
            boundary::prims(),
            boundary::export_leaf(),
            boundary::export_node(),
            boundary::powers(),
            boundary::recursor_chain(),
            level_air(),
            array_air(false),
            array_air(true),
            slot_air(),
            rule::abstraction_scope_air(),
            axiom::set_air(),
            axiom::prefix_air(),
            axiom::singleton_air(),
            axiom::union_air(),
            axiom::subset_air(),
            hash_air::level_list(),
            hash_air::digest_claim("digest", Bus::ExprHash),
            hash_air::digest_claim("ldigest", Bus::LevelHash),
            hash_air::digest_claim("ladigest", Bus::LevelsHash),
        ];
        specs.extend((0..4).map(expression_air));
        specs.extend((AXIOM..=REC).map(boundary::import_opening));
        specs.extend([BVAR, SORT, CONST, APP, LAM, PI, LET, PROJ].map(hash_air::expression_hash));
        specs.extend([ZERO, PARAM, SUCC, MAX, IMAX].map(hash_air::level_hash));
        specs.extend(hash_air::block_hash_airs());
        specs.extend([literal::literal_hash(), literal::literal_chunk()]);
        specs.extend(
            vlean_cert::schema::catalog()
                .rules
                .iter()
                .filter(|schema| !schema.reference_only)
                .filter_map(rule::build),
        );
        specs.extend(rule::admission_airs());
        specs.push(rule::admission_spans());
        Self {
            specs: specs.into_iter().map(Arc::new).collect(),
            poseidon: Poseidon2SubChip::new(Poseidon2Config::default().constants),
        }
    }

    pub fn airs(&self) -> Vec<AirRef<SC>> {
        let mut airs: Vec<AirRef<SC>> = vec![
            Arc::new(RangeAir { bits: 16 }),
            Arc::new(kernel_poseidon2_air(self.poseidon.air.clone())),
        ];
        airs.extend(self.specs.iter().cloned().map(|spec| spec as AirRef<SC>));
        airs
    }

    pub fn air_name(&self, index: usize) -> Option<&str> {
        match index {
            0 => Some("range16"),
            1 => Some("poseidon2"),
            index => self.specs.get(index - 2).map(|s| s.name.as_str()),
        }
    }

    /// Build proving traces from a certificate and this circuit's verifying key.
    /// The execution of the AIR constraints remains the validity check.
    pub fn traces(
        &self,
        certificate: &vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<vlean_spike::interactions::Traces> {
        if let Some(row) = certificate.rules.iter().find(|row| {
            vlean_cert::schema::catalog()
                .rule(&row.rule)
                .is_some_and(|schema| schema.reference_only)
        }) {
            eyre::bail!(
                "certificate rule {} requires the reference checker",
                row.rule
            );
        }
        let (traces, missing) = witness::build(self, certificate, vk)?;
        eyre::ensure!(
            missing.is_empty(),
            "{} lookup messages are missing a provider; first missing bus {:?}",
            missing.len(),
            missing.keys().map(|(bus, _)| *bus).min(),
        );
        Ok(traces)
    }

    pub fn keygen(
        &self,
        engine: &Engine,
    ) -> (MultiStarkProvingKey<SC>, MultiStarkVerifyingKey<SC>) {
        let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
        for (index, air) in self.airs().into_iter().enumerate() {
            if matches!(index, 0 | IMPORTS_AIR | EXPORTS_AIR | PRIMS_AIR) {
                builder.add_required_air(air);
            } else {
                builder.add_air(air);
            }
        }
        let pk = builder.generate_pk().expect("kernel AIR constraints");
        let vk = pk.get_vk();
        (pk, vk)
    }
}
