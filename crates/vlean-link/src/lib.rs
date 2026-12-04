//! Recursive verification of a kernel proof and its ordered batch boundary.
//!
//! This crate holds the constraints and the key only. `vlean-prove` builds the witness and the
//! proof from the row layouts of [`air`].
pub mod air;
use air::*;
use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::{
    bus::PvsAirConsistencyBus,
    unset::UnsetPvsAir,
    verifier::{VerifierDeferralConfig, VerifierPvsAir},
    VerifierCircuitType,
};
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::system::{
    AggregationSubCircuit, VerifierConfig, VerifierSubCircuit, VerifierTraceGen,
};
use openvm_stark_backend::{
    interaction::PermutationCheckBus,
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    prover::CommittedTraceData,
    AirRef, StarkEngine,
};
use openvm_stark_sdk::config::leaf_params_with_100_bits_security;
use openvm_verify_stark_host::pvs::VkCommit;
use std::sync::Arc;
use vlean_circuit::{Engine, SC};
use vlean_hash::{Digest, F};

type PB = CpuBackend<SC>;

/// The recursion verifier of an aggregation layer whose nodes have at most two children.
pub type SubCircuit = VerifierSubCircuit<2>;

/// The AIRs of an aggregation layer: `head` at index 0, `statement` at 1, the stock
/// `UnsetPvsAir` at 2, then the AIRs of `sub`. `VerifierPvsAir` hardcodes its own index 0 and
/// the index 3 of the child's constraint-evaluation AIR, so exactly three AIRs precede `sub`.
pub fn layer_airs(sub: &SubCircuit, head: AirRef<SC>, statement: AirRef<SC>) -> Vec<AirRef<SC>> {
    let unset: AirRef<SC> = Arc::new(UnsetPvsAir {
        public_values_bus: sub.bus_inventory().public_values_bus,
        pvs_air_consistency_bus: PvsAirConsistencyBus::new(sub.next_bus_idx()),
        air_idx: 0,
        num_pvs: 0,
        def_flag: 0,
    });
    [head, statement, unset]
        .into_iter()
        .chain(sub.airs::<SC>())
        .collect()
}
fn generator(sub: &SubCircuit) -> &impl VerifierTraceGen<PB, SC, ()> {
    sub
}

/// One step of a Merkle path, from a node to its parent.
#[derive(Clone, Copy, Debug)]
pub struct Level {
    pub sibling: Digest,
    pub current_on_right: bool,
}

/// The leaf-preset link circuit specialized to a trusted K verifying key.
pub struct LinkKey {
    sub: Arc<SubCircuit>,
    pk: MultiStarkProvingKey<SC>,
    soundness_bits: f64,
    kernel: Arc<MultiStarkVerifyingKey<SC>>,
    cache: CommittedTraceData<PB>,
}

pub fn buses(sub: &SubCircuit) -> Buses {
    let inventory = sub.bus_inventory();
    let base = sub.next_bus_idx();
    Buses {
        consistency: PvsAirConsistencyBus::new(base),
        pv: inventory.public_values_bus,
        range: inventory.range_checker_bus,
        power: inventory.power_checker_bus,
        compress: inventory.poseidon2_compress_bus,
        end: PermutationCheckBus::new(base + 1),
        path: PermutationCheckBus::new(base + 2),
        tree: PermutationCheckBus::new(base + 3),
        double: PermutationCheckBus::new(base + 4),
    }
}

/// Single path table with the Path bus at next_bus_idx() + 2.
pub fn path_air(sub: &SubCircuit) -> AirRef<SC> {
    Arc::new(PathAir(buses(sub)))
}

pub fn double_path_air(sub: &SubCircuit) -> AirRef<SC> {
    Arc::new(DoubleAir(buses(sub)))
}

pub fn airs(sub: &SubCircuit) -> Vec<AirRef<SC>> {
    let buses = buses(sub);
    let stock = sub.bus_inventory();
    let head = Arc::new(VerifierPvsAir {
        public_values_bus: stock.public_values_bus,
        cached_commit_bus: stock.cached_commit_bus,
        pre_hash_bus: stock.pre_hash_bus,
        range_bus: stock.range_checker_bus,
        pvs_air_consistency_bus: buses.consistency,
        deferral_config: VerifierDeferralConfig::Disabled,
        verifier_type: VerifierCircuitType::Leaf,
    });
    let mut airs = layer_airs(sub, head, Arc::new(StatementAir(buses)));
    let boundary: [AirRef<SC>; 5] = [
        Arc::new(ImportAir(buses)),
        Arc::new(PathAir(buses)),
        Arc::new(LeafAir(buses)),
        Arc::new(BranchAir(buses)),
        Arc::new(DoubleAir(buses)),
    ];
    airs.extend(boundary);
    airs
}
impl LinkKey {
    pub fn new(kernel: Arc<MultiStarkVerifyingKey<SC>>) -> Result<Self> {
        let kernel_bits =
            openvm_stark_backend::soundness::SoundnessCalculator::calculate_from_vk(&kernel)
                .total_bits;
        ensure!(
            kernel_bits >= 100.0,
            "kernel soundness {kernel_bits} below 100 bits"
        );
        let child = &kernel.inner.per_air;
        ensure!(
            child.len() > vlean_circuit::EXPORTS_AIR,
            "missing kernel boundary"
        );
        for (i, a) in child.iter().enumerate() {
            let boundary = matches!(i, vlean_circuit::IMPORTS_AIR | vlean_circuit::EXPORTS_AIR);
            ensure!(
                a.params.num_public_values == if boundary { 8 } else { 0 }
                    && (!boundary || a.is_required),
                "unexpected kernel PV layout at AIR {i}"
            );
            ensure!(
                a.params.width.cached_mains.is_empty(),
                "kernel cached main at AIR {i}"
            );
        }
        let sub = SubCircuit::new_with_options(
            kernel.clone(),
            VerifierConfig {
                continuations_enabled: true,
                ..Default::default()
            },
        );
        let engine = Engine::new(leaf_params_with_100_bits_security());
        let cache = generator(&sub).commit_child_vk(&engine, &kernel);
        let sub = Arc::new(sub);
        let mut kb = MultiStarkKeygenBuilder::new(engine.config().clone());
        let tables = airs(&sub);
        ensure!(tables.len() == 47, "unexpected recursion AIR inventory");
        for (i, a) in tables.into_iter().enumerate() {
            if i < 42 {
                kb.add_required_air(a);
            } else {
                kb.add_air(a);
            }
        }
        let pk = kb.generate_pk()?;
        let mut columns = 0;
        for (i, a) in pk.per_air.iter().enumerate() {
            let k = &a.vk;
            ensure!(
                k.params.num_public_values
                    == match i {
                        0 => 66,
                        1 => 16,
                        _ => 0,
                    }
                    && k.is_required == (i < 42)
                    && k.params.width.cached_mains.len() == usize::from(i == 3)
                    && k.params.width.preprocessed.is_none(),
                "unexpected link PV, presence or commitment layout at AIR {i}"
            );
            columns += k.params.width.total_width();
            let constraints = &k.symbolic_constraints;
            ensure!(
                constraints.interactions.len() <= 100
                    && constraints.constraints.constraint_idx.len() <= 1000,
                "AIR {i} exceeds leaf inventory bounds"
            );
            let limit = if i == 1 || i >= 42 { 3 } else { 4 };
            ensure!(
                k.max_constraint_degree <= limit,
                "AIR {i} exceeds degree {limit}"
            );
            ensure!(
                constraints
                    .interactions
                    .iter()
                    .all(|x| x.message.len() <= 127
                        && x.count_weight <= 1
                        && (limit != 3 || x.count_weight == 1)),
                "AIR {i} exceeds interaction bounds"
            );
        }
        ensure!(columns <= 2000, "leaf column budget exceeded");
        let soundness_bits =
            openvm_stark_backend::soundness::SoundnessCalculator::calculate_from_vk(&pk.get_vk())
                .total_bits;
        ensure!(
            soundness_bits >= 100.0,
            "link key falls below the 100-bit target"
        );
        Ok(Self {
            sub,
            pk,
            soundness_bits,
            kernel,
            cache,
        })
    }
    pub fn proving_key(&self) -> &MultiStarkProvingKey<SC> {
        &self.pk
    }
    pub fn soundness_bits(&self) -> f64 {
        self.soundness_bits
    }
    pub fn sub(&self) -> &Arc<SubCircuit> {
        &self.sub
    }
    /// The K verifying key this link verifies.
    pub fn kernel(&self) -> &Arc<MultiStarkVerifyingKey<SC>> {
        &self.kernel
    }
    /// The committed K verifying key, whose commitment is pinned by `kernel_pin`.
    pub fn kernel_commitment(&self) -> &CommittedTraceData<PB> {
        &self.cache
    }
    pub fn kernel_pin(&self) -> VkCommit<F> {
        VkCommit {
            cached_commit: self.cache.commitment,
            vk_pre_hash: self.kernel.pre_hash,
        }
    }
}
