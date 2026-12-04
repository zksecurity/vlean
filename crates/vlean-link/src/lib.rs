//! Recursive verification of a kernel proof and its ordered batch boundary.
mod air;
mod trace;
use air::*;
use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::{
    bus::PvsAirConsistencyBus,
    unset::{self, UnsetPvsAir},
    verifier::{self, VerifierDeferralConfig, VerifierPvsAir},
    ProofsType, VerifierCircuitType,
};
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::system::{
    AggregationSubCircuit, CachedTraceCtx, VerifierConfig, VerifierExternalData,
    VerifierSubCircuit, VerifierTraceGen,
};
use openvm_stark_backend::{
    interaction::PermutationCheckBus,
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    proof::Proof,
    prover::{
        CommittedTraceData, DeviceDataTransporter, DeviceMultiStarkProvingKey, ProvingContext,
    },
    AirRef, StarkEngine,
};
use openvm_stark_sdk::config::{
    baby_bear_poseidon2::default_duplex_sponge_recorder, leaf_params_with_100_bits_security,
};
use openvm_verify_stark_host::pvs::VkCommit;
use std::sync::Arc;
pub use trace::{double_path_trace, item_paths, Boundary, Level, Opening, Requests};
use vlean_circuit::{Engine, SC};
use vlean_hash::F;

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

/// A leaf-preset prover specialized to a trusted K verifying key.
pub struct LinkProver {
    engine: Engine,
    sub: Arc<SubCircuit>,
    pub pk: MultiStarkProvingKey<SC>,
    pub soundness_bits: f64,
    device_pk: DeviceMultiStarkProvingKey<PB>,
    kernel: Arc<MultiStarkVerifyingKey<SC>>,
    cache: CommittedTraceData<PB>,
}

fn buses(sub: &SubCircuit) -> Buses {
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

fn airs(sub: &SubCircuit) -> Vec<AirRef<SC>> {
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
impl LinkProver {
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
        let device_pk = engine.device().transport_pk_to_device(&pk);
        Ok(Self {
            engine,
            sub,
            pk,
            soundness_bits,
            device_pk,
            kernel,
            cache,
        })
    }
    pub fn kernel_pin(&self) -> VkCommit<F> {
        VkCommit {
            cached_commit: self.cache.commitment,
            vk_pre_hash: self.kernel.pre_hash,
        }
    }
    pub fn proving_ctx(
        &self,
        proof: &Proof<SC>,
        boundary: &Boundary<'_>,
    ) -> Result<ProvingContext<PB>> {
        use std::borrow::Borrow;
        let (stmt, tables, mut req) = trace::traces(boundary)?;
        let row: &Statement<F> = stmt.common_main.values.as_slice().borrow();
        for (id, expected) in [
            (vlean_circuit::IMPORTS_AIR, row.imports),
            (vlean_circuit::EXPORTS_AIR, row.exports),
        ] {
            ensure!(
                proof
                    .public_values
                    .get(id)
                    .is_some_and(|p| p.as_slice() == expected),
                "boundary mismatch at kernel AIR {id}"
            );
        }
        let proofs = std::slice::from_ref(proof);
        let vp =
            verifier::generate_proving_ctx(proofs, ProofsType::Vm, true, self.kernel_pin(), false);
        req.compress.extend(vp.poseidon2_compress_inputs);
        req.bytes.extend(vp.range_check_inputs);
        let mut external = VerifierExternalData {
            poseidon2_compress_inputs: &req.compress,
            poseidon2_permute_inputs: &vp.poseidon2_permute_inputs,
            range_check_inputs: &req.bytes,
            power_check_inputs: &req.powers,
            required_heights: None,
            final_transcript_state: None,
        };
        let sub = generator(&self.sub)
            .generate_proving_ctxs(
                &self.kernel,
                CachedTraceCtx::PcsData(self.cache.clone()),
                proofs,
                &mut external,
                &(),
                default_duplex_sponge_recorder(),
            )
            .ok_or_else(|| eyre::eyre!("verifier trace generation failed"))?;
        let ctx = ProvingContext::new(
            [
                vp.air_proving_ctx,
                stmt,
                unset::generate_proving_ctx(&[], true),
            ]
            .into_iter()
            .chain(sub)
            .chain(tables)
            .enumerate()
            .collect(),
        );
        for (i, t) in &ctx.per_trace {
            ensure!(t.height() <= 1 << 21, "AIR {i} exceeds leaf height limit");
        }
        for constraint in &self.pk.trace_height_constraints {
            let sum: u64 = ctx
                .per_trace
                .iter()
                .map(|(i, t)| u64::from(constraint.coefficients[*i]) * t.height() as u64)
                .sum();
            ensure!(
                sum < u64::from(constraint.threshold),
                "link interaction-height limit"
            );
        }
        let params = &self.pk.params;
        let mut common: Vec<_> = ctx
            .per_trace
            .iter()
            .map(|(i, t)| {
                (
                    self.pk.per_air[*i].vk.params.width.common_main,
                    t.height().ilog2() as usize,
                )
            })
            .collect();
        common.sort_by_key(|(_, h)| std::cmp::Reverse(*h));
        let width = |dims| {
            openvm_stark_backend::prover::stacked_pcs::StackedLayout::new(
                params.l_skip,
                params.log_stacked_height(),
                dims,
            )
            .map(|l| l.width())
        };
        let cached = width(vec![(
            self.cache.trace.width,
            self.cache.height().ilog2() as usize,
        )])?;
        ensure!(
            width(common)? + cached <= params.w_stack,
            "link stacked width"
        );
        Ok(ctx)
    }
    pub fn prove(&self, proof: &Proof<SC>, boundary: &Boundary<'_>) -> Result<Proof<SC>> {
        let ctx = self.proving_ctx(proof, boundary)?;
        self.prove_ctx(ctx)
    }

    pub fn prove_ctx(&self, ctx: ProvingContext<PB>) -> Result<Proof<SC>> {
        self.engine
            .prove(&self.device_pk, ctx)
            .map_err(|e| eyre::eyre!("link proof: {e:?}"))
    }
}

#[cfg(test)]
mod tests;
