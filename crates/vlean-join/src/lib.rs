//! Recursive verification of one or two accumulator nodes.
//!
//! This crate holds the constraints, the keys and the native root check only. `vlean-prove`
//! builds the witness and the proof from the row layouts of [`air`].
pub mod air;
mod root;
use air::{ItemAir, KeyAir, StatementAir};
use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::bus::PvsAirConsistencyBus;
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::system::{
    check_param_compatibility, AggregationSubCircuit, VerifierConfig, VerifierTraceGen,
};
use openvm_stark_backend::{
    interaction::PermutationCheckBus,
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    prover::CommittedTraceData,
    StarkEngine, SystemParams,
};
use openvm_stark_sdk::config::internal_params_with_100_bits_security;
use openvm_verify_stark_host::pvs::VkCommit;
pub use root::{verify_claimed_roots, verify_root, AuthenticatedRoots, Before, BeforeBasis};
/// Transition-level operations on independently interpreted digests. The caller
/// supplies the meaning of every assumed triple and enforces its axiom policy.
/// The vlean-verify crate supplies the consumer's export-level verification API.
pub mod prehashed {
    pub use super::root::{Assumption, PrehashedOpening};
}
use std::sync::Arc;
use vlean_circuit::{Engine, SC};
use vlean_hash::F;
use vlean_link::{layer_airs, LinkKey, SubCircuit};
pub type Vk = MultiStarkVerifyingKey<SC>;
type PB = CpuBackend<SC>;
fn generator(sub: &SubCircuit) -> &impl VerifierTraceGen<PB, SC, ()> {
    sub
}

/// Expected constants of the final verifier: the verifying-key commitments of K, link, the first
/// join layer, and the recursive join layer.
#[derive(Clone, Copy, Debug)]
pub struct ExpectedKeys {
    pub kernel: VkCommit<F>,
    pub link: VkCommit<F>,
    pub join_for_link: VkCommit<F>,
    pub join_recursive: VkCommit<F>,
}
/// Constructed only by the private builder through deterministic paired key generation.
pub struct JoinKey {
    kernel: VkCommit<F>,
    pins: std::sync::OnceLock<ExpectedKeys>,
    // Populated only from commitments to the local child VK.
    producer_child_pins: [std::sync::OnceLock<VkCommit<F>>; 3],
    sub: Arc<SubCircuit>,
    child: Arc<Vk>,
    flag: u8,
    self_child: Option<Arc<Vk>>,
    pk: MultiStarkProvingKey<SC>,
    soundness_bits: f64,
}
pub fn join_airs(sub: &Arc<SubCircuit>, flag: u8) -> Vec<openvm_stark_backend::AirRef<SC>> {
    let stock = sub.bus_inventory();
    let consistency = PvsAirConsistencyBus::new(sub.next_bus_idx());
    let head = Arc::new(KeyAir {
        stock: stock.clone(),
        consistency,
        flag,
    });
    let statement = Arc::new(StatementAir {
        stock: stock.clone(),
        consistency,
        double: PermutationCheckBus::new(sub.next_bus_idx() + 4),
        item: PermutationCheckBus::new(sub.next_bus_idx() + 5),
    });
    let mut airs = layer_airs(sub, head, statement);
    airs.extend([
        vlean_link::double_path_air(sub),
        vlean_link::path_air(sub),
        Arc::new(ItemAir {
            stock: stock.clone(),
            item: PermutationCheckBus::new(sub.next_bus_idx() + 5),
            path: PermutationCheckBus::new(sub.next_bus_idx() + 2),
        }),
    ]);
    airs
}

fn build(child: Arc<Vk>, flag: u8, params: SystemParams, kernel: VkCommit<F>) -> Result<JoinKey> {
    let sub = Arc::new(SubCircuit::new_with_options(
        child.clone(),
        VerifierConfig {
            continuations_enabled: true,
            ..Default::default()
        },
    ));
    let airs = join_airs(&sub, flag);
    ensure!(airs.len() == 45, "expected 45 join AIRs");
    let engine = Engine::new(params);
    let mut kb = MultiStarkKeygenBuilder::new(engine.config().clone());
    for (i, a) in airs.into_iter().enumerate() {
        if i < 42 {
            kb.add_required_air(a);
        } else {
            kb.add_air(a);
        }
    }
    let pk = kb.generate_pk()?;
    let mut columns = 0;
    for (i, a) in pk.per_air.iter().enumerate() {
        let v = &a.vk;
        columns += v.params.width.total_width();
        ensure!(
            v.params.num_public_values
                == match i {
                    0 => 66,
                    1 => 16,
                    _ => 0,
                }
                && v.is_required == (i < 42),
            "AIR {i} PV or presence layout"
        );
        ensure!(
            v.params.width.cached_mains.len() == usize::from(i == 3)
                && v.params.width.preprocessed.is_none(),
            "AIR {i} commitment layout"
        );
        ensure!(
            v.max_constraint_degree <= if (2..42).contains(&i) { 4 } else { 3 },
            "AIR {i} degree {}",
            v.max_constraint_degree
        );
        ensure!(
            v.num_interactions() <= 100
                && v.symbolic_constraints.constraints.constraint_idx.len() <= 1000,
            "AIR {i} exceeds preset counts"
        );
        ensure!(
            v.symbolic_constraints.interactions.iter().all(|x| {
                // AIR 0 supplies the stock consistency lookup with weight zero.
                let weight_ok = if (2..42).contains(&i) {
                    x.count_weight <= 1
                } else {
                    let provision = i == 0 && x.bus_index == sub.next_bus_idx();
                    x.count_weight == u32::from(!provision)
                };
                x.message.len() <= 127 && weight_ok
            }),
            "AIR {i} interaction bounds"
        );
    }
    ensure!(columns <= 2000, "join column budget");
    let soundness_bits =
        openvm_stark_backend::soundness::SoundnessCalculator::calculate_from_vk(&pk.get_vk())
            .total_bits;
    ensure!(soundness_bits >= 100.0, "join soundness {soundness_bits}");
    Ok(JoinKey {
        kernel,
        pins: Default::default(),
        producer_child_pins: Default::default(),
        pk,
        soundness_bits,
        sub,
        child,
        flag,
        self_child: None,
    })
}

/// Generate both join keys from the trusted kernel. Reject incompatible frames
/// before any prover can use the recursive key to verify its own layer.
pub fn generate_keys() -> Result<(JoinKey, JoinKey)> {
    let (_, k) = vlean_circuit::KernelCircuit::new().keygen(&Engine::new(
        openvm_stark_sdk::config::app_params_with_100_bits_security(24),
    ));
    let kernel = Arc::new(k);
    let link_key = LinkKey::new(kernel.clone())?;
    let pin = link_key.kernel_pin();
    let link = link_key.proving_key().get_vk();
    drop(link_key);
    let params = internal_params_with_100_bits_security();
    check_param_compatibility(&kernel.inner.params, &link.inner.params, &params);
    let first = build(Arc::new(link.clone()), 1, params.clone(), pin)?;
    let mut recursive = build(Arc::new(first.pk.get_vk()), 2, params.clone(), pin)?;
    let rebuilt = build(Arc::new(recursive.pk.get_vk()), 2, params, pin)?;
    let first_vk = first.pk.get_vk();
    let rec_vk = recursive.pk.get_vk();
    check_rebuild(&rec_vk, &rebuilt.pk.get_vk())?;
    let hashes = [
        kernel.pre_hash,
        link.pre_hash,
        first_vk.pre_hash,
        rec_vk.pre_hash,
    ];
    for (i, h) in hashes.iter().enumerate() {
        ensure!(!hashes[..i].contains(h), "layer pre-hash collision");
    }
    check_frame(&first.pk, &recursive.pk)?;
    recursive.self_child = Some(Arc::new(rec_vk));
    Ok((first, recursive))
}

pub fn check_rebuild(recursive: &Vk, rebuilt: &Vk) -> Result<()> {
    ensure!(
        bincode::serialize(recursive)? == bincode::serialize(rebuilt)?,
        "recursive VK fixed point failed"
    );
    Ok(())
}

pub fn check_frame(
    first: &MultiStarkProvingKey<SC>,
    recursive: &MultiStarkProvingKey<SC>,
) -> Result<()> {
    ensure!(
        first.per_air.len() == recursive.per_air.len(),
        "join frame length differs"
    );
    ensure!(
        bincode::serialize(&first.params)? == bincode::serialize(&recursive.params)?
            && first.trace_height_constraints == recursive.trace_height_constraints,
        "join system or height bounds differ"
    );
    for (i, (a, b)) in first.per_air.iter().zip(&recursive.per_air).enumerate() {
        let fields = |p: &openvm_stark_backend::keygen::types::StarkProvingKey<SC>| {
            let v = &p.vk;
            bincode::serialize(&(
                &p.air_name,
                &v.params,
                &v.preprocessed_data,
                v.is_required,
                v.max_constraint_degree,
                v.symbolic_constraints
                    .interactions
                    .iter()
                    .map(|slot| (slot.bus_index, slot.message.len(), slot.count_weight))
                    .collect::<Vec<_>>(),
                v.symbolic_constraints.constraints.constraint_idx.len(),
            ))
        };
        ensure!(
            fields(a)? == fields(b)?,
            "join verifier frame differs at AIR {i}"
        );
    }
    Ok(())
}

impl JoinKey {
    pub fn soundness_bits(&self) -> f64 {
        self.soundness_bits
    }

    pub fn proving_key(&self) -> &MultiStarkProvingKey<SC> {
        &self.pk
    }

    /// 1 for the join over link proofs, 2 for the recursive join.
    pub fn flag(&self) -> u8 {
        self.flag
    }

    pub fn sub(&self) -> &Arc<SubCircuit> {
        &self.sub
    }

    /// The verifying key of the layer below: the link key under flag 1, the first join key
    /// under flag 2.
    pub fn child(&self) -> &Arc<Vk> {
        &self.child
    }

    /// The pin of the kernel key both layers were generated from.
    pub fn kernel(&self) -> VkCommit<F> {
        self.kernel
    }

    pub fn child_vk(&self, flag: u32) -> Result<&Vk> {
        match (self.flag, flag) {
            (1, 0) | (2, 1) => Ok(&self.child),
            (2, 2) => self
                .self_child
                .as_deref()
                .ok_or_else(|| eyre::eyre!("unchecked recursive key")),
            _ => eyre::bail!("wrong layer"),
        }
    }

    /// Commit the child verifying key of layer `flag` and record its pin.
    pub fn commit_child(&self, flag: u32) -> Result<CommittedTraceData<PB>> {
        let vk = self.child_vk(flag)?;
        let engine = Engine::new(self.pk.params.clone());
        let cache = generator(&self.sub).commit_child_vk(&engine, vk);
        self.producer_child_pins[flag as usize].get_or_init(|| VkCommit {
            vk_pre_hash: vk.pre_hash,
            cached_commit: cache.commitment,
        });
        Ok(cache)
    }

    pub fn child_pin(&self, flag: u32) -> Result<VkCommit<F>> {
        let vk = self.child_vk(flag)?;
        if let Some(pin) = self.producer_child_pins[flag as usize].get() {
            return Ok(*pin);
        }
        let engine = Engine::new(self.pk.params.clone());
        Ok(VkCommit {
            vk_pre_hash: vk.pre_hash,
            cached_commit: generator(&self.sub).commit_child_vk(&engine, vk).commitment,
        })
    }
}

/// Commit the four trusted keys with the engines that consume their DAGs.
pub fn expected_keys(link: &LinkKey, first: &JoinKey, recursive: &JoinKey) -> Result<ExpectedKeys> {
    let pin = link.kernel_pin();
    ensure!(
        pin.cached_commit == first.kernel.cached_commit
            && pin.vk_pre_hash == first.kernel.vk_pre_hash,
        "link kernel pin"
    );
    ensure!(
        link.proving_key().vk_pre_hash == first.child.pre_hash,
        "link pre-hash"
    );
    generated_pins(first, recursive)
}

pub fn generated_pins(first: &JoinKey, recursive: &JoinKey) -> Result<ExpectedKeys> {
    ensure!(
        first.flag == 1 && recursive.flag == 2 && first.pk.vk_pre_hash == recursive.child.pre_hash,
        "inconsistent join keys"
    );
    // JoinKey has one private constructor. Both layers and the recursive fixed point are
    // deterministic from the trusted kernel, so this first key has exactly one partner.
    if let Some(pins) = first.pins.get() {
        return Ok(*pins);
    }
    let pins = ExpectedKeys {
        kernel: first.kernel,
        link: first.child_pin(0)?,
        join_for_link: recursive.child_pin(1)?,
        join_recursive: recursive.child_pin(2)?,
    };
    Ok(*first.pins.get_or_init(|| pins))
}
