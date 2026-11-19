//! Link and join circuits.
//!
//! One circuit, [`AggCircuit`], serves every aggregation layer. Its AIR list is
//!
//! | index | AIR | role |
//! |---|---|---|
//! | 0 | `VerifierPvsAir` (openvm-continuations, deferrals disabled) | layer flag, recursion depth, verifying-key commitments |
//! | 1 | [`air::VleanPvsAir`] | subject and context digests |
//! | 2 | `UnsetPvsAir` with no public values | placeholder, so that `SymbolicExpressionAir` sits at index 3 |
//! | 3.. | `VerifierSubCircuit<2>` | verifies up to two child proofs of one verifying key |
//!
//! The layers follow OpenVM's continuations: link plays the leaf role (child: K), the first join
//! layer the internal-for-leaf role (child: link), and every higher join layer the
//! internal-recursive role (child: a join proof). All AIRs are required.

pub mod air;

use std::{
    borrow::{Borrow, BorrowMut},
    sync::Arc,
};

use itertools::Itertools;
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
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    proof::Proof,
    prover::{
        AirProvingContext, CommittedTraceData, DeviceDataTransporter, DeviceMultiStarkProvingKey,
        ProvingContext,
    },
    AirRef, StarkEngine, SystemParams,
};
use openvm_stark_sdk::config::baby_bear_poseidon2::default_duplex_sponge_recorder;
use openvm_verify_stark_host::pvs::{
    VerifierBasePvs, VkCommit, CONSTRAINT_EVAL_AIR_ID, CONSTRAINT_EVAL_CACHED_INDEX,
    MAX_RECURSION_DEPTH, VERIFIER_PVS_AIR_ID,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;

use self::air::{VleanPvs, VleanPvsAir, VleanPvsCols, DIGEST, VLEAN_PVS_AIR_ID};
use crate::{
    kernel::{air_id as k_air, witness::compress},
    Engine, F, SC,
};

/// Children per aggregation node.
pub const MAX_CHILDREN: usize = 2;
pub type SubCircuit = VerifierSubCircuit<MAX_CHILDREN>;
type PB = CpuBackend<SC>;

pub struct AggCircuit {
    zero_digest_air: Option<usize>,
    pub sub: Arc<SubCircuit>,
    pub verifier_type: VerifierCircuitType,
}

impl AggCircuit {
    pub fn airs(&self) -> Vec<AirRef<SC>> {
        let bi = self.sub.bus_inventory();
        let consistency = PvsAirConsistencyBus::new(self.sub.next_bus_idx());
        let own: [AirRef<SC>; 3] = [
            Arc::new(VerifierPvsAir {
                public_values_bus: bi.public_values_bus,
                cached_commit_bus: bi.cached_commit_bus,
                pre_hash_bus: bi.pre_hash_bus,
                range_bus: bi.range_checker_bus,
                pvs_air_consistency_bus: consistency,
                deferral_config: VerifierDeferralConfig::Disabled,
                verifier_type: self.verifier_type,
            }),
            Arc::new(VleanPvsAir {
                zero_digest_air: self.zero_digest_air,
                public_values_bus: bi.public_values_bus,
                poseidon2_compress_bus: bi.poseidon2_compress_bus,
                pvs_air_consistency_bus: consistency,
            }),
            Arc::new(UnsetPvsAir {
                public_values_bus: bi.public_values_bus,
                pvs_air_consistency_bus: consistency,
                air_idx: 0,
                num_pvs: 0,
                def_flag: 0,
            }),
        ];
        own.into_iter().chain(self.sub.airs::<SC>()).collect_vec()
    }
}

/// What kind of proof the children of a node are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChildKind {
    /// Kernel proofs (link layer).
    Kernel,
    /// Proofs of the key this layer was built for.
    Standard,
    /// Proofs of this layer's own key (internal-recursive layer only).
    RecursiveSelf,
}

pub struct AggProver {
    pub engine: Engine,
    pub pk: Arc<MultiStarkProvingKey<SC>>,
    d_pk: DeviceMultiStarkProvingKey<PB>,
    pub vk: Arc<MultiStarkVerifyingKey<SC>>,
    pub child_vk: Arc<MultiStarkVerifyingKey<SC>>,
    child_vk_pcs_data: CommittedTraceData<PB>,
    self_vk_pcs_data: Option<CommittedTraceData<PB>>,
    pub circuit: AggCircuit,
}

fn trace_gen(sub: &SubCircuit) -> &impl VerifierTraceGen<PB, SC, ()> {
    sub
}

impl AggProver {
    pub fn new(
        child_vk: Arc<MultiStarkVerifyingKey<SC>>,
        params: SystemParams,
        verifier_type: VerifierCircuitType,
    ) -> Self {
        Self::with_zero_digest(child_vk, params, verifier_type, None)
    }

    pub fn with_zero_digest(
        child_vk: Arc<MultiStarkVerifyingKey<SC>>,
        params: SystemParams,
        verifier_type: VerifierCircuitType,
        zero_digest_air: Option<usize>,
    ) -> Self {
        let sub = SubCircuit::new_with_options(
            child_vk.clone(),
            VerifierConfig {
                continuations_enabled: true,
                ..Default::default()
            },
        );
        let engine = Engine::new(params);
        let child_vk_pcs_data = trace_gen(&sub).commit_child_vk(&engine, &child_vk);
        let circuit = AggCircuit {
            zero_digest_air,
            sub: Arc::new(sub),
            verifier_type,
        };
        let mut kb = MultiStarkKeygenBuilder::new(engine.config().clone());
        for a in circuit.airs() {
            kb.add_required_air(a);
        }
        let pk = kb.generate_pk().unwrap();
        let vk = pk.get_vk();
        let d_pk = engine.device().transport_pk_to_device(&pk);
        let self_vk_pcs_data = (verifier_type == VerifierCircuitType::InternalRecursive)
            .then(|| trace_gen(&circuit.sub).commit_child_vk(&engine, &vk));
        Self {
            engine,
            pk: Arc::new(pk),
            d_pk,
            vk: Arc::new(vk),
            child_vk,
            child_vk_pcs_data,
            self_vk_pcs_data,
            circuit,
        }
    }

    /// The commitment pair a parent layer pins for proofs this layer verifies: the cached trace
    /// commitment of the child's constraint DAG, and the child key's pre-hash. With
    /// `self_recursive`, the pair for this layer's own key (internal-recursive only).
    pub fn vk_commit(&self, self_recursive: bool) -> VkCommit<F> {
        if self_recursive {
            VkCommit {
                cached_commit: self.self_vk_pcs_data.as_ref().unwrap().commitment,
                vk_pre_hash: self.vk.pre_hash,
            }
        } else {
            VkCommit {
                cached_commit: self.child_vk_pcs_data.commitment,
                vk_pre_hash: self.child_vk.pre_hash,
            }
        }
    }

    pub fn proving_ctx(&self, proofs: &[Proof<SC>], kind: ChildKind) -> ProvingContext<PB> {
        assert!(!proofs.is_empty() && proofs.len() <= MAX_CHILDREN);
        let (child_vk, pcs) = match kind {
            ChildKind::RecursiveSelf => (&*self.vk, self.self_vk_pcs_data.clone().unwrap()),
            _ => (&*self.child_vk, self.child_vk_pcs_data.clone()),
        };
        let child_is_app = kind == ChildKind::Kernel;
        let child_vk_commit = VkCommit {
            cached_commit: pcs.commitment,
            vk_pre_hash: child_vk.pre_hash,
        };
        let vp = verifier::generate_proving_ctx(
            proofs,
            ProofsType::Vm,
            child_is_app,
            child_vk_commit,
            false,
        );
        let (vlean_ctx, vlean_compress) = vlean_pvs_ctx(proofs, child_is_app);
        let unset_ctx = unset::generate_proving_ctx(&[], child_is_app);

        let mut compress_inputs = vp.poseidon2_compress_inputs.clone();
        compress_inputs.extend(vlean_compress);
        let power_check_inputs = vec![];
        let mut external = VerifierExternalData {
            poseidon2_compress_inputs: &compress_inputs,
            poseidon2_permute_inputs: &vp.poseidon2_permute_inputs,
            range_check_inputs: &vp.range_check_inputs,
            power_check_inputs: &power_check_inputs,
            required_heights: None,
            final_transcript_state: None,
        };
        let sub_ctxs = trace_gen(&self.circuit.sub)
            .generate_proving_ctxs(
                child_vk,
                CachedTraceCtx::PcsData(pcs),
                proofs,
                &mut external,
                &(),
                default_duplex_sponge_recorder(),
            )
            .expect("verifier sub-circuit trace generation failed");
        ProvingContext {
            per_trace: [vp.air_proving_ctx, vlean_ctx, unset_ctx]
                .into_iter()
                .chain(sub_ctxs)
                .enumerate()
                .collect_vec(),
        }
    }

    pub fn debug(&self, proofs: &[Proof<SC>], kind: ChildKind) {
        let ctx = self.proving_ctx(proofs, kind);
        self.engine.debug(&self.circuit.airs(), &ctx);
    }

    pub fn prove(&self, proofs: &[Proof<SC>], kind: ChildKind) -> eyre::Result<Proof<SC>> {
        let ctx = self.proving_ctx(proofs, kind);
        let proof = self
            .engine
            .prove(&self.d_pk, ctx)
            .map_err(|e| eyre::eyre!("prover error: {e:?}"))?;
        Ok(proof)
    }
}

/// The subject and context a child proof exposes.
pub fn child_pvs(proof: &Proof<SC>, child_is_kernel: bool) -> VleanPvs<F> {
    if child_is_kernel {
        VleanPvs {
            subject: proof.public_values[k_air::EXPORT]
                .clone()
                .try_into()
                .unwrap(),
            context: proof.public_values[k_air::IMPORT]
                .clone()
                .try_into()
                .unwrap(),
        }
    } else {
        let p = &proof.public_values[VLEAN_PVS_AIR_ID];
        VleanPvs {
            subject: p[..DIGEST].try_into().unwrap(),
            context: p[DIGEST..].try_into().unwrap(),
        }
    }
}

pub const EMPTY: [F; DIGEST] = [F::ZERO; DIGEST];

fn vlean_pvs_ctx(
    proofs: &[Proof<SC>],
    child_is_kernel: bool,
) -> (AirProvingContext<PB>, Vec<[F; 2 * DIGEST]>) {
    let width = VleanPvsCols::<u8>::width();
    let height = MAX_CHILDREN;
    let mut values = F::zero_vec(height * width);
    let children = proofs
        .iter()
        .map(|p| child_pvs(p, child_is_kernel))
        .collect_vec();
    for (i, (chunk, child)) in values.chunks_exact_mut(width).zip(&children).enumerate() {
        let c: &mut VleanPvsCols<F> = chunk.borrow_mut();
        c.proof_idx = F::from_usize(i);
        c.is_valid = F::ONE;
        c.is_first = F::from_bool(i == 0);
        c.has_verifier_pvs = F::from_bool(!child_is_kernel);
        c.child = *child;
    }
    if children.len() < height {
        let c: &mut VleanPvsCols<F> = values[width..2 * width].borrow_mut();
        c.proof_idx = F::ONE;
    }
    let right = children.get(1).map(|c| c.subject).unwrap_or(EMPTY);
    let mut input = [F::ZERO; 2 * DIGEST];
    input[..DIGEST].copy_from_slice(&children[0].subject);
    input[DIGEST..].copy_from_slice(&right);
    let pvs = VleanPvs {
        subject: compress(children[0].subject, right),
        context: children[0].context,
    };
    (
        AirProvingContext::simple(RowMajorMatrix::new(values, width), pvs.to_vec()),
        vec![input],
    )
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

#[derive(Debug)]
pub enum RootError {
    Stark(String),
    Flag,
    KeyMismatch(&'static str),
    Depth(u32),
    Statement,
}

impl std::error::Error for RootError {}

impl std::fmt::Display for RootError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Native verification of a final proof (a recursive-join proof) against the expected keys and
/// the expected statement `(subject, context)`. Mirrors `verify_vm_stark_proof_pvs`.
pub fn verify_root(
    root_vk: &MultiStarkVerifyingKey<SC>,
    proof: &Proof<SC>,
    expected: &ExpectedKeys,
    statement: &VleanPvs<F>,
) -> Result<(), RootError> {
    let engine = Engine::new(root_vk.inner.params.clone());
    engine
        .verify(root_vk, proof)
        .map_err(|e| RootError::Stark(format!("{e:?}")))?;
    let pv = &proof.public_values[VERIFIER_PVS_AIR_ID];
    let base: &VerifierBasePvs<F> = pv[..VerifierBasePvs::<u8>::width()].borrow();
    if base.internal_flag != F::TWO {
        return Err(RootError::Flag);
    }
    let check = |name, a: VkCommit<F>, b: VkCommit<F>| {
        if a == b {
            Ok(())
        } else {
            Err(RootError::KeyMismatch(name))
        }
    };
    check("kernel", base.app_vk_commit, expected.kernel)?;
    check("link", base.leaf_vk_commit, expected.link)?;
    check(
        "join_for_link",
        base.internal_for_leaf_vk_commit,
        expected.join_for_link,
    )?;
    let own_cached = proof.trace_vdata[CONSTRAINT_EVAL_AIR_ID]
        .as_ref()
        .and_then(|v| {
            v.cached_commitments
                .get(CONSTRAINT_EVAL_CACHED_INDEX)
                .copied()
        })
        .ok_or(RootError::KeyMismatch("missing cached trace"))?;
    let depth = base.recursion_depth.as_canonical_u32();
    if depth == 0 || depth > MAX_RECURSION_DEPTH {
        return Err(RootError::Depth(depth));
    }
    if depth == 1 {
        let unset = VkCommit {
            cached_commit: [F::ZERO; DIGEST],
            vk_pre_hash: [F::ZERO; DIGEST],
        };
        check(
            "join_recursive unset",
            base.internal_recursive_vk_commit,
            unset,
        )?;
        if own_cached != expected.join_for_link.cached_commit {
            return Err(RootError::KeyMismatch("own cached commit (depth 1)"));
        }
    } else {
        check(
            "join_recursive",
            base.internal_recursive_vk_commit,
            expected.join_recursive,
        )?;
        if own_cached != expected.join_recursive.cached_commit {
            return Err(RootError::KeyMismatch("own cached commit"));
        }
    }
    let got = child_pvs(proof, false);
    if got.subject != statement.subject || got.context != statement.context {
        return Err(RootError::Statement);
    }
    Ok(())
}
