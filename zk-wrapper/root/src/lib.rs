//! One closed recursive Join under the root STARK configuration.
//! See vlean-join/src/root/metadata.rs for the native check of profile (2, 2).
#![forbid(unsafe_code)]

use eyre::{ensure, OptionExt, Result};
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::{
    bus::{CachedCommitBusMessage, PreHashMessage, PublicValuesBusMessage},
    system::{
        AggregationSubCircuit, BusInventory, CachedTraceCtx, VerifierConfig, VerifierExternalData,
        VerifierSubCircuit, VerifierTraceGen,
    },
};
use openvm_stark_backend::{
    interaction::InteractionBuilder,
    keygen::{types::MultiStarkVerifyingKey, MultiStarkKeygenBuilder},
    proof::Proof,
    prover::{AirProvingContext, DeviceDataTransporter, ProvingContext},
    soundness::SoundnessCalculator,
    BaseAirWithPublicValues, PartitionedBaseAir, StarkEngine,
};
use openvm_stark_sdk::config::{
    baby_bear_bn254_poseidon2::{
        BabyBearBn254Poseidon2Config as Root, BabyBearBn254Poseidon2CpuEngine as Engine,
    },
    baby_bear_poseidon2::default_duplex_sponge_recorder,
    root_params_with_100_bits_security,
};
use p3_air::{Air, AirBuilderWithPublicValues, BaseAir};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use std::sync::Arc;
use vlean_circuit::SC;
use vlean_hash::{Digest, F};
use vlean_join::{generate_keys, generated_pins, verify_root, Before, ExpectedKeys, VerifyingKeys};
use vlean_prove::{JoinProver, Mode};

type PB = CpuBackend<Root>;

/// Fixed log heights in AIR order, including the one-row statement.
/// The root prover pads traces to this shape and the static verifier uses it verbatim.
pub const LOG_HEIGHTS: [usize; 40] = [
    0, 15, 6, 4, 7, 5, 14, 2, 2, 2, 8, 13, 12, 3, 12, 14, 13, 6, 7, 8, 0, 5, 8, 0, 11, 3, 5, 9, 2,
    12, 2, 4, 7, 13, 10, 11, 8, 14, 5, 13,
];

struct ClosedJoin {
    bus: BusInventory,
    pins: ExpectedKeys,
}

impl BaseAir<F> for ClosedJoin {
    fn width(&self) -> usize {
        1
    }
}
impl BaseAirWithPublicValues<F> for ClosedJoin {
    fn num_public_values(&self) -> usize {
        8
    }
}
impl PartitionedBaseAir<F> for ClosedJoin {}

impl<AB: InteractionBuilder<F = F> + AirBuilderWithPublicValues> Air<AB> for ClosedJoin {
    fn eval(&self, b: &mut AB) {
        // This AIR has one row. All its messages have multiplicity one, even
        // when the root or some of the pinned limbs happen to be zero.
        b.assert_zero(b.main().row_slice(0).unwrap()[0]);
        let p = self.pins;
        let mut metadata = vec![F::TWO];
        for pin in [p.kernel, p.link, p.join_for_link] {
            metadata.extend(pin.cached_commit);
            metadata.extend(pin.vk_pre_hash);
        }
        metadata.push(F::TWO);
        metadata.extend(p.join_recursive.cached_commit);
        metadata.extend(p.join_recursive.vk_pre_hash);
        let before = vlean_hash::empty();
        let roots = before
            .into_iter()
            .map(AB::Expr::from)
            .chain(b.public_values().iter().copied().map(Into::into))
            .collect::<Vec<_>>();
        for (air, values) in [metadata.into_iter().map(AB::Expr::from).collect(), roots]
            .into_iter()
            .enumerate()
        {
            for (i, value) in values.into_iter().enumerate() {
                self.bus.public_values_bus.receive(
                    b,
                    F::ZERO,
                    PublicValuesBusMessage {
                        air_idx: AB::Expr::from_usize(air),
                        pv_idx: AB::Expr::from_usize(i),
                        value,
                    },
                    F::ONE,
                );
            }
        }
        self.bus.pre_hash_bus.receive(
            b,
            F::ZERO,
            PreHashMessage {
                vk_pre_hash: p.join_recursive.vk_pre_hash,
            },
            F::ONE,
        );
        self.bus.cached_commit_bus.receive(
            b,
            F::ZERO,
            CachedCommitBusMessage {
                air_idx: F::from_u8(3),
                cached_idx: F::ZERO,
                global_cached_idx: F::ZERO,
                cached_commit: p.join_recursive.cached_commit,
            },
            F::ONE,
        );
    }
}

/// A locally verified root STARK and the parameters needed to wrap it.
/// The proof contains private data and must stay with the prover.
pub struct RootProof {
    vk: MultiStarkVerifyingKey<Root>,
    dag_commit: Digest,
    proof: Proof<Root>,
    after: Digest,
}

impl RootProof {
    /// Output digest of the closed Join.
    pub fn output_root(&self) -> Digest {
        self.after
    }

    /// Take the locally generated verification key, Join constraint DAG commitment
    /// and private STARK proof. The first two are constants for the static verifier.
    pub fn into_parts(self) -> (MultiStarkVerifyingKey<Root>, Digest, Proof<Root>) {
        (self.vk, self.dag_commit, self.proof)
    }
}

/// Join keys used for preflight and checked against the root circuit during proving.
pub fn join_keys() -> Result<VerifyingKeys> {
    VerifyingKeys::embedded()
}

/// Decode the common Join frame and preflight it before OpenVM indexes any child traces.
/// This is for the prover. The circuit must enforce the same statement independently.
fn decode(bytes: &[u8]) -> Result<(Proof<SC>, Digest)> {
    let keys = join_keys()?;
    let proof = Proof::decode_from_bytes_using_vk(&keys.first().inner, bytes)
        .map_err(|_| eyre::eyre!("invalid private Join encoding"))?;
    let after = proof
        .public_values
        .get(1)
        .and_then(|v| v.get(8..))
        .ok_or_eyre("missing output root")?
        .try_into()?;
    // Native verifier errors may contain field values from the private proof.
    verify_root(&keys, &proof, Before::Empty, after)
        .map_err(|_| eyre::eyre!("expected a valid Join from the empty root"))?;
    Ok((proof, after))
}

fn root_verifier(vk: Arc<MultiStarkVerifyingKey<SC>>) -> VerifierSubCircuit<1> {
    VerifierSubCircuit::<1>::new_with_options(
        vk,
        VerifierConfig {
            continuations_enabled: true,
            has_cached: false,
            ..Default::default()
        },
    )
}

/// Prove a raw openvm-stark-v1 Join from the empty root under the fixed root configuration.
pub fn prove(join: &[u8]) -> Result<RootProof> {
    let (mut child, after) = decode(join)?;
    ensure!(
        child.public_values.first().is_some_and(|m| m.len() == 66),
        "missing Join metadata"
    );
    let (first, recursive) = generate_keys()?;
    ensure!(
        VerifyingKeys::derive(&first, &recursive)?.is_embedded()?,
        "Join key mismatch"
    );
    let pins = generated_pins(&first, &recursive)?;
    // Finish with a unary Join even for depth 2, so the shape seen by
    // the root does not include e.g. a large Rearrange item table. Depth 0
    // needs a second lift. An empty Replace path preserves both roots.
    let lifts = match child.public_values[0][49].as_canonical_u32() {
        0 => 2,
        1 | 2 => 1,
        _ => eyre::bail!("unexpected Join depth"),
    };
    for _ in 0..lifts {
        child = recursive
            .prove(&[child], Mode::Replace(&[]))
            .map_err(|_| eyre::eyre!("private Join lift failed"))?;
    }
    let vk = Arc::new(recursive.proving_key().get_vk());
    let sub = root_verifier(vk.clone());
    let engine: Engine = Engine::new(root_params_with_100_bits_security());
    let mut kb = MultiStarkKeygenBuilder::new(engine.config().clone());
    kb.add_required_air(Arc::new(ClosedJoin {
        bus: sub.bus_inventory().clone(),
        pins,
    }));
    for air in sub.airs::<Root>() {
        kb.add_required_air(air);
    }
    let pk = kb.generate_pk()?;
    let root_vk = pk.get_vk();
    let bits = SoundnessCalculator::calculate_from_vk(&root_vk).total_bits;
    ensure!(bits >= 100.0, "root soundness {bits}");
    let record = <_ as VerifierTraceGen<PB, Root, ()>>::cached_trace_record(&sub, &vk);
    let dag = record.dag_commit_info.as_ref().unwrap().commit;
    for (i, air) in root_vk.inner.per_air.iter().enumerate() {
        ensure!(
            air.is_required
                && air.params.width.cached_mains.is_empty()
                && air.params.width.preprocessed.is_none()
                && air.params.num_public_values == if i < 2 { 8 } else { 0 },
            "unexpected root layout at AIR {i}"
        );
    }
    let heights = LOG_HEIGHTS.map(|log| 1usize << log);
    let mut external = VerifierExternalData {
        poseidon2_compress_inputs: &vec![],
        poseidon2_permute_inputs: &vec![],
        range_check_inputs: &vec![],
        power_check_inputs: &vec![],
        required_heights: Some(&heights[1..]),
        final_transcript_state: None,
    };
    let traces = <_ as VerifierTraceGen<PB, Root, ()>>::generate_proving_ctxs(
        &sub,
        &vk,
        CachedTraceCtx::Records(record),
        &[child],
        &mut external,
        &(),
        default_duplex_sponge_recorder(),
    )
    .ok_or_eyre("Join exceeds the fixed root shape")?;
    let statement =
        AirProvingContext::simple(RowMajorMatrix::new(vec![F::ZERO], 1), after.to_vec());
    let ctx = ProvingContext::<PB> {
        per_trace: std::iter::once(statement)
            .chain(traces)
            .enumerate()
            .collect(),
    };
    ensure!(
        ctx.per_trace.iter().map(|(_, t)| t.height()).eq(heights),
        "unexpected root heights"
    );
    let device_pk = engine.device().transport_pk_to_device(&pk);
    let proof = engine
        .prove(&device_pk, ctx)
        .map_err(|_| eyre::eyre!("root proof generation failed"))?;
    engine
        .verify(&root_vk, &proof)
        .map_err(|_| eyre::eyre!("local root proof verification failed"))?;
    ensure!(
        proof.public_values[0] == after && proof.public_values[1] == dag,
        "wrong root public values"
    );
    Ok(RootProof {
        vk: root_vk,
        dag_commit: dag,
        proof,
        after,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use openvm_stark_backend::codec::Encode;
    use vlean_verify::wire::Document;

    const EXAMPLE: &[u8] =
        include_bytes!("../../../examples/riemann-hypothesis/riemannHypothesis.vclaim");

    #[test]
    fn preflight() -> Result<()> {
        let doc = Document::read(EXAMPLE)?;
        let bytes = doc.proof_bytes()?;
        let (mut child, after) = decode(bytes)?;
        assert_eq!(after, doc.after.digest());
        assert!(decode(&bytes[1..]).is_err());
        child.public_values[1][..8].copy_from_slice(&after);
        assert!(decode(&child.encode_to_vec()?).is_err());
        Ok(())
    }

    // Append the messages implied by a native child to the actual statement
    // receives. They must cancel on each bus, including proof index and multiplicity.
    fn statement_matches(
        child: &Proof<SC>,
        after: Digest,
        vk: MultiStarkVerifyingKey<SC>,
        pins: ExpectedKeys,
    ) -> bool {
        use openvm_stark_backend::{
            air_builders::symbolic::get_symbolic_builder,
            interaction::debug::{generate_logical_interactions, LogicalInteractions},
            keygen::types::TraceWidth,
        };
        use p3_matrix::dense::RowMajorMatrixView;
        let vk = Arc::new(vk);
        let sub = root_verifier(vk.clone());
        let bus = sub.bus_inventory();
        let air = ClosedJoin {
            bus: bus.clone(),
            pins,
        };
        let mut symbolic = get_symbolic_builder(
            &air,
            &TraceWidth {
                preprocessed: None,
                cached_mains: vec![],
                common_main: 1,
            },
        );
        for (i, pvs) in child.public_values.iter().enumerate() {
            for (j, &value) in pvs.iter().enumerate() {
                bus.public_values_bus.send(
                    &mut symbolic,
                    F::ZERO,
                    PublicValuesBusMessage {
                        air_idx: F::from_usize(i),
                        pv_idx: F::from_usize(j),
                        value,
                    },
                    F::ONE,
                );
            }
        }
        bus.pre_hash_bus.send(
            &mut symbolic,
            F::ZERO,
            PreHashMessage {
                vk_pre_hash: vk.pre_hash,
            },
            F::ONE,
        );
        bus.cached_commit_bus.send(
            &mut symbolic,
            F::ZERO,
            CachedCommitBusMessage {
                air_idx: F::from_u8(3),
                cached_idx: F::ZERO,
                global_cached_idx: F::ZERO,
                cached_commit: child.trace_vdata[3].as_ref().unwrap().cached_commitments[0],
            },
            F::ONE,
        );
        let mut actual = LogicalInteractions::default();
        generate_logical_interactions(
            0,
            symbolic.all_interactions(),
            &None,
            &[RowMajorMatrixView::new_row(&[F::ZERO])],
            &after,
            &mut actual,
        );
        actual.at_bus.len() == 3
            && actual.at_bus.values().all(|messages| {
                messages
                    .values()
                    .all(|counts| counts == &[(0, -F::ONE), (0, F::ONE)])
            })
    }

    #[test]
    fn statement_receives_the_native_join() -> Result<()> {
        let doc = Document::read(EXAMPLE)?;
        let (child, after) = decode(doc.proof_bytes()?)?;
        let (first, recursive) = generate_keys()?;
        let mut child = recursive.prove(&[child], Mode::Replace(&[]))?;
        let pins = generated_pins(&first, &recursive)?;
        let vk = recursive.proving_key().get_vk();
        assert!(statement_matches(&child, after, vk.clone(), pins));

        // Change just one message at a time, independently of native preflight.
        let mut wrong = after;
        wrong[0] += F::ONE;
        assert!(!statement_matches(&child, wrong, vk.clone(), pins));

        child.public_values[0][1] += F::ONE;
        assert!(!statement_matches(&child, after, vk.clone(), pins));
        child.public_values[0][1] -= F::ONE;

        let mut wrong_vk = vk.clone();
        wrong_vk.pre_hash[0] += F::ONE;
        assert!(!statement_matches(&child, after, wrong_vk, pins));

        child.trace_vdata[3].as_mut().unwrap().cached_commitments[0][0] += F::ONE;
        assert!(!statement_matches(&child, after, vk, pins));
        Ok(())
    }

    #[test]
    fn refuses_a_valid_conditional_join() -> Result<()> {
        let doc = Document::read(EXAMPLE)?;
        let (child, after) = decode(doc.proof_bytes()?)?;
        let (first, recursive) = generate_keys()?;
        let sibling = vlean_hash::empty();
        let child = recursive.prove(
            &[child],
            Mode::Replace(&[vlean_prove::Level {
                sibling,
                current_on_right: false,
            }]),
        )?;
        let output = vlean_hash::node(&after, &sibling);
        vlean_join::verify_claimed_roots(
            &VerifyingKeys::embedded()?,
            &child,
            vlean_hash::node(&vlean_hash::empty(), &sibling),
            output,
        )?;
        assert!(!statement_matches(
            &child,
            output,
            recursive.proving_key().get_vk(),
            generated_pins(&first, &recursive)?,
        ));
        assert!(decode(&child.encode_to_vec()?).is_err());
        Ok(())
    }
}
