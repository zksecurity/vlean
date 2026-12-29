//! Real verifier traces for must-reject fixtures which the honest witness builder refuses.
use super::*;
use openvm_cpu_backend::{CpuBackend, CpuProverError};
use openvm_recursion_circuit::system::{
    CachedTraceCtx, VerifierConfig, VerifierExternalData, VerifierTraceGen,
};
use openvm_stark_backend::{
    air_builders::symbolic::SymbolicExpressionNode,
    prover::{error::LogupZerocheckError, ProvingContext},
    verifier::{batch_constraints::BatchConstraintError, VerifierError},
};
use openvm_stark_sdk::config::baby_bear_poseidon2::default_duplex_sponge_recorder;
use vlean_link::SubCircuit;

type PB = CpuBackend<SC>;
fn generator(s: &SubCircuit) -> &impl VerifierTraceGen<PB, SC, ()> {
    s
}

// An empty Replace path adds no stock lookups. The actual proofs, their
// transcript and the cached child key supply every stock row.
fn stock(
    ctx: &mut ProvingContext<PB>,
    vk: vlean_join::Vk,
    children: &[Proof<SC>],
    engine: &Engine,
) {
    let vk = Arc::new(vk);
    let sub = SubCircuit::new_with_options(
        vk.clone(),
        VerifierConfig {
            continuations_enabled: true,
            ..Default::default()
        },
    );
    let chip = generator(&sub);
    let cache = chip.commit_child_vk(engine, &vk);
    let stock = chip
        .generate_proving_ctxs(
            &vk,
            CachedTraceCtx::PcsData(cache),
            children,
            &mut VerifierExternalData {
                poseidon2_compress_inputs: &vec![],
                poseidon2_permute_inputs: &vec![],
                range_check_inputs: &vec![],
                power_check_inputs: &vec![],
                required_heights: None,
                final_transcript_state: None,
            },
            &(),
            default_duplex_sponge_recorder(),
        )
        .unwrap();
    assert_eq!(stock.len(), 39);
    for (id, t) in (3..42).zip(stock) {
        assert_eq!(ctx.per_trace[id].0, id);
        ctx.per_trace[id].1 = t;
    }
}
fn reject_bus(engine: &Engine, key: &vlean_join::JoinKey, ctx: ProvingContext<PB>) {
    let result = engine.prove(
        &engine.device().transport_pk_to_device(key.proving_key()),
        ctx,
    );
    assert!(matches!(
        result,
        Err(CpuProverError::LogupZerocheck(
            LogupZerocheckError::NonZeroRootSum
        ))
    ));
}
pub(super) fn check_edges(
    first: &vlean_join::JoinKey,
    recursive: &vlean_join::JoinKey,
    link: &LinkProver,
    pins: &ExpectedKeys,
    links: &[Proof<SC>],
) -> Result<()> {
    let mode = Mode::Replace(&[]);
    let engine = Engine::new(first.proving_key().params.clone());
    let mut two = first.proving_ctx(&links[..2], mode)?;
    let mut one = first.proving_ctx(&links[..1], mode)?;
    // Exchange the complete statements and double paths. The fixed stock
    // verifier and key rows authenticate the extra or missing second child.
    for id in [1, 42] {
        std::mem::swap(&mut one.per_trace[id].1, &mut two.per_trace[id].1);
    }
    reject_bus(&engine, first, one);
    reject_bus(&engine, first, two);
    // Real links in reverse order have a mismatched middle root. Propagate
    // their authenticated limbs everywhere, including both path endpoints.
    let reversed = [links[1].clone(), links[0].clone()];
    let mut ctx = first.proving_ctx(&links[..2], mode)?;
    stock(&mut ctx, link.proving_key().get_vk(), &reversed, &engine);
    let stmt = &mut ctx.per_trace[1].1;
    stmt.common_main.values[7..23].copy_from_slice(&reversed[0].public_values[1]);
    stmt.common_main.values[23..39].copy_from_slice(&reversed[1].public_values[1]);
    let left = &reversed[0].public_values[1];
    let right = &reversed[1].public_values[1];
    assert_ne!(left[8..], right[..8]);
    stmt.public_values = [&left[..8], &right[8..]].concat();
    let term = &mut ctx.per_trace[42].1.common_main.values;
    term[4..12].copy_from_slice(&left[8..]);
    term[12..20].copy_from_slice(&right[8..]);
    term[20..36].copy_from_slice(right);
    let proof = engine
        .prove(
            &engine.device().transport_pk_to_device(first.proving_key()),
            ctx,
        )
        .map_err(|e| eyre::eyre!("unexpected middle-root proving error {e:?}"))?;
    // The buses balance. Only AIR 42's terminal A=T fails.
    assert!(matches!(
        engine.verify(&first.proving_key().get_vk(), &proof),
        Err(VerifierError::BatchConstraintError(
            BatchConstraintError::SumClaimMismatch { .. }
                | BatchConstraintError::InconsistentClaims
        ))
    ));
    // Commute a sum in the cached L DAG. The expression has exactly the same
    // value, and the link and J0 STARKs still verify. The different actual DAG
    // commitment must be rejected at the native root and on the J0 -> J edge.
    let mut other = link.proving_key().get_vk();
    let nodes = &mut other.inner.per_air[1]
        .symbolic_constraints
        .constraints
        .nodes;
    let mut changed = false;
    for node in nodes {
        if let SymbolicExpressionNode::Add {
            left_idx,
            right_idx,
            ..
        } = node
        {
            if left_idx != right_idx {
                std::mem::swap(left_idx, right_idx);
                changed = true;
                break;
            }
        }
    }
    assert!(changed);
    let mut ctx = first.proving_ctx(&links[..1], mode)?;
    stock(&mut ctx, other, &links[..1], &engine);
    let altered = engine
        .prove(
            &engine.device().transport_pk_to_device(first.proving_key()),
            ctx,
        )
        .map_err(|e| eyre::eyre!("substituted DAG fixture: {e:?}"))?;
    engine
        .verify(&first.proving_key().get_vk(), &altered)
        .map_err(|e| eyre::eyre!("{e:?}"))?;
    assert_ne!(
        altered.trace_vdata[3].as_ref().unwrap().cached_commitments[0],
        pins.link.cached_commit
    );
    let after = links[0].public_values[1][8..].try_into()?;
    let keys = vlean_join::VerifyingKeys::derive(first, recursive)?;
    assert_eq!(
        vlean_join::verify_root(&keys, &altered, Before::Empty, after)
            .unwrap_err()
            .to_string(),
        "root cached commitment or layout"
    );
    reject_bus(&engine, recursive, recursive.proving_ctx(&[altered], mode)?);
    Ok(())
}
