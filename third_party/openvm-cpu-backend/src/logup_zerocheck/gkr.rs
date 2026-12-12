//! CPU implementation of OpenVM's fractional_sumcheck_gkr::fractional_sumcheck.
//! The input is consumed. Keep siblings adjacent and fold their four coordinates
//! together, avoiding the generic sumcheck's transposes and per-point allocations.
use openvm_stark_backend::{
    proof::GkrLayerClaims,
    prover::{
        error::LogupZerocheckError,
        fractional_sumcheck_gkr::{Frac, FracSumcheckProof},
        poly::evals_eq_hypercube,
    },
    FiatShamirTranscript, StarkProtocolConfig,
};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_maybe_rayon::prelude::*;

#[tracing::instrument(level = "info", skip_all)]
pub(super) fn fractional_sumcheck<SC: StarkProtocolConfig, TS: FiatShamirTranscript<SC>>(
    transcript: &mut TS,
    leaves: Vec<Frac<SC::EF>>,
) -> Result<(FracSumcheckProof<SC>, Vec<SC::EF>), LogupZerocheckError> {
    let mut proof = FracSumcheckProof {
        fractional_sum: (SC::EF::ZERO, SC::EF::ONE),
        claims_per_layer: vec![],
        sumcheck_polys: vec![],
    };
    if leaves.is_empty() {
        return Ok((proof, vec![]));
    }
    assert!(leaves.len().is_power_of_two() && leaves.len() >= 2);
    let mut layers = vec![leaves];
    while layers.last().unwrap().len() > 2 {
        let children = layers.last().unwrap();
        let parents = children
            .par_chunks_exact(2)
            .map(|pair| pair[0] + pair[1])
            .collect();
        layers.push(parents);
    }
    let top = layers.last().unwrap();
    let root = top[0] + top[1];
    if root.p != SC::EF::ZERO {
        return Err(LogupZerocheckError::NonZeroRootSum);
    }
    proof.fractional_sum = (root.p, root.q);
    transcript.observe_ext(root.q);
    let mut xi = Vec::new();
    for (round, mut layer) in layers.into_iter().rev().enumerate() {
        let mut next = Vec::with_capacity(round + 1);
        // The first coordinate is sampled after the layer's four claims.
        next.push(SC::EF::ZERO);
        if round != 0 {
            let lambda = transcript.sample_ext();
            let mut eq = evals_eq_hypercube(&xi);
            let mut polys = Vec::with_capacity(round);
            for _ in 0..round {
                let values = evaluate(&layer, &eq, lambda);
                for value in values {
                    transcript.observe_ext(value);
                }
                polys.push(values);
                let r = transcript.sample_ext();
                next.push(r);
                let mut folded = vec![Frac::default(); layer.len() / 2];
                folded
                    .par_chunks_exact_mut(2)
                    .zip(layer.par_chunks_exact(4))
                    .for_each(|(out, pair)| {
                        for i in 0..2 {
                            let (a, b) = (pair[i], pair[i + 2]);
                            out[i] = Frac::new(a.p + r * (b.p - a.p), a.q + r * (b.q - a.q));
                        }
                    });
                layer = folded;
                eq = eq
                    .par_chunks_exact(2)
                    .map(|a| a[0] + r * (a[1] - a[0]))
                    .collect();
            }
            proof.sumcheck_polys.push(polys);
        }
        let [a, b] = layer[..] else { unreachable!() };
        for value in [a.p, a.q, b.p, b.q] {
            transcript.observe_ext(value);
        }
        proof.claims_per_layer.push(GkrLayerClaims {
            p_xi_0: a.p,
            q_xi_0: a.q,
            p_xi_1: b.p,
            q_xi_1: b.q,
        });
        next[0] = transcript.sample_ext();
        xi = next;
    }
    Ok((proof, xi))
}

// Each coordinate is affine in the round variable. Step from x=1 to 2 to 3
// by adding the same difference, including for the equality polynomial.
fn evaluate<F: Field>(layer: &[Frac<F>], eq: &[F], lambda: F) -> [F; 3] {
    let evaluations = layer
        .par_chunks_exact(4)
        .zip(eq.par_chunks_exact(2))
        .map(|(p, e)| {
            let mut a = p[2];
            let mut b = p[3];
            let mut w = e[1];
            std::array::from_fn(|_| {
                let sum = a + b;
                let value = w * (sum.p + lambda * sum.q);
                a.p += p[2].p - p[0].p;
                a.q += p[2].q - p[0].q;
                b.p += p[3].p - p[1].p;
                b.q += p[3].q - p[1].q;
                w += e[1] - e[0];
                value
            })
        });
    let add = |a: [F; 3], b: [F; 3]| std::array::from_fn(|i| a[i] + b[i]);
    #[cfg(feature = "parallel")]
    return evaluations.with_min_len(256).reduce(|| [F::ZERO; 3], add);
    #[cfg(not(feature = "parallel"))]
    evaluations.fold([F::ZERO; 3], add)
}
#[cfg(test)]
mod tests {
    use super::*;
    use openvm_stark_backend::prover::fractional_sumcheck_gkr as upstream;
    use openvm_stark_sdk::config::baby_bear_poseidon2::{
        default_duplex_sponge, BabyBearPoseidon2Config as SC, EF,
    };

    #[test]
    fn matches_release_transcript() {
        for size in [0, 2, 4, 32, 2048] {
            // Pair nonadjacent fractions with their negatives.
            let leaves = (0..size)
                .map(|i| {
                    let j = i % (size / 2);
                    let p = EF::from_usize(j * j + 3);
                    Frac::new(if i < size / 2 { p } else { -p }, EF::from_usize(j * 7 + 5))
                })
                .collect::<Vec<_>>();
            let mut reference = default_duplex_sponge();
            let mut actual = reference.clone();
            let (expected, xi) =
                upstream::fractional_sumcheck::<SC, _>(&mut reference, &leaves, true).unwrap();
            let (proof, point) = fractional_sumcheck::<SC, _>(&mut actual, leaves).unwrap();
            assert_eq!(expected.fractional_sum, proof.fractional_sum);
            assert_eq!(expected.claims_per_layer, proof.claims_per_layer);
            assert_eq!(expected.sumcheck_polys, proof.sumcheck_polys);
            assert_eq!(xi, point);
            assert_eq!(
                FiatShamirTranscript::<SC>::sample_ext(&mut reference),
                FiatShamirTranscript::<SC>::sample_ext(&mut actual)
            );
        }
        let one = Frac::new(EF::ONE, EF::ONE);
        assert!(matches!(
            fractional_sumcheck::<SC, _>(&mut default_duplex_sponge(), vec![one, one]),
            Err(LogupZerocheckError::NonZeroRootSum)
        ));
    }
}
