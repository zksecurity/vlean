//! CPU implementation of OpenVM's fractional_sumcheck_gkr::fractional_sumcheck.
//! The input is consumed. Keep siblings adjacent and fold their four coordinates
//! together, avoiding the generic sumcheck's transposes and per-point allocations.
use openvm_stark_backend::{
    proof::GkrLayerClaims,
    prover::{
        error::LogupZerocheckError,
        fractional_sumcheck_gkr::{Frac, FracSumcheckProof},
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
            let mut prefix = SC::EF::ONE;
            let mut polys = Vec::with_capacity(round);
            for (j, &x) in xi.iter().enumerate() {
                let mut values = evaluate(&layer, &xi[j + 1..], lambda);
                // eq(x, t) = x + (t - 1)(2x - 1). The already fixed
                // coordinates contribute the same factor to every term.
                let slope = x + x - SC::EF::ONE;
                let mut eq = x;
                for value in &mut values {
                    *value *= prefix * eq;
                    eq += slope;
                }
                for value in values {
                    transcript.observe_ext(value);
                }
                polys.push(values);
                let r = transcript.sample_ext();
                next.push(r);
                prefix *= x + (r - SC::EF::ONE) * slope;
                let pairs = layer.par_chunks_exact(4);
                #[cfg(feature = "parallel")]
                let pairs = pairs.with_min_len(256);
                layer = pairs
                    .map(|pair| {
                        std::array::from_fn::<_, 2, _>(|i| {
                            let (a, b) = (pair[i], pair[i + 2]);
                            Frac::new(a.p + r * (b.p - a.p), a.q + r * (b.q - a.q))
                        })
                    })
                    .collect::<Vec<_>>()
                    .into_flattened();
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

// Sum over the still-free coordinates, factoring eq into low bits
// within a tile and high bits constant across the whole tile. This
// avoids allocating and folding an equality vector as large as the layer.
fn evaluate<F: Field>(layer: &[Frac<F>], suffix: &[F], lambda: F) -> [F; 3] {
    let split = (suffix.len() / 2).min(8);
    let low = crate::eq_table(&suffix[..split], F::ONE);
    let high = crate::eq_table(&suffix[split..], F::ONE);
    debug_assert_eq!(layer.len(), 4 * low.len() * high.len());
    let tiles = layer.par_chunks_exact(4 * low.len()).zip(&high);
    #[cfg(feature = "parallel")]
    let tiles = tiles.with_min_len(256 / low.len());
    let evaluations = tiles.map(|(tile, &scale)| {
        let mut samples = [F::ZERO; 3];
        for (&weight, &[a0, b0, a1, b1]) in low.iter().zip(tile.as_chunks::<4>().0) {
            // The batched numerator is ap*bq + aq*(bp + lambda*bq).
            // Combine the second sibling's coordinates before interpolation.
            let coords = |a: Frac<F>, b: Frac<F>| [a.p, a.q, b.p + lambda * b.q, b.q];
            let zero = coords(a0, b0);
            let mut v = coords(a1, b1);
            let delta: [_; 4] = std::array::from_fn(|i| v[i] - zero[i]);
            for sample in &mut samples {
                *sample += weight * (v[0] * v[3] + v[1] * v[2]);
                for i in 0..4 {
                    v[i] += delta[i];
                }
            }
        }
        samples.map(|s| scale * s)
    });
    let add = |a: [F; 3], b: [F; 3]| std::array::from_fn(|i| a[i] + b[i]);
    #[cfg(feature = "parallel")]
    return evaluations.reduce(|| [F::ZERO; 3], add);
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
