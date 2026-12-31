//! Shared transcript-observed blinded coefficient table AIR (`BlindedCoeffTableAir`).
//!
//! Observes `blinded_message || blinded_randomness` (`poly_id = 0`) followed by each
//! `blinded_masks[id].0 || blinded_masks[id].1` (`poly_id = 1 + id`) in the exact native order of
//! `vlean_zk_verify::verifier`, and serves `(proof_idx, poly_id, coeff_idx, val)` on
//! `BlindedCoeffLookupBus` to BOTH `BaseCaseTargetAir` and `BaseCaseSpotCheckAir` so every Horner
//! evaluation is bound to the exact transcript-observed blinded vector.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit::bus::{TranscriptBus, TranscriptBusMessage};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{D_EF, EF, F};

use crate::{base_case_target::BlindedCoeffLookupBus, ef_to_array};

/// Bus emitting end-of-proof summary `(proof_idx, tidx_start, total_coeffs, num_polys)` once all
/// blinded coefficients have been consumed directly from `TranscriptBus`.
#[derive(Clone, Copy, Debug)]
pub struct BlindedTranscriptBus(pub PermutationCheckBus);

impl BlindedTranscriptBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct BlindedCoeffTableCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub poly_id: T,
    pub coeff_idx: T,
    /// Monotonic sequential index across all blinded coefficients of `proof_idx`.
    pub seq_idx: T,
    /// Transcript offset at this coefficient (`tidx_start + 4 * seq_idx`) and carried `tidx_start`.
    pub tidx: T,
    pub tidx_start: T,
    pub is_first_in_proof: T,
    pub is_last_in_proof: T,
    pub is_first_in_poly: T,
    pub is_cont_proof: T,
    pub is_cont_poly: T,
    /// Total lookup multiplicity served on `BlindedCoeffLookupBus` (sum of Target + SpotCheck reads).
    pub num_lookups: T,
    pub val: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct BlindedCoeffTableAir {
    pub lookup_bus: BlindedCoeffLookupBus,
    pub raw_transcript_bus: TranscriptBus,
    pub transcript_bus: BlindedTranscriptBus,
}

impl BaseAir<F> for BlindedCoeffTableAir {
    fn width(&self) -> usize {
        BlindedCoeffTableCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for BlindedCoeffTableAir {}
impl PartitionedBaseAir<F> for BlindedCoeffTableAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for BlindedCoeffTableAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &BlindedCoeffTableCols<AB::Var> = (*loc).borrow();
            let nr: &BlindedCoeffTableCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [
            l.is_valid,
            l.is_first_in_proof,
            l.is_last_in_proof,
            l.is_first_in_poly,
            l.is_cont_proof,
            l.is_cont_poly,
        ] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(
            l.is_cont_proof,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_proof),
        );
        builder.assert_eq(
            l.is_cont_poly,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_poly),
        );
        builder.when_first_row().assert_zero(l.is_cont_proof);
        builder.when_first_row().assert_zero(l.is_cont_poly);
        builder.when(l.is_first_in_proof).assert_one(l.is_valid);
        builder.when(l.is_last_in_proof).assert_one(l.is_valid);
        builder
            .when(l.is_first_in_proof)
            .assert_one(l.is_first_in_poly);
        builder.when(l.is_first_in_proof).assert_zero(l.poly_id);
        builder.when(l.is_first_in_proof).assert_zero(l.seq_idx);
        builder
            .when(l.is_first_in_proof)
            .assert_eq(l.tidx, l.tidx_start);
        builder.when(l.is_first_in_poly).assert_one(l.is_valid);
        builder.when(l.is_first_in_poly).assert_zero(l.coeff_idx);

        // Continuing same proof: sequential seq_idx, tidx + 4, and monotonic poly_id
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_zero(l.is_last_in_proof);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.seq_idx, l.seq_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_usize(D_EF));
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.tidx_start, l.tidx_start);
        builder
            .when_transition()
            .when(n.is_cont_poly)
            .assert_eq(n.poly_id, l.poly_id);
        builder
            .when_transition()
            .when(n.is_cont_poly)
            .assert_eq(n.coeff_idx, l.coeff_idx + AB::Expr::ONE);
        let new_poly_same_proof = n.is_cont_proof - n.is_cont_poly;
        builder
            .when_transition()
            .when(new_poly_same_proof)
            .assert_eq(n.poly_id, l.poly_id + AB::Expr::ONE);
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont_proof)
            .assert_one(l.is_last_in_proof);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last_in_proof);

        // Consume all 4 limbs directly from TranscriptBus on every valid row
        for k in 0..D_EF {
            self.raw_transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(k),
                    value: l.val[k].into(),
                    is_sample: AB::Expr::ZERO,
                },
                l.is_valid,
            );
        }

        // Serve lookup keys to BaseCaseTargetAir + BaseCaseSpotCheckAir
        let mut lmsg = Vec::with_capacity(3 + D_EF);
        lmsg.push(l.proof_idx.into());
        lmsg.push(l.poly_id.into());
        lmsg.push(l.coeff_idx.into());
        lmsg.extend(l.val.map(Into::into));
        self.lookup_bus
            .0
            .add_key_with_lookups(builder, lmsg, l.num_lookups);

        // Emit one end-of-proof summary `(proof_idx, tidx_start, total_coeffs, num_polys)`
        self.transcript_bus.0.send(
            builder,
            [
                l.proof_idx.into(),
                l.tidx_start.into(),
                l.seq_idx + AB::Expr::ONE,
                l.poly_id + AB::Expr::ONE,
            ],
            l.is_last_in_proof,
        );
    }
}

/// Blinded polynomials of one proof (`polys[0] = f*_full`, `polys[1 + id] = xi*_id_full`),
/// paired with per-coefficient lookup multiplicities.
#[derive(Clone, Debug)]
pub struct ProofBlindedPolys {
    pub proof_idx: usize,
    pub tidx_start: usize,
    pub polys: Vec<Vec<(EF, usize)>>,
}

pub fn generate_blinded_coeff_trace(
    proofs: &[ProofBlindedPolys],
    min_height: usize,
) -> Result<RowMajorMatrix<F>> {
    let mut rows: Vec<BlindedCoeffTableCols<F>> = Vec::new();
    for p in proofs {
        ensure!(
            !p.polys.is_empty(),
            "proof {} has no blinded polys",
            p.proof_idx
        );
        let total_coeffs: usize = p.polys.iter().map(Vec::len).sum();
        let mut seq = 0usize;
        for (poly_id, poly) in p.polys.iter().enumerate() {
            ensure!(!poly.is_empty(), "empty blinded poly {poly_id}");
            for (coeff_idx, &(val, mult)) in poly.iter().enumerate() {
                let first_proof = seq == 0;
                let last_proof = seq + 1 == total_coeffs;
                let first_poly = coeff_idx == 0;
                rows.push(BlindedCoeffTableCols {
                    is_valid: F::ONE,
                    proof_idx: F::from_usize(p.proof_idx),
                    poly_id: F::from_usize(poly_id),
                    coeff_idx: F::from_usize(coeff_idx),
                    seq_idx: F::from_usize(seq),
                    tidx: F::from_usize(p.tidx_start + D_EF * seq),
                    tidx_start: F::from_usize(p.tidx_start),
                    is_first_in_proof: F::from_bool(first_proof),
                    is_last_in_proof: F::from_bool(last_proof),
                    is_first_in_poly: F::from_bool(first_poly),
                    is_cont_proof: F::from_bool(!first_proof),
                    is_cont_poly: F::from_bool(!first_poly),
                    num_lookups: F::from_usize(mult),
                    val: ef_to_array(val),
                });
                seq += 1;
            }
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, BlindedCoeffTableCols::default());
    let width = BlindedCoeffTableCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.poly_id,
            r.coeff_idx,
            r.seq_idx,
            r.tidx,
            r.tidx_start,
            r.is_first_in_proof,
            r.is_last_in_proof,
            r.is_first_in_poly,
            r.is_cont_proof,
            r.is_cont_poly,
            r.num_lookups,
        ]);
        flat.extend_from_slice(&r.val);
    }
    Ok(RowMajorMatrix::new(flat, width))
}
