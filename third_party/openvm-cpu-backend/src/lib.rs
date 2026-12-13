#![allow(
    // Keep the release device constructor and slice handling verbatim.
    clippy::redundant_field_names,
    clippy::chunks_exact_to_as_chunks,
    clippy::type_complexity,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::useless_conversion,
    clippy::unnecessary_cast,
    clippy::wrong_self_convention
)]
//! Row-major CPU prover backend for the SWIRL proof system.
//!
//! This crate provides [`CpuBackend`] and [`CpuDevice`], a prover backend that uses
//! row-major matrix layout for the constraint evaluation hot path (logup_zerocheck).
//! This gives significantly better cache locality and enables SIMD vectorization
//! via plonky3's `PackedField`.
//!
//! At PCS boundaries (trace commitment, WHIR opening), the row-major matrices are
//! converted to column-major format, which is a one-time cost.

mod backend;
mod device;
mod encode;
mod main_trace;
pub use main_trace::prove_main;
pub mod error;
pub mod logup_zerocheck;
pub mod merkle;
mod pcs_data;
mod row_major_ops;
mod stacked_reduction;
mod two_adic;
mod whir;

pub use backend::*;
pub use device::*;
pub use error::CpuProverError;

/// Evaluate scale * eq(point, y) in little-endian bit order. Both the
/// WHIR and GKR provers use this on each half of a split equality table.
fn eq_table<F: p3_field::Field>(point: &[F], scale: F) -> Vec<F> {
    let mut values = F::zero_vec(1 << point.len());
    values[0] = scale;
    for (j, &x) in point.iter().enumerate() {
        let (lo, hi) = values[..2 << j].split_at_mut(1 << j);
        for (a, b) in lo.iter_mut().zip(hi) {
            *b = *a * x;
            *a -= *b;
        }
    }
    values
}
