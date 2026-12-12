//! Two short transforms for a tall Reed-Solomon codeword. Only the
//! coefficient prefix is stored. The rest of the input is implicitly zero.
use p3_dft::{Butterfly, DitButterfly, Radix2DFTSmallBatch, TwoAdicSubgroupDft};
use p3_field::{PackedValue, TwoAdicField};
use p3_matrix::dense::RowMajorMatrix;
use p3_maybe_rayon::prelude::*;
use p3_util::{log2_strict_usize, reverse_bits_len};

fn roots<F: TwoAdicField>(omega: F, log_n: usize, n: usize) -> Vec<Vec<F>> {
    (1..=log2_strict_usize(n))
        .map(|l| {
            omega
                .exp_power_of_2(log_n - l)
                .powers()
                .take(1 << (l - 1))
                .collect()
        })
        .collect()
}

// Input rows are bit reversed. When only a 1/2^skip prefix is live,
// the first skip layers simply broadcast each live row.
fn transform<F: TwoAdicField>(data: &mut [F], width: usize, roots: &[Vec<F>], skip: usize) {
    for twiddles in &roots[skip..] {
        let half = twiddles.len() * width;
        for pair in data.chunks_exact_mut(2 * half) {
            let (lo, hi) = pair.split_at_mut(half);
            for ((x, y), &w) in lo
                .chunks_exact_mut(width)
                .zip(hi.chunks_exact_mut(width))
                .zip(twiddles)
            {
                DitButterfly(w).apply_to_rows(x, y);
            }
        }
    }
}

/// For N = A B, write the coefficient index as a B + b and the frequency
/// as j + A k. The exponent modulo N then splits into B a j + b j + A b k.
/// Compute the A-point transforms across a, twist by omega^(b j), then
/// transform across b. The final rows are already in natural query order.
pub(crate) fn encode<F: TwoAdicField>(
    mut input: Vec<F>,
    width: usize,
    log_n: usize,
) -> RowMajorMatrix<F> {
    let n = 1 << log_n;
    assert!(input.len().is_multiple_of(width));
    let skip = log_n
        .checked_sub(log2_strict_usize(input.len() / width))
        .expect("codeword shorter than coefficient prefix");
    // Keep the stock path for short or very wide batches and when
    // the live rows would not span the second transform.
    if log_n < 14 || skip > log_n.div_ceil(2) || width > 64 {
        input.resize(n * width, F::ZERO);
        return Radix2DFTSmallBatch::default().dft_batch(RowMajorMatrix::new(input, width));
    }
    let log_b = (log_n / 2).min(11);
    let b = 1usize << log_b;
    let a = n / b;
    let omega = F::two_adic_generator(log_n);
    let powers = roots(omega, log_n, a);
    let mut out = F::zero_vec(n * width);
    // Gather adjacent columns together, so even narrow codewords get
    // packed butterflies. A tile owns its complete output rows.
    let lanes = F::Packing::WIDTH;
    let group = (lanes >> width.trailing_zeros())
        .max(1)
        .min(1 << (64usize / width).ilog2())
        .min(b);
    let pitch = width * group;
    out.par_chunks_exact_mut(a * pitch)
        .enumerate()
        .for_each(|(panel, dst)| {
            let mut scratch = F::zero_vec(a * pitch);
            for (i, chunk) in scratch.chunks_exact_mut(pitch << skip).enumerate() {
                let offset = reverse_bits_len(i, log_n - log_b - skip) * b * width + panel * pitch;
                for row in chunk.chunks_exact_mut(pitch) {
                    row.copy_from_slice(&input[offset..offset + pitch]);
                }
            }
            transform(&mut scratch, pitch, &powers, skip);
            for (r, row) in dst.chunks_exact_mut(a * width).enumerate() {
                let step = omega.exp_u64((panel * group + r) as u64);
                for ((to, src), weight) in row
                    .chunks_exact_mut(width)
                    .zip(scratch.chunks_exact(pitch))
                    .zip(step.powers())
                {
                    for (v, &x) in to.iter_mut().zip(&src[r * width..]) {
                        *v = x * weight;
                    }
                }
            }
        });
    drop(input);

    // Divide the matrix into disjoint column panels. Copy a panel into
    // cache in bit-reversed order and write it back once after all layers.
    // Group panels into bands to bound the number of row references.
    // Leave multiple bands per worker even for narrow matrices.
    let tile = 32;
    let band = tile * ((a * width / tile) / (2 * current_num_threads())).clamp(1, 32);
    let mut panels: Vec<Vec<&mut [F]>> = (0..(a * width).div_ceil(band))
        .map(|_| Vec::with_capacity(b))
        .collect();
    for row in out.chunks_exact_mut(a * width) {
        for (panel, piece) in panels.iter_mut().zip(row.chunks_mut(band)) {
            panel.push(piece);
        }
    }
    panels.into_par_iter().for_each(|mut rows| {
        let mut buf = F::zero_vec(tile * b);
        for col in (0..rows[0].len()).step_by(tile) {
            let w = tile.min(rows[0].len() - col);
            let scratch = &mut buf[..w * b];
            for (i, row) in scratch.chunks_exact_mut(w).enumerate() {
                row.copy_from_slice(&rows[reverse_bits_len(i, log_b)][col..col + w]);
            }
            transform(scratch, w, &powers[..log_b], 0);
            for (row, src) in rows.iter_mut().zip(scratch.chunks_exact(w)) {
                row[col..col + w].copy_from_slice(src);
            }
        }
    });
    RowMajorMatrix::new(out, width)
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_baby_bear::BabyBear as F;
    use p3_field::PrimeCharacteristicRing;
    #[test]
    fn padded_codewords_match_batch_dft() {
        for (log_n, width, skip) in [
            (14, 3, 7),
            (14, 3, 8),
            (14, 65, 2),
            (12, 1, 1),
            (14, 3, 2),
            (15, 4, 0),
            (16, 8, 3),
            (17, 9, 4),
            (18, 1, 6),
            (23, 1, 2),
        ] {
            let mut input: Vec<F> = (0..width * (1 << (log_n - skip)))
                .map(|i| F::from_usize(i).square() + F::from_usize(i * 7 + 1))
                .collect();
            let output = encode(input.clone(), width, log_n);
            input.resize(width << log_n, F::ZERO);
            let want = Radix2DFTSmallBatch::default().dft_batch(RowMajorMatrix::new(input, width));
            assert_eq!(output.values, want.values);
        }
    }
}
