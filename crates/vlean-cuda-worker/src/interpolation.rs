//! OpenVM a6b4761, cuda/src/mle_interpolate.cu, addresses an element as
//! `col * padded_height + row` in uint32_t. At height 2^25 the 129th
//! column would overwrite column zero. The transform acts independently
//! on each column, so launch consecutive slices on the original stream.
//! Remove these link wrappers when the backend uses wide offsets.
use openvm_cuda_backend::prelude::F;
use openvm_cuda_common::stream::cudaStream_t;

fn chunks(width: u16, padded_height: u32, mut launch: impl FnMut(usize, u16) -> i32) -> i32 {
    if width == 0 || padded_height == 0 {
        return 1; // cudaErrorInvalidValue
    }
    let stride = padded_height as usize;
    let limit = ((1u64 << 32) / u64::from(padded_height)).min(u16::MAX as u64) as u16;
    #[cfg(test)]
    let limit = limit.min(tests::COLUMN_LIMIT.get());
    let mut col = 0;
    while col < width {
        let count = (width - col).min(limit);
        #[cfg(test)]
        tests::LAUNCHES.set(tests::LAUNCHES.get() + 1);
        let status = launch(usize::from(col) * stride, count);
        if status != 0 {
            return status;
        }
        col += count;
    }
    0
}

// Signatures mirror openvm-cuda-backend/src/cuda/mle_interpolate.rs.
// The linker redirects only this worker's calls. The __real_ symbols
// resolve to the original launchers, including their argument checks.
macro_rules! wrap {
    ($wrapper:ident, $real:ident, $stride:ident, $($arg:ident: $ty:ty),+) => {
        extern "C" {
            fn $real(buf: *mut F, width: u16, $($arg: $ty),+) -> i32;
        }

        #[no_mangle]
        unsafe extern "C" fn $wrapper(buf: *mut F, width: u16, $($arg: $ty),+) -> i32 {
            chunks(width, $stride, |offset, count| {
                // SAFETY: the caller provides width columns of padded_height
                // elements. Each submatrix is disjoint and inside that buffer.
                unsafe { $real(buf.wrapping_add(offset), count, $($arg),+) }
            })
        }
    };
}

wrap!(__wrap__mle_interpolate_fused_2d, __real__mle_interpolate_fused_2d, padded_height,
    padded_height: u32, log_stride: u32, start_step: u32, num_stages: u32,
    to_coeff: bool, right_pad: bool, stream: cudaStream_t);
wrap!(__wrap__mle_interpolate_shared_2d, __real__mle_interpolate_shared_2d, padded_height,
    padded_height: u32, log_stride: u32, start_log_step: u32, end_log_step: u32,
    to_coeff: bool, right_pad: bool, stream: cudaStream_t);
wrap!(__wrap__mle_interpolate_stage_2d, __real__mle_interpolate_stage_2d, padded_height,
    height: u32, padded_height: u32, step: u32, to_coeff: bool, stream: cudaStream_t);

#[cfg(test)]
mod tests {
    use super::*;
    use openvm_cuda_common::{
        copy::{MemCopyD2H, MemCopyH2D},
        stream::GpuDeviceCtx,
    };
    use p3_field::PrimeCharacteristicRing;

    thread_local! {
        pub(super) static COLUMN_LIMIT: std::cell::Cell<u16> = const { std::cell::Cell::new(u16::MAX) };
        pub(super) static LAUNCHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    #[test]
    fn backend_tiles_all_three_launchers() -> eyre::Result<()> {
        // At this height the backend calls each launcher once. Exercise a
        // partial final tile without allocating a 16 GiB test matrix.
        const N: usize = 13;
        const HEIGHT: usize = 1 << N;
        let ctx = GpuDeviceCtx::for_current_device()?;
        let mut expected = (0..5 * HEIGHT)
            .map(|i| F::from_usize(i * i + 7))
            .collect::<Vec<_>>();
        let mut buffer = expected.to_device_on(&ctx)?;
        COLUMN_LIMIT.set(2);
        LAUNCHES.set(0);
        let result = openvm_cuda_backend::poly::mle_evals_to_coeffs_inplace(&mut buffer, N, &ctx);
        COLUMN_LIMIT.set(u16::MAX);
        result?;
        assert_eq!(LAUNCHES.get(), 9);
        for col in expected.as_chunks_mut::<HEIGHT>().0 {
            for bit in 0..N {
                let step = 1 << bit;
                for pair in col.chunks_exact_mut(2 * step) {
                    let (lo, hi) = pair.split_at_mut(step);
                    for (dst, src) in hi.iter_mut().zip(lo) {
                        *dst -= *src;
                    }
                }
            }
        }
        let actual = buffer.to_host_on(&ctx)?;
        assert_eq!(actual, expected);
        Ok(())
    }

    #[test]
    fn covers_wide_matrices_and_stops_on_launch_error() {
        for width in [1, 127, 128, 129, 241, 256, 257, u16::MAX] {
            let mut first = 0usize;
            let height = 1 << 25;
            assert_eq!(
                chunks(width, height, |offset, n| {
                    assert_eq!(offset, first);
                    assert!(n > 0 && n <= 128);
                    first += usize::from(n) * height as usize;
                    0
                }),
                0
            );
            assert_eq!(first, usize::from(width) * height as usize);
        }
        let mut calls = 0;
        assert_eq!(
            chunks(300, 1 << 25, |offset, _| {
                calls += 1;
                if offset == 0 {
                    0
                } else {
                    42
                }
            }),
            42
        );
        assert_eq!(calls, 2);
    }
}
