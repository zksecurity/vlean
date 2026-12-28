//! Kernel tables generated on the device from compact host requests.
use eyre::{ensure, eyre, Result, WrapErr};
use openvm_cuda_backend::{base::DeviceMatrix, prelude::F};
use openvm_cuda_common::{
    copy::{MemCopyD2H, MemCopyH2D},
    d_buffer::DeviceBuffer,
    error::check,
    stream::{cudaStream_t, GpuDeviceCtx},
};
use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
use rayon::prelude::*;
use vlean_circuit::{KernelCircuit, SC};
use vlean_gpu_witness::kernel::poseidon::{PoseidonRequest, PoseidonRequests};

extern "C" {
    fn _vlean_kernel_poseidon2_trace(
        trace: *mut F,
        height: usize,
        width: usize,
        requests: *const PoseidonRequest,
        num_requests: usize,
        wrong_outputs: *mut u32,
        stream: cudaStream_t,
    ) -> i32;
}

/// Computes the Poseidon2 table of a kernel batch on the device.
pub struct PoseidonTracer {
    reference: Option<(KernelCircuit, MultiStarkVerifyingKey<SC>)>,
}

impl PoseidonTracer {
    /// With a reference circuit and its key, every table is read back and compared with the CPU
    /// table cell by cell.
    pub fn new(reference: Option<(KernelCircuit, MultiStarkVerifyingKey<SC>)>) -> Self {
        Self { reference }
    }

    /// The table of `requests`, complete when this returns. Fails when a request claims a wrong
    /// output.
    pub fn trace(
        &self,
        requests: &PoseidonRequests,
        ctx: &GpuDeviceCtx,
    ) -> Result<DeviceMatrix<F>> {
        let rows = requests.rows();
        let matrix = DeviceMatrix::with_capacity_on(requests.height(), requests.width(), ctx);
        let device_rows = rows.to_device_on(ctx).wrap_err("upload hash requests")?;
        let wrong = DeviceBuffer::<u32>::with_capacity_on(1, ctx);
        wrong.fill_zero_on(ctx)?;
        // SAFETY: the matrix holds height * width cells, `device_rows` holds every request and
        // both live on this stream until the read below has synchronized it.
        check(unsafe {
            _vlean_kernel_poseidon2_trace(
                matrix.buffer().as_mut_ptr(),
                requests.height(),
                requests.width(),
                device_rows.as_ptr(),
                rows.len(),
                wrong.as_mut_ptr(),
                ctx.stream.as_raw(),
            )
        })
        .wrap_err("generate the Poseidon2 table")?;
        let wrong = wrong.to_host_on(ctx)?[0];
        ensure!(
            wrong == 0,
            "{wrong} Poseidon2 requests claim a wrong output"
        );
        if let Some((circuit, vk)) = &self.reference {
            let expected = requests.trace(circuit, vk)?.matrix;
            compare(&matrix.to_host_on(ctx)?, &expected.values, expected.width)?;
        }
        Ok(matrix)
    }
}

/// Compare a column-major device matrix with a row-major host matrix.
pub(crate) fn compare(device: &[F], host: &[F], width: usize) -> Result<()> {
    ensure!(
        width != 0 && device.len() == host.len() && host.len().is_multiple_of(width),
        "the device table has {} cells, the CPU table {}",
        device.len(),
        host.len()
    );
    let height = host.len() / width;
    let difference = (0..height)
        .into_par_iter()
        .flat_map_iter(|row| (0..width).map(move |column| (row, column)))
        .find_first(|&(row, column)| device[column * height + row] != host[row * width + column]);
    match difference {
        None => Ok(()),
        Some((row, column)) => Err(eyre!(
            "the device table differs from the CPU table at row {row}, column {column}: {} and {}",
            device[column * height + row],
            host[row * width + column]
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::run::KernelKeys;
    use openvm_stark_backend::p3_field::PrimeCharacteristicRing;
    use vlean_circuit::air::Bus;
    use vlean_gpu_witness::kernel::interactions::LookupCounts;

    /// Distinct inputs, with the zero and the largest limbs among them.
    fn counts(circuit: &KernelCircuit, n: u32) -> LookupCounts {
        (0..n)
            .map(|i| {
                let input: [F; 16] = std::array::from_fn(|j| match i {
                    0 => F::ZERO,
                    1 => -F::ONE,
                    _ => F::from_u32(i) * F::from_u32(0x1234_5671 + j as u32) + F::from_usize(j),
                });
                let output = circuit.poseidon().permute(input);
                let message = input.iter().chain(&output[..8]).copied().collect();
                (
                    (Bus::Compress.index(), message),
                    F::from_u32(i % 5) - F::ONE,
                )
            })
            .collect()
    }

    /// Needs a CUDA device.
    #[test]
    fn device_table_matches_every_cpu_cell() -> Result<()> {
        let circuit = KernelCircuit::new();
        let vk = KernelKeys::new()?.proving_key().get_vk();
        let ctx = GpuDeviceCtx::for_current_device()?;
        let mut wrong = counts(&circuit, 100);
        let requests = |counts: &mut LookupCounts| -> Result<PoseidonRequests> {
            PoseidonRequests::take(&vk, counts)?.ok_or_else(|| eyre!("no requests"))
        };
        // One row, a full table, padding, and more rows than one block of threads.
        let mut tables = Vec::new();
        for n in [1, 2, 3, 256, 257, 70_000] {
            tables.push(requests(&mut counts(&circuit, n))?);
        }
        let key = wrong
            .iter()
            .find(|(_, mult)| **mult != F::ZERO)
            .map(|(key, _)| key.clone())
            .unwrap();
        let mult = wrong.remove(&key).unwrap();
        let (bus, mut message) = key;
        message[23] += F::ONE;
        wrong.insert((bus, message), mult);
        let wrong = requests(&mut wrong)?;

        let tracer = PoseidonTracer::new(Some((circuit, vk)));
        for table in &tables {
            tracer.trace(table, &ctx)?;
        }
        let error = tracer.trace(&wrong, &ctx).map(drop).unwrap_err();
        ensure!(
            error.to_string() == "1 Poseidon2 requests claim a wrong output",
            "{error:#}"
        );
        Ok(())
    }

    #[test]
    fn comparison_reports_the_first_differing_cell() {
        let host: Vec<F> = (0..6).map(F::from_u32).collect();
        let mut device: Vec<F> = [0, 3, 1, 4, 2, 5].map(F::from_u32).to_vec();
        compare(&device, &host, 3).unwrap();
        device[3] = F::ZERO;
        let error = compare(&device, &host, 3).unwrap_err().to_string();
        assert!(error.contains("row 1, column 1"), "{error}");
        assert!(compare(&device[..3], &host, 3).is_err());
    }
}
