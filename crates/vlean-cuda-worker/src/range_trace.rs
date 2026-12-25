//! The range tables of a kernel batch, counted on the device from the tables already there.
mod program;

use eyre::{ensure, eyre, Result, WrapErr};
use openvm_cuda_backend::{base::DeviceMatrix, prelude::F, GpuBackend};
use openvm_cuda_common::{
    copy::{MemCopyD2H, MemCopyH2D},
    d_buffer::DeviceBuffer,
    error::check,
    stream::{cudaStream_t, GpuDeviceCtx},
};
use openvm_stark_backend::{
    keygen::types::MultiStarkVerifyingKey,
    prover::{AirProvingContext, MatrixDimensions},
};
use program::{Op, Program, TABLES};
use std::collections::BTreeSet;
use vlean_circuit::SC;

extern "C" {
    fn _vlean_kernel_range_requests(
        trace: *const F,
        height: usize,
        ops: *const Op,
        num_ops: usize,
        constants: *const F,
        bins: *mut u64,
        out_of_range: *mut u32,
        stream: cudaStream_t,
    ) -> i32;
    fn _vlean_kernel_range_reduce(bins: *mut u64, stream: cudaStream_t) -> i32;
    fn _vlean_kernel_range_table(
        trace: *mut F,
        height: usize,
        table: usize,
        bins: *const u64,
        stream: cudaStream_t,
    ) -> i32;
}

/// Requests that fit in a bin between two reductions. Each adds less than 2^31 to 64 bits, and a
/// reduced bin holds less than one request.
const MAX_REQUESTS: usize = (1 << 33) - 1;

/// Computes both range tables of a kernel batch on the device.
pub struct RangeTracer {
    /// By AIR index.
    programs: Vec<Program>,
}

/// One table to count, with the start of its program in the uploaded buffers.
struct Job<'a> {
    air: usize,
    program: &'a Program,
    matrix: &'a DeviceMatrix<F>,
    ops: usize,
    constants: usize,
}

impl RangeTracer {
    /// Compile the range requests of every AIR of the kernel key.
    pub fn new(vk: &MultiStarkVerifyingKey<SC>) -> Result<Self> {
        Ok(Self {
            programs: program::compile(vk)?,
        })
    }

    /// The Range16 and Range12 tables, complete when this returns. `airs` holds every other active
    /// AIR of the batch. Provider multiplicities may be assigned already, since no request reads
    /// them. Fails when a table requests a value outside a range table.
    pub fn trace(
        &self,
        airs: &[(usize, AirProvingContext<GpuBackend>)],
        ctx: &GpuDeviceCtx,
    ) -> Result<[DeviceMatrix<F>; 2]> {
        let (mut jobs, mut ops, mut constants) = (Vec::new(), Vec::new(), Vec::new());
        let mut seen = BTreeSet::new();
        for (air, context) in airs {
            let air = *air;
            ensure!(
                TABLES.iter().all(|(range, ..)| *range != air),
                "AIR {air} is a range table"
            );
            ensure!(seen.insert(air), "AIR {air} is listed twice");
            let program = self
                .programs
                .get(air)
                .ok_or_else(|| eyre!("AIR {air} is not in the key"))?;
            if program.requests == 0 {
                continue;
            }
            let matrix = &context.common_main;
            ensure!(
                program.width <= matrix.width(),
                "the trace of AIR {air} has {} columns, its range requests read {}",
                matrix.width(),
                program.width
            );
            ensure!(
                program.requests * matrix.height() <= MAX_REQUESTS,
                "AIR {air} has too many range requests"
            );
            jobs.push(Job {
                air,
                program,
                matrix,
                ops: ops.len(),
                constants: constants.len(),
            });
            ops.extend_from_slice(&program.ops);
            constants.extend_from_slice(&program.constants);
        }
        let size: usize = TABLES.iter().map(|(.., size)| size).sum();
        let bins = DeviceBuffer::<u64>::with_capacity_on(size, ctx);
        bins.fill_zero_on(ctx)?;
        if !jobs.is_empty() {
            count(&jobs, &ops, &mut constants, &bins, ctx)?;
        }
        let mut tables = Vec::with_capacity(TABLES.len());
        for (table, (_, _, height)) in TABLES.into_iter().enumerate() {
            let matrix = DeviceMatrix::with_capacity_on(height, 2, ctx);
            // SAFETY: the matrix holds two columns of `height` cells and `bins` one sum per value
            // of both tables. The kernel checks `height`.
            check(unsafe {
                _vlean_kernel_range_table(
                    matrix.buffer().as_mut_ptr(),
                    height,
                    table,
                    bins.as_ptr(),
                    ctx.stream.as_raw(),
                )
            })
            .wrap_err("write a range table")?;
            tables.push(matrix);
        }
        ctx.stream.to_host_sync()?;
        Ok(tables.try_into().expect("one matrix per range table"))
    }
}

/// Add the requests of every job to `bins`.
fn count(
    jobs: &[Job],
    ops: &[Op],
    constants: &mut Vec<F>,
    bins: &DeviceBuffer<u64>,
    ctx: &GpuDeviceCtx,
) -> Result<()> {
    // Device buffers cannot be empty.
    constants.push(F::default());
    let ops = ops.to_device_on(ctx).wrap_err("upload range programs")?;
    let constants = constants
        .to_device_on(ctx)
        .wrap_err("upload range constants")?;
    let out_of_range = DeviceBuffer::<u32>::with_capacity_on(jobs.len(), ctx);
    out_of_range.fill_zero_on(ctx)?;
    let mut pending = 0;
    for (i, job) in jobs.iter().enumerate() {
        let requests = job.program.requests * job.matrix.height();
        if pending + requests > MAX_REQUESTS {
            // SAFETY: `bins` holds one sum per value of both tables.
            check(unsafe { _vlean_kernel_range_reduce(bins.as_mut_ptr(), ctx.stream.as_raw()) })
                .wrap_err("reduce the range counts")?;
            pending = 0;
        }
        pending += requests;
        // SAFETY: the offsets stay within buffers that hold every program and one counter per
        // job. The program reads columns below `matrix.width()`, and all buffers outlive the
        // synchronizing read below.
        check(unsafe {
            _vlean_kernel_range_requests(
                job.matrix.buffer().as_ptr(),
                job.matrix.height(),
                ops.as_ptr().add(job.ops),
                job.program.ops.len(),
                constants.as_ptr().add(job.constants),
                bins.as_mut_ptr(),
                out_of_range.as_mut_ptr().add(i),
                ctx.stream.as_raw(),
            )
        })
        .wrap_err_with(|| format!("count the range requests of AIR {}", job.air))?;
    }
    for (job, wrong) in jobs.iter().zip(out_of_range.to_host_on(ctx)?) {
        ensure!(
            wrong == 0,
            "{wrong} range requests of AIR {} are outside the table",
            job.air
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::run::KernelKeys;
    use openvm_cuda_backend::data_transporter::transport_matrix_h2d_row;
    use openvm_stark_backend::{
        air_builders::symbolic::{
            symbolic_variable::{Entry, SymbolicVariable},
            SymbolicConstraintsDag, SymbolicExpressionDag, SymbolicExpressionNode as Node,
        },
        interaction::Interaction,
        p3_field::PrimeCharacteristicRing,
        p3_matrix::dense::RowMajorMatrix,
    };
    use vlean_circuit::air::Bus;
    use vlean_gpu_witness::kernel::interactions::{count_table, LookupCounts, Trace};

    const WIDTH: usize = 4;

    /// Columns: multiplicity, count, 16-bit value, 12-bit value.
    fn requests(read_multiplicity: bool) -> SymbolicConstraintsDag<F> {
        let variable = |index, offset| {
            let entry = Entry::Main {
                part_index: 0,
                offset,
            };
            Node::Variable(SymbolicVariable::new(entry, index))
        };
        let interaction = |bus: Bus, count, value, count_weight| Interaction {
            message: vec![value],
            count,
            bus_index: bus.index(),
            count_weight,
        };
        let mut interactions = vec![
            interaction(Bus::Expr, 1, 3, 0),
            interaction(Bus::Range, 2, 3, 1),
            interaction(Bus::Range, 2, 4, 1),
            interaction(Bus::Range12, 7, 5, 1),
            interaction(Bus::Range12, 2, 8, 1),
        ];
        if read_multiplicity {
            interactions.push(interaction(Bus::Range, 0, 3, 1));
        }
        SymbolicConstraintsDag {
            constraints: SymbolicExpressionDag {
                nodes: vec![
                    variable(0, 0),
                    Node::Neg {
                        idx: 0,
                        degree_multiple: 1,
                    },
                    variable(1, 0),
                    variable(2, 0),
                    variable(2, 1),
                    variable(3, 0),
                    Node::Constant(F::from_u32(4095)),
                    Node::Mul {
                        left_idx: 2,
                        right_idx: 2,
                        degree_multiple: 2,
                    },
                    Node::Sub {
                        left_idx: 6,
                        right_idx: 5,
                        degree_multiple: 1,
                    },
                ],
                constraint_idx: vec![],
            },
            interactions,
        }
    }

    fn table(height: usize) -> Trace {
        let values = (0..height)
            .flat_map(|i| {
                // Long runs of one value, and values spread over both tables.
                let value = if i % 1024 < 512 { 7 } else { i * 40_503 };
                [
                    F::from_usize(i),
                    F::from_usize(i % 4) - F::ONE,
                    F::from_usize(value % (1 << 16)),
                    F::from_usize(value % (1 << 12)),
                ]
            })
            .collect();
        Trace {
            matrix: RowMajorMatrix::new(values, WIDTH),
            public_values: vec![],
        }
    }

    /// Needs a CUDA device.
    #[test]
    fn device_tables_match_the_host_counts() -> Result<()> {
        let mut vk = KernelKeys::new()?.proving_key().get_vk();
        let ctx = GpuDeviceCtx::for_current_device()?;
        for air in &mut vk.inner.per_air {
            air.symbolic_constraints = requests(false);
        }
        let tracer = RangeTracer::new(&vk)?;
        let upload = |air: usize, trace: &Trace| -> Result<_> {
            let matrix = transport_matrix_h2d_row(&trace.matrix, &ctx)?;
            Ok((air, AirProvingContext::simple(matrix, vec![])))
        };
        // Part of a warp, one block, and many blocks.
        let mut traces: Vec<_> = [1, 2, 16, 256, 1 << 18]
            .into_iter()
            .zip(2..)
            .map(|(height, air)| (air, table(height)))
            .collect();
        let mut counts = LookupCounts::default();
        let mut airs = Vec::new();
        for (air, trace) in &traces {
            count_table(&vk, *air, trace, &mut counts);
            airs.push(upload(*air, trace)?);
        }
        for (matrix, (_, bus, height)) in tracer.trace(&airs, &ctx)?.iter().zip(TABLES) {
            let cells = matrix.to_host_on(&ctx)?;
            let (values, mults) = cells.split_at(height);
            for (i, (value, mult)) in values.iter().zip(mults).enumerate() {
                let key = (bus.index(), vec![F::from_usize(i)]);
                assert_eq!(*value, F::from_usize(i));
                assert_eq!(*mult, counts.get(&key).copied().unwrap_or_default());
            }
        }

        // Without any table, all multiplicities are zero.
        for (matrix, (.., height)) in tracer.trace(&[], &ctx)?.iter().zip(TABLES) {
            let cells = matrix.to_host_on(&ctx)?;
            assert!(cells[height..].iter().all(|mult| *mult == F::ZERO));
        }

        // Row 5 has count zero and row 6 count one.
        let (air, trace) = &mut traces[2];
        trace.matrix.values[5 * WIDTH + 3] = F::from_u32(1 << 12);
        tracer.trace(&[upload(*air, trace)?], &ctx)?;
        trace.matrix.values[6 * WIDTH + 2] = -F::ONE;
        let error = tracer.trace(&[upload(*air, trace)?], &ctx).map(drop);
        assert_eq!(
            error.unwrap_err().to_string(),
            "1 range requests of AIR 4 are outside the table"
        );
        Ok(())
    }

    #[test]
    fn requests_may_not_read_a_multiplicity() -> Result<()> {
        let mut vk = KernelKeys::new()?.proving_key().get_vk();
        vk.inner.per_air[5].symbolic_constraints = requests(true);
        let error = RangeTracer::new(&vk).map(drop).unwrap_err();
        ensure!(format!("{error:#}").contains("AIR 5"), "{error:#}");
        ensure!(
            format!("{error:#}").contains("multiplicity in column 0"),
            "{error:#}"
        );
        Ok(())
    }
}
