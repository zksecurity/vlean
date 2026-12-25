//! The ordinary tables of a kernel batch, expanded on the device from packed host inputs, and
//! their provider multiplicities.
use eyre::{ensure, eyre, Result, WrapErr};
use openvm_cuda_backend::{base::DeviceMatrix, prelude::F, GpuBackend};
use openvm_cuda_common::{
    copy::{MemCopyD2H, MemCopyH2D},
    d_buffer::DeviceBuffer,
    error::check,
    stream::{cudaStream_t, GpuDeviceCtx},
};
use openvm_stark_backend::{keygen::types::MultiStarkVerifyingKey, prover::AirProvingContext};
use serde_json::json;
use vlean_circuit::{air::Bus, SC};
use vlean_gpu_witness::kernel::{
    poseidon::{PoseidonRequest, PoseidonRequests},
    witness::compact::{
        BusIndex, KernelInputs, Linear, Lookup, Programs, Provider, Span, Step, Term,
    },
};

/// The pointer structures of `cuda/src/kernel_expand.cu`.
#[repr(C)]
struct ProgramPointers {
    steps: *const Step,
    linears: *const Linear,
    terms: *const Term,
    lookups: *const Lookup,
    providers: *const Provider,
}

#[repr(C)]
struct RecordPointers {
    buses: *const BusIndex,
    index: *const u32,
    values: *const F,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct TablePointers {
    trace: *mut F,
    height: u64,
    public_values: *const F,
}

#[repr(C)]
struct SlotPointers {
    keys: *mut u64,
    places: *mut u64,
    sums: *mut u64,
    checks: *mut u64,
    mask: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct Counters {
    missing: u32,
    bus: u32,
    unbalanced: u32,
    collisions: u32,
    requests: u32,
    written: u32,
}

extern "C" {
    fn _vlean_expand_span(
        programs: *const ProgramPointers,
        records: *const RecordPointers,
        inputs: *const F,
        table: *const TablePointers,
        span: *const Span,
        stream: cudaStream_t,
    ) -> i32;
    fn _vlean_expand_providers(
        programs: *const ProgramPointers,
        table: *const TablePointers,
        table_index: u32,
        span: *const Span,
        first: u32,
        last: u32,
        seed: u64,
        slots: *const SlotPointers,
        stream: cudaStream_t,
    ) -> i32;
    fn _vlean_expand_lookups(
        programs: *const ProgramPointers,
        table: *const TablePointers,
        table_index: u32,
        span: *const Span,
        first: u32,
        last: u32,
        seed: u64,
        poseidon_bus: u32,
        provided: *const SlotPointers,
        balanced: *const SlotPointers,
        counters: *mut Counters,
        stream: cudaStream_t,
    ) -> i32;
    fn _vlean_expand_settle(
        programs: *const ProgramPointers,
        tables: *const TablePointers,
        seed: u64,
        poseidon_bus: u32,
        provided: *const SlotPointers,
        balanced: *const SlotPointers,
        requests: *mut PoseidonRequest,
        num_requests: u32,
        write: bool,
        counters: *mut Counters,
        stream: cudaStream_t,
    ) -> i32;
}

/// Seeds to try before giving up on two messages with equal 64-bit keys.
const SEEDS: u64 = 4;

/// Sums of 64 bits hold this many words below 2^31.
const MAX_LOOKUPS: u64 = 1 << 33;

/// Expands kernel batches with the programs of one circuit.
pub struct Expander {
    programs: Programs,
    steps: DeviceBuffer<Step>,
    linears: DeviceBuffer<Linear>,
    terms: DeviceBuffer<Term>,
    lookups: DeviceBuffer<Lookup>,
    providers: DeviceBuffer<Provider>,
}

/// The ordinary tables on the device, without multiplicities until [`Expander::assign`].
pub struct Expanded {
    /// In AIR order.
    airs: Vec<(usize, DeviceMatrix<F>, Vec<F>)>,
    tables: Vec<TablePointers>,
    /// Table position and span.
    spans: Vec<(u32, Span)>,
    /// What `tables` points to besides the matrices.
    _public: DeviceBuffer<F>,
}

/// An open-addressing table for at most `entries` messages.
struct Slots {
    /// Keys, places, sums and checks, `size` words each.
    words: DeviceBuffer<u64>,
    size: usize,
}

impl Slots {
    fn new(entries: u64, ctx: &GpuDeviceCtx) -> Result<Self> {
        let size = usize::try_from(2 * entries.max(1))?.next_power_of_two();
        let words = DeviceBuffer::with_capacity_on(4 * size, ctx);
        Ok(Self { words, size })
    }

    fn pointers(&self) -> SlotPointers {
        // SAFETY: `words` holds four arrays of `size` words.
        let array = |i: usize| unsafe { self.words.as_mut_ptr().add(i * self.size) };
        SlotPointers {
            keys: array(0),
            places: array(1),
            sums: array(2),
            checks: array(3),
            mask: self.size as u64 - 1,
        }
    }
}

/// Upper bounds on the messages of each kind.
#[derive(Default)]
struct Bounds {
    provided: u64,
    balanced: u64,
    lookups: u64,
}

impl Bounds {
    fn new<'a>(programs: &Programs, spans: impl IntoIterator<Item = &'a Span>) -> Result<Self> {
        let mut bounds = Self::default();
        for span in spans {
            ensure!(span.live <= span.rows, "a span has more inputs than rows");
            let member = &programs.members[span.member as usize];
            let requests = &programs.lookups[member.lookups.clone()];
            let rows = u64::from(span.rows);
            // The selector of a provider is the input column `valid`, which is zero on padding.
            // Padding can still have lookups.
            bounds.provided += u64::from(span.live) * member.providers.len() as u64;
            bounds.balanced += rows * requests.iter().filter(|l| l.balanced != 0).count() as u64;
            bounds.lookups += rows * requests.len() as u64;
        }
        Ok(bounds)
    }
}

/// Device buffers cannot be empty.
fn upload<T: Clone>(values: &[T], empty: T, ctx: &GpuDeviceCtx) -> Result<DeviceBuffer<T>> {
    Ok(if values.is_empty() {
        [empty].to_device_on(ctx)?
    } else {
        values.to_device_on(ctx)?
    })
}

type Assigned = (
    Vec<(usize, AirProvingContext<GpuBackend>)>,
    Option<PoseidonRequests>,
);

impl Expander {
    /// Upload the programs of the circuit.
    pub fn new(programs: Programs, ctx: &GpuDeviceCtx) -> Result<Self> {
        let expander = Self {
            steps: programs.steps.to_device_on(ctx)?,
            linears: programs.linears.to_device_on(ctx)?,
            terms: programs.terms.to_device_on(ctx)?,
            lookups: programs.lookups.to_device_on(ctx)?,
            providers: programs.providers.to_device_on(ctx)?,
            programs,
        };
        ctx.stream.to_host_sync()?;
        Ok(expander)
    }

    pub fn programs(&self) -> &Programs {
        &self.programs
    }

    fn pointers(&self) -> ProgramPointers {
        ProgramPointers {
            steps: self.steps.as_ptr(),
            linears: self.linears.as_ptr(),
            terms: self.terms.as_ptr(),
            lookups: self.lookups.as_ptr(),
            providers: self.providers.as_ptr(),
        }
    }

    /// Every column except the multiplicities, which are zero. Complete when this returns.
    pub fn expand(&self, inputs: &KernelInputs, ctx: &GpuDeviceCtx) -> Result<Expanded> {
        let buses = upload(&inputs.buses, BusIndex::default(), ctx)?;
        let index = upload(&inputs.index, 0, ctx)?;
        let values = upload(&inputs.records, F::default(), ctx)?;
        let cells = upload(&inputs.inputs, F::default(), ctx)?;
        let public = upload(&inputs.public, F::default(), ctx)?;
        let records = RecordPointers {
            buses: buses.as_ptr(),
            index: index.as_ptr(),
            values: values.as_ptr(),
        };
        let programs = self.pointers();
        let mut expanded = Expanded {
            airs: Vec::with_capacity(inputs.tables.len()),
            tables: Vec::with_capacity(inputs.tables.len()),
            spans: Vec::with_capacity(inputs.spans.len()),
            _public: public,
        };
        for (i, table) in inputs.tables.iter().enumerate() {
            let matrix = DeviceMatrix::with_capacity_on(table.height, table.width, ctx);
            // The rows of a group leave the columns of its other members out.
            matrix.buffer().fill_zero_on(ctx)?;
            let spans = &inputs.spans[table.spans.clone()];
            let first = spans.first().map_or(0, |span| span.public as usize);
            let pointers = TablePointers {
                trace: matrix.buffer().as_mut_ptr(),
                height: table.height as u64,
                // SAFETY: `pack` places the public values of the table there.
                public_values: unsafe { expanded._public.as_ptr().add(first) },
            };
            for span in spans {
                // SAFETY: the packed inputs, records and programs outlive the synchronization
                // below. `pack` keeps the span within the matrix and its inputs within `cells`,
                // and the programs name columns of this table.
                check(unsafe {
                    _vlean_expand_span(
                        &programs,
                        &records,
                        cells.as_ptr(),
                        &pointers,
                        span,
                        ctx.stream.as_raw(),
                    )
                })
                .wrap_err_with(|| format!("expand AIR {}", table.air))?;
                expanded.spans.push((i as u32, *span));
            }
            expanded.tables.push(pointers);
            expanded
                .airs
                .push((table.air, matrix, table.public_values.clone()));
        }
        ctx.stream.to_host_sync()?;
        Ok(expanded)
    }

    /// Count every lookup outside the range buses and give each count to the first provider of
    /// its message, in AIR, row and interaction order. Returns the finished tables and the rows
    /// of the Poseidon2 table. Fails when a message has no provider.
    pub fn assign(
        &self,
        expanded: Expanded,
        vk: &MultiStarkVerifyingKey<SC>,
        ctx: &GpuDeviceCtx,
    ) -> Result<Assigned> {
        let mut requests = None;
        for seed in 0..SEEDS {
            if let Some(rows) = self.try_assign(&expanded, seed, ctx)? {
                requests = Some(rows);
                break;
            }
        }
        let requests =
            requests.ok_or_else(|| eyre!("messages collide under {SEEDS} hash functions"))?;
        let airs = expanded
            .airs
            .into_iter()
            .map(|(air, matrix, public)| (air, AirProvingContext::simple(matrix, public)))
            .collect();
        Ok((airs, PoseidonRequests::from_rows(vk, requests)?))
    }

    /// `None` when two messages collide. The tables are then unchanged.
    fn try_assign(
        &self,
        expanded: &Expanded,
        seed: u64,
        ctx: &GpuDeviceCtx,
    ) -> Result<Option<Vec<PoseidonRequest>>> {
        let bounds = Bounds::new(&self.programs, expanded.spans.iter().map(|(_, span)| span))?;
        ensure!(
            bounds.lookups < MAX_LOOKUPS,
            "the batch has too many lookups"
        );
        let slots = [
            Slots::new(bounds.provided, ctx)?,
            Slots::new(bounds.balanced, ctx)?,
        ];
        let bytes = |slots: &Slots| slots.words.len() * size_of::<u64>();
        println!(
            "{}",
            json!({"event":"lookup_slots","seed":seed,
                "provided_bound":bounds.provided,"provided_slots":slots[0].size,"provided_bytes":bytes(&slots[0]),
                "balanced_bound":bounds.balanced,"balanced_slots":slots[1].size,"balanced_bytes":bytes(&slots[1])})
        );
        for slots in &slots {
            slots.words.fill_zero_on(ctx)?;
        }
        let [provided, balanced] = [slots[0].pointers(), slots[1].pointers()];
        let counters = DeviceBuffer::<Counters>::with_capacity_on(1, ctx);
        counters.fill_zero_on(ctx)?;
        let programs = self.pointers();
        let tables = upload(
            &expanded.tables,
            TablePointers {
                trace: std::ptr::null_mut(),
                height: 0,
                public_values: std::ptr::null(),
            },
            ctx,
        )?;
        let poseidon_bus = u32::from(Bus::Compress.index());

        // All providers precede the first lookup.
        for (table, span) in &expanded.spans {
            let range = self.programs.members[span.member as usize]
                .providers
                .clone();
            // A kernel cannot be launched on no rows.
            if range.is_empty() || span.live == 0 {
                continue;
            }
            // SAFETY: the matrices belong to `expanded`, `provided` has two slots for every
            // provider of every live row, the only rows the kernel visits, and the programs name
            // columns of this table. In the next loop, `balanced` has two slots for every balanced
            // lookup of every row, padding included.
            check(unsafe {
                _vlean_expand_providers(
                    &programs,
                    &expanded.tables[*table as usize],
                    *table,
                    span,
                    range.start as u32,
                    range.end as u32,
                    seed,
                    &provided,
                    ctx.stream.as_raw(),
                )
            })
            .wrap_err("enter the providers")?;
        }
        for (table, span) in &expanded.spans {
            let range = self.programs.members[span.member as usize].lookups.clone();
            if range.is_empty() {
                continue;
            }
            check(unsafe {
                _vlean_expand_lookups(
                    &programs,
                    &expanded.tables[*table as usize],
                    *table,
                    span,
                    range.start as u32,
                    range.end as u32,
                    seed,
                    poseidon_bus,
                    &provided,
                    &balanced,
                    counters.as_mut_ptr(),
                    ctx.stream.as_raw(),
                )
            })
            .wrap_err("count the lookups")?;
        }
        let settle = |requests: &DeviceBuffer<PoseidonRequest>, write| -> Result<Counters> {
            // SAFETY: `tables` holds every table a slot refers to, and the kernel writes at most
            // `requests.len()` requests.
            check(unsafe {
                _vlean_expand_settle(
                    &programs,
                    tables.as_ptr(),
                    seed,
                    poseidon_bus,
                    &provided,
                    &balanced,
                    requests.as_mut_ptr(),
                    requests.len() as u32,
                    write,
                    counters.as_mut_ptr(),
                    ctx.stream.as_raw(),
                )
            })
            .wrap_err("assign the lookups")?;
            Ok(counters.to_host_on(ctx)?[0])
        };
        let found = settle(&DeviceBuffer::new(), false)?;
        if found.collisions != 0 {
            return Ok(None);
        }
        ensure!(
            found.missing == 0 && found.unbalanced == 0,
            "{} lookups are missing a provider and {} messages are unbalanced, on bus {} or below",
            found.missing,
            found.unbalanced,
            found.bus.saturating_sub(1),
        );
        let requests = DeviceBuffer::with_capacity_on(found.requests.max(1) as usize, ctx);
        let written = settle(&requests, true)?.written;
        ensure!(
            written == found.requests,
            "{written} Poseidon2 requests written, expected {}",
            found.requests
        );
        let mut requests = requests.to_host_on(ctx)?;
        requests.truncate(written as usize);
        Ok(Some(requests))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{kernel_trace::compare, run::KernelKeys};
    use vlean_circuit::{air::Column, KernelCircuit, Table};
    use vlean_gpu_witness::kernel::{witness::compact, KernelTraces, RangeTables};

    /// A certificate without declarations still folds its import and export roots. Set
    /// `VLEAN_CHECK_DEVICE_TRACE` on a run of the worker to compare the tables of a real plan.
    const EMPTY: &str = r#"{"stores":{"expressions":{"providers":1,"rows":[]},"levels":{"providers":1,"rows":[]},"expression_arrays":{"providers":1,"rows":[]},"level_arrays":{"providers":1,"rows":[]},"axiom_sets":[]},"slots":{"providers":1,"rows":[]},"imports":[],"exports":[],"rules":[],"boundary":null}"#;

    /// [`Bounds`] and the device leave the providers of padding out.
    #[test]
    fn padding_has_no_providers() -> Result<()> {
        let circuit = KernelCircuit::new();
        let vk = KernelKeys::new()?.proving_key().get_vk();
        let programs = Programs::new(&circuit, &vk)?;
        // The rows of a group are all live. Alone in its table, a rule has padding, whose inputs
        // are zero.
        let mut members = programs.members.iter();
        for table in circuit.tables() {
            match table {
                Table::Single(spec) => {
                    let member = members.next().unwrap();
                    for provider in &programs.providers[member.providers.clone()] {
                        let selector = &spec.columns()[provider.selector as usize];
                        assert!(matches!(selector, Column::Input(_)), "{}", spec.name);
                    }
                }
                Table::Group(group) => {
                    members.by_ref().take(group.members().len()).for_each(drop);
                }
            }
        }
        assert!(members.next().is_none());

        let certificate = serde_json::from_str(EMPTY)?;
        let inputs = compact::build(&circuit, &programs, certificate, &vk, |_| ())?;
        let mut padding = 0;
        for (table, (_, trace)) in inputs.tables.iter().zip(inputs.expand(&programs)) {
            let single = matches!(circuit.tables()[table.air - 2], Table::Single(_));
            for span in &inputs.spans[table.spans.clone()] {
                assert!(single || span.live == span.rows);
                let member = &programs.members[span.member as usize];
                for row in span.first_row + span.live..span.first_row + span.rows {
                    padding += 1;
                    let row = &trace.matrix.values[row as usize * table.width..][..table.width];
                    for provider in &programs.providers[member.providers.clone()] {
                        assert_eq!(row[provider.selector as usize], F::default());
                    }
                }
            }
        }
        assert_ne!(padding, 0);
        Ok(())
    }

    /// Needs a CUDA device.
    #[test]
    fn device_tables_match_the_cpu_witness() -> Result<()> {
        let circuit = KernelCircuit::new();
        let vk = KernelKeys::new()?.proving_key().get_vk();
        let ctx = GpuDeviceCtx::for_current_device()?;
        let certificate = || serde_json::from_str(EMPTY);
        let expected =
            circuit.compact_traces_profiled(certificate()?, &vk, RangeTables::Device, |_| ())?;
        let expander = Expander::new(Programs::new(&circuit, &vk)?, &ctx)?;
        let inputs = compact::build(&circuit, expander.programs(), certificate()?, &vk, |_| ())?;
        let (airs, requests) = expander.assign(expander.expand(&inputs, &ctx)?, &vk, &ctx)?;
        let rows = |requests: &Option<PoseidonRequests>| {
            requests.as_ref().map(|requests| requests.rows().to_vec())
        };
        assert_eq!(rows(&requests), rows(&expected.poseidon));
        let active = expected.traces.iter().filter(|trace| trace.is_some());
        assert_eq!(airs.len(), active.count());
        for (air, context) in airs {
            let trace = expected.traces[air].as_ref().unwrap();
            assert_eq!(context.public_values, trace.public_values);
            compare(
                &context.common_main.to_host_on(&ctx)?,
                &trace.matrix.values,
                trace.matrix.width,
            )
            .wrap_err_with(|| format!("AIR {air}"))?;
        }

        // A collision moves on to the next seed, which must give the same tables.
        for seed in 1..SEEDS {
            let expanded = expander.expand(&inputs, &ctx)?;
            let requests = expander.try_assign(&expanded, seed, &ctx)?;
            let requests = PoseidonRequests::from_rows(&vk, requests.expect("no collision"))?;
            assert_eq!(rows(&requests), rows(&expected.poseidon));
            for (air, matrix, _) in &expanded.airs {
                let trace = &expected.traces[*air].as_ref().unwrap().matrix;
                compare(&matrix.to_host_on(&ctx)?, &trace.values, trace.width)
                    .wrap_err_with(|| format!("AIR {air}, seed {seed}"))?;
            }
        }

        // Hash requests have no provider among these tables.
        let mut programs = Programs::new(&circuit, &vk)?;
        for lookup in &mut programs.lookups {
            lookup.balanced = 0;
        }
        let expander = Expander::new(programs, &ctx)?;
        let result = expander.assign(expander.expand(&inputs, &ctx)?, &vk, &ctx);
        let error = result.map(drop).unwrap_err().to_string();
        ensure!(error.contains("missing a provider"), "{error}");
        Ok(())
    }
}
