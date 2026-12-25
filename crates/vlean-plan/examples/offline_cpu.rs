//! CPU baseline for the CUDA worker. Use identical copies of a finished plan,
//! with fresh proof directories. Both workers keep the keys across batches.
use eyre::{ensure, Result};
use openvm_stark_backend::{proof::Proof, StarkEngine};
use std::{path::Path, time::Instant};
use vlean_circuit::{Engine, SC};
use vlean_join::JoinKey;
use vlean_link::LinkKey;
use vlean_plan::pipeline::{JobTimings, KernelKeys, KernelRun, RecursiveProver};
use vlean_prove::{Boundary, JoinProver, LinkProver, Mode};

#[derive(Default)]
struct Cpu(Option<LinkProver>);

impl RecursiveProver for Cpu {
    fn link(
        &mut self,
        _: usize,
        key: &LinkKey,
        child: &Proof<SC>,
        boundary: &Boundary<'_>,
        timings: &JobTimings,
    ) -> Result<Proof<SC>> {
        if self.0.is_none() {
            self.0 = Some(timings.measure("keygen", || LinkProver::new(key.kernel().clone()))?);
        }
        let link = self.0.as_ref().unwrap();
        let ctx = timings.measure("trace", || link.proving_ctx(child, boundary))?;
        timings.measure("prove", || link.prove_ctx(ctx))
    }

    fn join(
        &mut self,
        _: usize,
        key: &JoinKey,
        children: &[Proof<SC>],
        mode: Mode<'_>,
        timings: &JobTimings,
    ) -> Result<Proof<SC>> {
        let ctx = timings.measure("trace", || key.proving_ctx(children, mode))?;
        timings.measure("prove", || key.prove_ctx(ctx))
    }
}

fn run() -> Result<()> {
    let args = std::env::args_os().collect::<Vec<_>>();
    ensure!(args.len() == 2, "usage: offline_cpu WORK_DIR");
    let start = Instant::now();
    let plan = KernelRun::open(Path::new(&args[1]), (0, 1))?;
    let keys = KernelKeys::new()?;
    let pk = keys.proving_key();
    let engine = Engine::new(pk.params.clone());
    for i in plan.assigned() {
        plan.prove(*i, &keys, |traces, timing| {
            timing.measure("prove", || vlean_prove::prove_owned(&engine, pk, traces))
        })?;
    }
    drop(keys);
    let kernels = start.elapsed().as_secs_f64();
    plan.prove_recursion(&mut Cpu::default())?;
    println!(
        "{}",
        serde_json::json!({"event":"cpu_run","kernel_seconds":kernels,"seconds":start.elapsed().as_secs_f64()})
    );
    Ok(())
}

fn main() -> Result<()> {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(run)?
        .join()
        .expect("CPU prover panicked")
}
