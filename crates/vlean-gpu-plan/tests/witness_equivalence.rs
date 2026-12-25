//! The GPU host witness against the CPU prover, on the certificates of real plans.
//!
//! `vlean-prove` is the oracle and only a dev-dependency: the GPU pipeline does not use it.
use eyre::{Result, WrapErr};
use openvm_stark_backend::{
    keygen::types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
    StarkEngine,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
};
use vlean_cert::Certificate;
use vlean_circuit::{Engine, KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, SC};
use vlean_gpu_plan::{plan, Budget, Plan, Shape, STACK};
use vlean_gpu_witness::{kernel::witness::compact, KernelTraces as _};
use vlean_hash as h;
use vlean_record::Recorder;

struct Scratch(PathBuf);
impl Scratch {
    fn new(name: &str) -> Result<Self> {
        let path =
            std::env::temp_dir().join(format!("vlean-gpu-witness-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Compare one certificate, and return the shape and the import and export roots of the CPU
/// traces.
fn compare(
    circuit: &KernelCircuit,
    pk: &MultiStarkProvingKey<SC>,
    vk: &MultiStarkVerifyingKey<SC>,
    certificate: &Certificate,
) -> Result<(Shape, [Vec<h::F>; 2])> {
    let expected = vlean_prove::KernelTraces::traces(circuit, certificate, vk)?;
    let dimensions: Vec<_> = expected
        .iter()
        .enumerate()
        .filter_map(|(air, trace)| {
            let matrix = &trace.as_ref()?.matrix;
            Some((air, matrix.values.len() / matrix.width, matrix.width))
        })
        .collect();
    let measured = circuit.measure_dimensions_owned(certificate.clone(), vk)?;
    assert_eq!(measured, dimensions, "measured dimensions");

    let compact = circuit.compact_traces_owned(certificate.clone(), vk)?;
    assert_eq!(
        compact.dimensions().collect::<Vec<_>>(),
        dimensions,
        "compact dimensions"
    );
    let device = circuit.compact_traces_profiled(
        certificate.clone(),
        vk,
        vlean_gpu_witness::kernel::RangeTables::Device,
        |_| (),
    )?;
    assert_eq!(device.dimensions().collect::<Vec<_>>(), dimensions);
    let sized = vlean_gpu_witness::kernel::witness::measure(circuit, certificate.clone(), vk)?;
    let streamed = sized.compact(
        circuit,
        vk,
        vlean_gpu_witness::kernel::RangeTables::Device,
        |_| (),
    )?;
    assert_eq!(streamed.dimensions().collect::<Vec<_>>(), dimensions);
    assert_eq!(
        streamed.poseidon.as_ref().map(|p| p.rows()),
        device.poseidon.as_ref().map(|p| p.rows())
    );
    for (i, (a, b)) in streamed.traces.iter().zip(&device.traces).enumerate() {
        assert!(
            a.as_ref().map(|t| (&t.matrix.values, &t.public_values))
                == b.as_ref().map(|t| (&t.matrix.values, &t.public_values)),
            "streaming changed AIR {i}"
        );
    }
    for (i, (host, gpu)) in compact.traces.iter().zip(&device.traces).enumerate() {
        if i == vlean_circuit::RANGE16_AIR || i == vlean_circuit::RANGE12_AIR {
            assert!(gpu.is_none());
        } else {
            assert_eq!(
                host.as_ref().map(|t| &t.matrix.values),
                gpu.as_ref().map(|t| &t.matrix.values),
                "range offload changed AIR {i}"
            );
        }
    }
    assert_eq!(
        device.poseidon.as_ref().map(|p| p.rows()),
        compact.poseidon.as_ref().map(|p| p.rows())
    );
    let mut actual = compact.traces;
    let requests = compact.poseidon.expect("a certificate hashes something");
    assert!(actual[requests.air()].is_none());
    actual[requests.air()] = Some(requests.trace(circuit, vk)?);

    assert_eq!(actual.len(), expected.len());
    for (air, (actual, expected)) in actual.iter().zip(&expected).enumerate() {
        let name = &pk.per_air[air].air_name;
        let (Some(actual), Some(expected)) = (actual, expected) else {
            assert!(
                actual.is_none() && expected.is_none(),
                "AIR {air} ({name}) is active in one witness only"
            );
            continue;
        };
        let (a, e) = (&actual.matrix, &expected.matrix);
        assert_eq!(
            (a.width, a.values.len()),
            (e.width, e.values.len()),
            "AIR {air} ({name})"
        );
        if let Some(i) = (0..e.values.len()).find(|&i| a.values[i] != e.values[i]) {
            panic!(
                "AIR {air} ({name}) row {} column {}: GPU {}, CPU {}",
                i / e.width,
                i % e.width,
                a.values[i],
                e.values[i]
            );
        }
        assert_eq!(
            actual.public_values, expected.public_values,
            "public values of AIR {air} ({name})"
        );
    }
    let public = |air: usize| expected[air].as_ref().unwrap().public_values.clone();
    Ok((
        Shape::from_dimensions(vk, dimensions),
        [public(IMPORTS_AIR), public(EXPORTS_AIR)],
    ))
}

/// Plan a fixture in partitions of `partition` units and compare every batch.
fn check(name: &'static str, partition: usize) -> Result<()> {
    let run = move || -> Result<()> {
        let temp = Scratch::new(name)?;
        let export = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/lean")
            .join(name)
            .with_extension("ndjson");
        let registry = temp.0.join("registry");
        let (recorder, _) = Recorder::load(File::open(&export)?)?;
        recorder.export_partitioned(&registry, 2, partition, u64::MAX)?;
        let dir = temp.0.join("plan");
        let budget = Budget {
            device_mib: 8192,
            host_mib: 8192,
        };
        plan(&registry, &export, &dir, budget)?;
        let plan = Plan::load(&dir)?;
        assert!(plan.batches.len() > 1, "{name} is a single batch");

        let circuit = KernelCircuit::new();
        let (pk, vk) = circuit.keygen(&Engine::new(app_params_with_100_bits_security(24)));
        assert_eq!(h::to_u32s(&vk.pre_hash), plan.kernel_key);
        let programs = compact::Programs::new(&circuit, &vk)?;
        let mut imports = 0;
        for (i, batch) in plan.batches.iter().enumerate() {
            let certificate = batch.certificate(&dir)?;
            imports += certificate.imports.len();
            let (shape, roots) = compare(&circuit, &pk, &vk, &certificate)
                .wrap_err_with(|| format!("{name} batch {i}"))?;
            compact::check(&circuit, &programs, certificate, &vk)
                .wrap_err_with(|| format!("{name} packed AIRs in batch {i}"))?;
            assert_eq!(shape, batch.shape, "{name} batch {i}");
            for (root, planned) in roots.iter().zip([batch.import_root, batch.export_root]) {
                assert_eq!(
                    root[..],
                    h::from_u32s(planned)[..],
                    "{name} batch {i} public root"
                );
            }
        }
        assert!(imports > 0, "no batch of {name} has an import");
        Ok(())
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(run)?
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

#[test]
fn phase_a_matches_the_cpu_witness() -> Result<()> {
    check("PhaseA", 2)
}

#[test]
fn nested_admission_matches_the_cpu_witness() -> Result<()> {
    check("NestedAdmission", 20)
}

#[test]
fn literal_admission_matches_the_cpu_witness() -> Result<()> {
    check("LiteralAdmission", 100)
}
