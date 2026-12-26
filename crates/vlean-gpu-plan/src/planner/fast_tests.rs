use super::*;
use openvm_stark_backend::{keygen::types::MultiStarkProvingKey, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use std::panic::{catch_unwind, AssertUnwindSafe};
use vlean_circuit::{Engine, KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, SC};
use vlean_gpu_witness::kernel::witness::{self, compact::Programs};
use vlean_record::Recorder;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Run on a planner stack with a directory, a registry of the fixture in partitions of `size`
/// units, and its export.
fn with_registry(
    name: &str,
    size: usize,
    run: impl FnOnce(&Path, &Path, &Path) -> Result<()> + Send + 'static,
) -> Result<()> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let run_id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let id = format!(
        "vlean-gpu-fast-{name}-{size}-{run_id}-{}",
        std::process::id()
    );
    let dir = std::env::temp_dir().join(id);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    let export = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean")
        .join(name)
        .with_extension("ndjson");
    thread::Builder::new()
        .stack_size(crate::STACK)
        .spawn(move || {
            let temp = Scratch(dir);
            let registry = temp.0.join("a.vreg");
            let (recorder, _) = Recorder::load(fs::File::open(&export)?)?;
            recorder.export_partitioned(&registry, 2, size, u64::MAX)?;
            run(&temp.0, &registry, &export)
        })?
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

type Files = BTreeMap<PathBuf, Vec<u8>>;

fn files(dir: &Path) -> Result<Files> {
    let mut found = Files::new();
    for directory in [".", "certificates", "boundaries"] {
        for entry in fs::read_dir(dir.join(directory))? {
            let entry = entry?;
            if entry.file_type()?.is_file() {
                let name = Path::new(directory).join(entry.file_name());
                found.insert(name, fs::read(entry.path())?);
            }
        }
    }
    Ok(found)
}

fn stream(
    [registry, export, dir]: [&Path; 3],
    host_mib: u64,
    certificates: Certificates,
    mode: Mode,
) -> Result<(Files, Vec<AcceptedBatch>)> {
    let budget = Budget {
        device_mib: 8192,
        host_mib,
    };
    let unfinished = Unfinished::create(dir.to_owned())?;
    let mut seen = Vec::new();
    let (_, phases) = fill(
        registry,
        export,
        dir,
        budget,
        certificates,
        Some(&mut |batch| {
            seen.push(batch);
            Ok(())
        }),
        mode,
    )?;
    assert_eq!(phases.0.contains_key("replay"), !mode.fast);
    let files = files(dir)?;
    drop(unfinished);
    Ok((files, seen))
}

/// The fast plan of a fixture equals the replayed one, down to every file and measured row.
fn matches(name: &'static str, size: usize) -> Result<()> {
    with_registry(name, size, move |temp, registry, export| {
        let inputs = [registry, export, &temp.join("plan")];
        for certificates in [Certificates::Persist, Certificates::Memory] {
            let mode = |jobs, fast| Mode {
                jobs,
                fast,
                prefetch: false,
                follow: None,
                cancel: &NEVER,
            };
            let (files, batches) = stream(inputs, 16384, certificates, mode(1, false))?;
            let imports: usize = batches
                .iter()
                .map(|b| b.certificate.as_ref().unwrap().imports.len())
                .sum();
            assert!(batches.len() > 1 && imports > 0, "{name} has no imports");
            for jobs in [1, 2] {
                let (fast_files, fast) = stream(inputs, 16384, certificates, mode(jobs, true))?;
                assert!(files == fast_files, "{name} with {jobs} jobs: other files");
                assert_eq!(batches.len(), fast.len());
                for (a, b) in batches.iter().zip(&fast) {
                    assert_eq!(a.batch, b.batch);
                    assert!(a.certificate == b.certificate);
                    assert_eq!(format!("{:?}", a.measured), format!("{:?}", b.measured));
                    let checked = vlean_refcheck::check(a.certificate.as_ref().unwrap())?;
                    assert_eq!(
                        Commitments::of_witness(&b.measured)?,
                        Commitments::from(checked)
                    );
                }
            }
        }
        Ok(())
    })
}

#[test]
fn phase_a_has_the_replayed_plan() -> Result<()> {
    matches("PhaseA", 3)
}

#[test]
fn inductive_admission_has_the_replayed_plan() -> Result<()> {
    matches("InductiveAdmission", 20)
}

#[test]
fn nested_admission_has_the_replayed_plan() -> Result<()> {
    matches("NestedAdmission", 20)
}

#[test]
fn quotients_have_the_replayed_plan() -> Result<()> {
    matches("QuotientCases", 5)
}

#[test]
fn literal_admission_has_the_replayed_plan() -> Result<()> {
    matches("LiteralAdmission", 100)
}

#[test]
fn the_switch_accepts_only_0_and_1() -> Result<()> {
    assert!(!fast(None)?);
    assert!(!fast(Some("0".into()))?);
    assert!(fast(Some("1".into()))?);
    for value in ["", "true", "2"] {
        assert!(fast(Some(value.into())).is_err(), "{value:?}");
    }
    Ok(())
}

struct Prover {
    circuit: KernelCircuit,
    programs: Programs,
    engine: Engine,
    pk: MultiStarkProvingKey<SC>,
}

impl Prover {
    fn new() -> Result<Self> {
        let circuit = KernelCircuit::new();
        let engine = Engine::new(app_params_with_100_bits_security(24));
        let (pk, vk) = circuit.keygen(&engine);
        Ok(Self {
            programs: Programs::new(&circuit, &vk)?,
            circuit,
            engine,
            pk,
        })
    }

    fn commitments(&self, certificate: &Certificate) -> Result<Commitments> {
        let vk = self.pk.get_vk();
        let certificate = certificate.clone();
        let (_, rows) = witness::compact::measure(&self.circuit, &self.programs, certificate, &vk)?;
        Commitments::of_witness(&rows)
    }

    /// Prove without any host check of the certificate, and verify as the worker does.
    fn accepts(&self, certificate: &Certificate, expected: &Commitments) -> bool {
        let vk = self.pk.get_vk();
        let proof = catch_unwind(AssertUnwindSafe(|| {
            let (traces, _) = witness::build(&self.circuit, certificate, &vk).ok()?;
            let traces = traces.into_iter().map(|trace| {
                trace.map(|trace| vlean_prove::kernel::interactions::Trace {
                    matrix: trace.matrix,
                    public_values: trace.public_values,
                })
            });
            vlean_prove::prove_owned(&self.engine, &self.pk, traces.collect()).ok()
        }));
        let Ok(Some(proof)) = proof else { return false };
        let roots = [
            (IMPORTS_AIR, expected.import_root),
            (EXPORTS_AIR, expected.export_root),
        ];
        roots
            .iter()
            .all(|&(air, root)| proof.public_values[air] == h::from_u32s(root))
            && self.engine.verify(&vk, &proof).is_ok()
    }
}

#[test]
fn an_invalid_certificate_never_gets_an_accepted_proof() -> Result<()> {
    with_registry("PhaseA", 4, |temp, registry, export| {
        let inputs = [registry, export, &temp.join("plan")];
        let mode = Mode {
            jobs: 1,
            fast: true,
            prefetch: false,
            follow: None,
            cancel: &NEVER,
        };
        let (_, batches) = stream(inputs, 16384, Certificates::Memory, mode)?;
        let batch = batches
            .iter()
            .find(|batch| !batch.certificate.as_ref().unwrap().imports.is_empty())
            .unwrap();
        let prover = Prover::new()?;
        let honest = prover.commitments(batch.certificate.as_ref().unwrap())?;
        assert!(prover.accepts(batch.certificate.as_ref().unwrap(), &honest));

        // Without one of its rules the certificate still has the same boundary, so a fast plan
        // does not notice. The replay does, and so does the proof.
        let missing_rule = (0..batch.certificate.as_ref().unwrap().rules.len()).find_map(|i| {
            let mut certificate = batch.certificate.clone().unwrap();
            certificate.rules.remove(i);
            let same = prover.commitments(&certificate).ok()? == honest;
            (same && vlean_refcheck::check(&certificate).is_err()).then_some(certificate)
        });
        let missing_rule = missing_rule.expect("a rule that only the replay misses");
        assert!(!prover.accepts(&missing_rule, &honest));

        // Another import is not in the accumulator, and the honest roots do not match it.
        let mut other_import = batch.certificate.clone().unwrap();
        other_import.imports[0].address[0] ^= 1;
        assert!(vlean_refcheck::check(&other_import).is_err());
        let commitments = prover.commitments(&other_import)?;
        assert_ne!(commitments.import_root, honest.import_root);
        let core = h::to_u32s(&commitments::core(commitments.imports[0])?);
        let mut tree = Accumulator::default();
        for earlier in &batches[..batch.index] {
            let exports = Commitments::of_witness(&earlier.measured)?.exports;
            let cores: Vec<_> = exports
                .into_iter()
                .map(commitments::core)
                .collect::<Result<_>>()?;
            tree.append(&cores)?;
        }
        tree.open(h::to_u32s(&commitments::core(honest.imports[0])?))?;
        assert!(tree.open(core).is_err());
        assert!(!prover.accepts(&other_import, &commitments));
        Ok(())
    })
}

#[test]
fn declarations_that_do_not_open_the_commitments_are_refused() -> Result<()> {
    with_registry("PhaseA", 2, |temp, registry, export| {
        let inputs = [registry, export, &temp.join("plan")];
        let mode = Mode {
            jobs: 1,
            fast: true,
            prefetch: false,
            follow: None,
            cancel: &NEVER,
        };
        let (_, batches) = stream(inputs, 16384, Certificates::Memory, mode)?;
        let rows = &batches
            .iter()
            .find(|batch| !batch.certificate.as_ref().unwrap().imports.is_empty())
            .unwrap()
            .measured;
        let refused = |change: &dyn Fn(&mut witness::Declarations)| {
            let mut rows = rows.clone();
            change(rows.declarations.as_mut().unwrap());
            Commitments::of_witness(&rows).is_err()
        };
        assert!(!refused(&|_| ()));
        assert!(refused(&|d| d.imports[0][1] = h::ZERO));
        assert!(refused(&|d| d.exports[0][2] = h::ZERO));
        assert!(refused(&|d| d.imports.truncate(d.imports.len() - 1)));
        assert!(refused(&|d| d.exports.truncate(d.exports.len() - 1)));
        let mut judgment = rows.clone();
        judgment.declarations = None;
        assert!(Commitments::of_witness(&judgment).is_err());
        Ok(())
    })
}

#[test]
fn direct_rows_match_replayed_certificates_and_are_independent_of_scheduling() -> Result<()> {
    for (name, size) in [
        ("PhaseA", 2),
        ("NestedAdmission", 17),
        ("LiteralAdmission", 97),
        ("InductiveAdmission", 19),
        ("QuotientCases", 4),
    ] {
        with_registry(name, size, move |temp, registry, export| {
            let inputs = [registry, export, &temp.join("plan")];
            let mode = Mode {
                jobs: 1,
                fast: false,
                prefetch: false,
                follow: None,
                cancel: &NEVER,
            };
            let (_, expected) = stream(inputs, 65536, Certificates::Memory, mode)?;
            let kernel = Kernel::new();
            let programs = kernel.programs()?;
            let mut first = None;
            for jobs in [1, 2, 3, 4] {
                let mode = Mode {
                    jobs,
                    fast: true,
                    prefetch: jobs > 1,
                    follow: (jobs > 1).then_some(Duration::from_secs(2)),
                    ..mode
                };
                let (files, batches) = stream(inputs, 65536, Certificates::Direct, mode)?;
                assert_eq!(batches.len(), expected.len());
                if let Some(serial) = &first {
                    assert!(serial == &files);
                } else {
                    first = Some(files);
                }
                for (a, b) in batches.iter().zip(&expected) {
                    assert!(a.certificate.is_none());
                    assert_ne!(a.batch.key, b.batch.key);
                    let mut batch = b.batch.clone();
                    batch.key.clone_from(&a.batch.key);
                    assert_eq!(a.batch, batch);
                    if jobs != 1 {
                        continue;
                    }
                    assert_eq!(a.measured.declarations, b.measured.declarations);
                    let actual = a.measured.expand(&programs);
                    let reference = b.measured.expand(&programs);
                    assert_eq!(actual.len(), reference.len());
                    for ((i, x), (j, y)) in actual.into_iter().zip(reference) {
                        assert_eq!(i, j);
                        assert_eq!(x.public_values, y.public_values);
                        assert_eq!(x.matrix.width, y.matrix.width);
                        assert!(
                            x.matrix.values == y.matrix.values,
                            "{name} batch {} AIR {i}",
                            a.index
                        );
                    }
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}
