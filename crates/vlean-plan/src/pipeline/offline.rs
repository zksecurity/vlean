//! Kernel proving over a finished plan, outside the scheduler and its memory scopes.
use super::{certificates, kernel_proof, lock_run, scope_directory, BatchJob, Job, StoredPlan};
use eyre::{ensure, eyre, Result, WrapErr};
use openvm_stark_backend::{keygen::types::MultiStarkProvingKey, proof::Proof, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::File,
    path::{Path, PathBuf},
};
use vlean_circuit::{Engine, KernelCircuit, SC};
use vlean_hash as h;
use vlean_join::Vk;
use vlean_prove::kernel::interactions::Traces;

/// The K circuit with its host keys, checked against the production pin.
pub struct KernelKeys {
    circuit: KernelCircuit,
    pk: MultiStarkProvingKey<SC>,
    vk: Vk,
}

impl KernelKeys {
    pub fn new() -> Result<Self> {
        let circuit = KernelCircuit::new();
        let (pk, vk) = circuit.keygen(&Engine::new(app_params_with_100_bits_security(24)));
        let pins: serde_json::Value = serde_json::from_str(include_str!(
            "../../../vlean-join/tests/join/tests/production_key_pins.json"
        ))?;
        ensure!(
            pins["K"]["pre_hash"] == serde_json::json!(h::to_u32s(&vk.pre_hash)),
            "the K key differs from its production pin"
        );
        Ok(Self { circuit, pk, vk })
    }

    pub fn proving_key(&self) -> &MultiStarkProvingKey<SC> {
        &self.pk
    }
}

/// The shard that proves a K proof. It depends only on the proof key, so batches that share a
/// proof stay together.
fn shard_of(key: &str, count: usize) -> usize {
    let hash = Sha256::digest(key);
    let prefix = u64::from_le_bytes(hash[..8].try_into().expect("eight bytes"));
    (prefix % count as u64) as usize
}

/// One shard of a finished plan, held under the exclusive run lock. Shards that run at the same
/// time need separate copies of the run directory.
pub struct KernelRun {
    pub(super) run: PathBuf,
    pub(super) plan: StoredPlan,
    /// Indices of the batches this shard proves.
    assigned: Vec<usize>,
    _lock: File,
}

pub struct KernelSummary {
    /// False when a valid proof was already in place.
    pub created: bool,
    pub phase_seconds: BTreeMap<&'static str, f64>,
}

impl KernelRun {
    /// Parse `I/N`, a zero-based shard index and the number of shards.
    pub fn parse_shard(text: &str) -> Result<(usize, usize)> {
        text.split_once('/')
            .and_then(|(index, count)| Some((index.parse().ok()?, count.parse().ok()?)))
            .filter(|(index, count)| index < count)
            .ok_or_else(|| eyre!("invalid shard {text:?}: expected I/N with 0 <= I < N"))
    }

    /// Check the plan and every job checksum, and that every assigned batch without a proof has
    /// its certificate. Certificate contents are checked when they are read for proving.
    pub fn open(run: &Path, (shard, shards): (usize, usize)) -> Result<Self> {
        ensure!(shard < shards, "invalid shard {shard}/{shards}");
        // Locking creates the directory. Do not turn a mistyped path into an empty run.
        vlean_verify::wire::open_input(&run.join("plan.sha256"))
            .wrap_err_with(|| format!("no finished plan in {run:?}"))?;
        let lock = lock_run(run)?;
        for directory in ["jobs", "certificates", "kernel"] {
            certificates::cache_directory_exists(&run.join(directory))
                .wrap_err_with(|| format!("check {directory} directory"))?;
        }
        let plan = crate::workflow::finished_plan(run)?;
        plan.validate()?;
        let assigned = (0..plan.batches.len())
            .filter(|&i| shard_of(&plan.batches[i].key, shards) == shard)
            .collect();
        let this = Self {
            run: run.to_owned(),
            plan,
            assigned,
            _lock: lock,
        };
        let binding = certificates::binding(run)?;
        for index in 0..this.batches() {
            this.job(index)
                .and_then(|job| {
                    if this.assigned.binary_search(&index).is_ok() {
                        this.check_inputs(&job, binding)?;
                    }
                    Ok(())
                })
                .wrap_err_with(|| format!("kernel batch {index}"))?;
        }
        Ok(this)
    }

    /// All batches of the plan, over every shard.
    pub fn batches(&self) -> usize {
        self.plan.batches.len()
    }

    /// Indices of the batches this shard proves, in plan order.
    pub fn assigned(&self) -> &[usize] {
        &self.assigned
    }

    /// Units the plan left out. They have no batch here.
    pub fn excluded(&self) -> usize {
        self.plan.inventory.excluded.len()
    }

    pub(super) fn job(&self, index: usize) -> Result<BatchJob> {
        let job = BatchJob::load(&self.run, &self.plan.jobs.batches[index])?;
        let info = &self.plan.batches[index];
        let budget = self.plan.budget;
        ensure!(
            job.index == index
                && job.key == info.key
                && job.indices == info.indices
                && job.kernel_shape == info.kernel_shape
                && job.piece.as_ref().map(|p| &p.source) == info.piece.as_ref().map(|p| &p.source)
                && job.budget.cuda_mib == budget.cuda_mib
                && (job.budget.rows, job.budget.memory_mib) == (budget.rows, budget.memory_mib),
            "job descriptor differs from the plan"
        );
        Ok(job)
    }

    fn check_inputs(&self, job: &BatchJob, binding: Option<[u8; 32]>) -> Result<()> {
        let proof = job.kernel_path(&self.run);
        match proof.symlink_metadata() {
            Ok(meta) => {
                ensure!(meta.is_file(), "expected a regular proof file at {proof:?}");
                return Ok(());
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(error).wrap_err_with(|| format!("inspect {proof:?}")),
        }
        let path = job.certificate_path(&self.run);
        if job.piece.is_some() {
            vlean_verify::wire::open_input(&path).map(drop)
        } else {
            certificates::check_present(&path, job.budget.rows, binding)
        }
        .wrap_err_with(|| format!("missing or mismatched certificate {path:?}"))
    }

    /// Reuse or publish one K proof, and print its job report as a JSON line on stdout. `prove`
    /// runs only when no valid proof exists. Its output is verified on the CPU before publication.
    pub fn prove(
        &self,
        index: usize,
        keys: &KernelKeys,
        prove: impl FnOnce(Traces, &Job) -> Result<Proof<SC>>,
    ) -> Result<KernelSummary> {
        ensure!(
            self.assigned.binary_search(&index).is_ok(),
            "kernel batch {index} belongs to another shard"
        );
        let info = &self.plan.batches[index];
        let timings = Job::start();
        let result = timings
            .measure("descriptor_read", || self.job(index))
            .and_then(|job| {
                kernel_proof(
                    &self.run,
                    job,
                    &keys.circuit,
                    &keys.vk,
                    &timings,
                    |traces| prove(traces, &timings),
                )
            });
        let phase_seconds = timings.seconds();
        let proof = self.run.join("kernel").join(format!("{}.proof", info.key));
        let scope = scope_directory().unwrap_or_else(|_| "/sys/fs/cgroup".into());
        let mut report = timings.summary("kernel", index, result.as_ref().ok().copied(), &scope);
        report["key"] = info.key.as_str().into();
        report["piece"] = info.piece.is_some().into();
        report["rows"] = info.rows.into();
        report["estimate_mib"] = info.estimate_mib.into();
        report["kernel_shape"] = serde_json::json!(info.kernel_shape);
        report["proof_bytes"] = serde_json::json!(proof.metadata().ok().map(|m| m.len()));
        println!("{report}");
        Ok(KernelSummary {
            created: result.wrap_err_with(|| format!("kernel batch {index}"))?,
            phase_seconds,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::{make_certificate, save_plan, Engine as Cpu, Id, Source};
    use super::*;
    use crate::{plan_selected, records, Budget, Mode, Selection};
    use serde_json::{json, Value};
    use std::fs;

    fn sha(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    fn stamp(run: &Path) -> Result<()> {
        let plan = sha(&fs::read(run.join("plan.json"))?);
        let stamp = json!({"plan": plan, "recovery": {"isolated": [], "failed": {}}});
        Ok(fs::write(run.join("plan.sha256"), stamp.to_string())?)
    }

    /// Four admissions of PhaseA: ordinary batches and one cut into pieces.
    fn planned(run: &Path) -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let input = dir.join("../../tests/lean/PhaseA.ndjson");
        let budget = Budget {
            cuda_mib: None,
            rows: 12,
            memory_mib: 10240,
        };
        let plan = plan_selected(
            &input,
            &records(&[dir.join("tests/data/phase-a.ndjson")])?,
            budget,
            Mode::Strict,
            None,
            &Selection {
                first: Some(4),
                ..Default::default()
            },
        )?;
        save_plan(run, &plan)?;
        let binding = json!({"software": "", "export": "", "initial": "00".repeat(32),
            "rows": budget.rows, "memory_mib": budget.memory_mib});
        fs::write(run.join("binding.json"), binding.to_string())?;
        stamp(run)?;
        let stored = crate::workflow::finished_plan(run)?;
        let mut source = Source::new(&input)?;
        for id in &stored.jobs.batches {
            make_certificate(&mut source, &id.read(run)?, run, &Job::start())?;
        }
        Ok(())
    }

    fn unused(_: Traces, _: &Job) -> Result<Proof<SC>> {
        panic!("the prover must not run")
    }

    #[test]
    fn a_finished_plan_is_proved_outside_the_scheduler() -> Result<()> {
        let temp = std::env::temp_dir().join(format!("vlean-offline-{}", std::process::id()));
        let _ = fs::remove_dir_all(&temp);
        assert!(KernelRun::open(&temp, (0, 1)).is_err() && !temp.exists());
        planned(&temp)?;
        let keys = KernelKeys::new()?;
        let engine = Cpu::new(keys.pk.params.clone());
        let cpu = |traces: Traces, timings: &Job| {
            timings.measure("prove", || {
                vlean_prove::prove_owned(&engine, &keys.pk, traces)
            })
        };

        let run = KernelRun::open(&temp, (0, 1))?;
        assert!(
            KernelRun::open(&temp, (0, 1)).is_err(),
            "the run lock is exclusive"
        );
        let find = |piece| {
            let batches = &run.plan.batches;
            batches.iter().position(|b| b.piece.is_some() == piece)
        };
        let (plain, piece) = (find(false).unwrap(), find(true).unwrap());
        let proof = |i: usize| -> Result<PathBuf> { Ok(run.job(i)?.kernel_path(&temp)) };

        // A device failure or a proof of another statement publishes nothing.
        let error = run.prove(plain, &keys, |_, _| eyre::bail!("device lost"));
        assert!(format!("{:#}", error.err().unwrap()).contains("device lost"));
        assert!(!proof(plain)?.exists());
        let created = run.prove(piece, &keys, cpu)?;
        assert!(created.created && created.phase_seconds["prove"] > 0.0);
        let other = super::super::proof(&keys.vk, &proof(piece)?)?;
        assert!(run.prove(plain, &keys, |_, _| Ok(other)).is_err());
        assert!(!proof(plain)?.exists());

        assert!(run.prove(plain, &keys, cpu)?.created);
        for i in [plain, piece] {
            assert!(!run.prove(i, &keys, unused)?.created);
        }

        // An invalid proof is replaced, but only from an intact certificate.
        for i in [plain, piece] {
            fs::write(proof(i)?, b"damaged")?;
            let path = run.job(i)?.certificate_path(&temp);
            // The cache can share an inode with the job archive.
            let mut bytes = fs::read(&path)?;
            let middle = bytes.len() / 2;
            bytes[middle] ^= 1;
            fs::remove_file(&path)?;
            fs::write(&path, bytes)?;
            assert!(run.prove(i, &keys, unused).is_err());
            assert_eq!(fs::read(proof(i)?)?, b"damaged");
        }

        // Without a proof, a missing certificate stops the run before any proving.
        fs::remove_file(proof(piece)?)?;
        fs::remove_file(run.job(piece)?.certificate_path(&temp))?;
        drop(run);
        let error = format!("{:#}", KernelRun::open(&temp, (0, 1)).err().unwrap());
        assert!(
            error.contains("missing or mismatched certificate"),
            "{error}"
        );
        fs::remove_dir_all(temp)?;
        Ok(())
    }

    #[test]
    fn shards_cover_the_plan_and_need_only_their_own_certificates() -> Result<()> {
        assert_eq!(KernelRun::parse_shard("0/1")?, (0, 1));
        assert_eq!(KernelRun::parse_shard("2/3")?, (2, 3));
        for text in ["", "1", "/", "0/0", "1/1", "3/2", "-1/2", "0/2/3", "a/2"] {
            assert!(KernelRun::parse_shard(text).is_err(), "{text}");
        }

        let temp = std::env::temp_dir().join(format!("vlean-shards-{}", std::process::id()));
        let _ = fs::remove_dir_all(&temp);
        planned(&temp)?;
        assert!(KernelRun::open(&temp, (2, 2)).is_err());

        // Give the plan a second batch with the proof key of an uncut one.
        let path = temp.join("plan.json");
        let mut plan: Value = serde_json::from_slice(&fs::read(&path)?)?;
        let batches = plan["batches"].as_array().unwrap();
        let last = batches.len();
        let plain = batches.iter().position(|b| b["piece"].is_null()).unwrap();
        let batch = batches[plain].clone();
        let original = Id(plan["jobs"]["batches"][plain].as_str().unwrap().into()).path(&temp)?;
        let mut job: Value = serde_json::from_slice(&fs::read(&original)?)?;
        job["index"] = last.into();
        let bytes = job.to_string();
        let id = Id(sha(bytes.as_bytes()));
        fs::write(id.path(&temp)?, bytes)?;
        plan["batches"].as_array_mut().unwrap().push(batch);
        let jobs = plan["jobs"]["batches"].as_array_mut().unwrap();
        jobs.push(id.0.into());
        fs::write(&path, plan.to_string())?;
        stamp(&temp)?;

        let shards = 2;
        let mut owners = vec![Vec::new(); last + 1];
        for shard in 0..shards {
            for &index in KernelRun::open(&temp, (shard, shards))?.assigned() {
                owners[index].push(shard);
            }
        }
        assert!(owners.iter().all(|o| o.len() == 1), "{owners:?}");
        assert_eq!(owners[plain], owners[last]);
        let all = KernelRun::open(&temp, (0, 1))?;
        assert!(all.assigned().iter().copied().eq(0..=last));
        let certificate = all.job(plain)?.certificate_path(&temp);
        drop(all);

        // Only the shard that owns the batch needs its certificate.
        let mine = owners[plain][0];
        fs::remove_file(certificate)?;
        assert!(KernelRun::open(&temp, (mine, shards)).is_err());
        KernelRun::open(&temp, (1 - mine, shards))?;
        // Job descriptors are checked in every shard.
        fs::write(original, b"{}")?;
        assert!(KernelRun::open(&temp, (1 - mine, shards)).is_err());
        Ok(fs::remove_dir_all(temp)?)
    }

    #[test]
    fn plan_metadata_cannot_redirect_a_batch() -> Result<()> {
        let temp = std::env::temp_dir().join(format!("vlean-redirect-{}", std::process::id()));
        let _ = fs::remove_dir_all(&temp);
        planned(&temp)?;
        let path = temp.join("plan.json");
        let original = fs::read(&path)?;
        let plan: Value = serde_json::from_slice(&original)?;
        let batches = plan["batches"].as_array().unwrap();
        let piece = batches.iter().position(|b| !b["piece"].is_null()).unwrap();
        let rejects = |plan: &Value, expected: &str| -> Result<()> {
            fs::write(&path, plan.to_string())?;
            let error = format!("{:#}", KernelRun::open(&temp, (0, 1)).err().unwrap());
            assert!(error.contains("plan index checksum differs"), "{error}");
            stamp(&temp)?;
            let error = format!("{:#}", KernelRun::open(&temp, (0, 1)).err().unwrap());
            assert!(error.contains(expected), "{error}");
            Ok(())
        };

        let mut changed = plan.clone();
        changed["jobs"]["batches"][piece] = "../plan.json".into();
        rejects(&changed, "invalid job file checksum")?;

        // Descriptors with matching checksums and hostile artifact names.
        let id = plan["jobs"]["batches"][piece].as_str().unwrap();
        let job: Value = serde_json::from_slice(&fs::read(temp.join("jobs").join(id))?)?;
        for (field, expected) in [
            ("key", "job certificate key"),
            ("source", "invalid job file checksum"),
        ] {
            let (mut changed, mut job) = (plan.clone(), job.clone());
            if field == "key" {
                job["key"] = "../../escape".into();
                changed["batches"][piece]["key"] = "../../escape".into();
            } else {
                job["piece"]["source"] = "../../escape".into();
                changed["batches"][piece]["piece"]["source"] = "../../escape".into();
            }
            let bytes = job.to_string();
            let id = Id(sha(bytes.as_bytes()));
            fs::write(id.path(&temp)?, bytes)?;
            changed["jobs"]["batches"][piece] = id.0.into();
            rejects(&changed, expected)?;
        }

        fs::write(&path, original)?;
        stamp(&temp)?;
        KernelRun::open(&temp, (0, 1))?;
        let outside = temp.with_extension("outside");
        fs::create_dir_all(&outside)?;
        std::os::unix::fs::symlink(&outside, temp.join("kernel"))?;
        assert!(KernelRun::open(&temp, (0, 1)).is_err());
        fs::remove_dir_all(temp)?;
        Ok(fs::remove_dir_all(outside)?)
    }
}
