//! Real kernel, link and join proofs. Run in the scope documented in section 10.10.
#[path = "../../vlean-plan/tests/common/certificate_paths.rs"]
mod certificate_paths;
mod support;
use eyre::{ensure, OptionExt, Result, WrapErr};
use openvm_stark_backend::{
    codec::Encode, proof::Proof, prover::DeviceDataTransporter, StarkEngine,
};
use p3_field::PrimeCharacteristicRing;
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io::BufReader,
    os::{fd::AsRawFd, unix::fs::PermissionsExt},
    path::{Path, PathBuf},
    process::Command,
};
use vlean_circuit::{Engine, SC};
use vlean_hash as h;
use vlean_hash::F;
use vlean_plan::{Manifest, Plan};
use vlean_prove::JoinProver;
use vlean_verify::{AcceptedNode, Component, Export, Opening, UserPolicy, Verifier};

fn name(s: &str) -> Vec<Component> {
    vec![Component::Str(s.to_owned())]
}
fn cli(binary: &Path, args: &[&Path]) -> Result<String> {
    cli_with_path(binary, args, None)
}

fn cli_with_path(binary: &Path, args: &[&Path], path: Option<&std::ffi::OsStr>) -> Result<String> {
    let seconds = if args.first().is_some_and(|arg| *arg == Path::new("plan")) {
        "180"
    } else {
        "3600"
    };
    let mut cmd = Command::new("timeout");
    cmd.args(["--kill-after=5s", seconds])
        .arg(binary)
        .args(args);
    if let Some(path) = path {
        cmd.env("PATH", path);
    }
    let o = cmd
        .output()
        .wrap_err_with(|| format!("launch vlean {binary:?} {args:?}"))?;
    ensure!(
        o.status.success(),
        "vlean {args:?} exited with {}\n{}\n{}",
        o.status,
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    Ok(String::from_utf8(o.stderr)?)
}

fn opening(m: &Manifest, b: usize, i: usize) -> Result<Opening> {
    let e = &m.batches[b][i];
    Ok(Opening {
        address: e.address,
        axioms: e.axioms.clone(),
        axiom_set: h::to_u32s(&h::axiom_set(
            &e.axioms
                .iter()
                .copied()
                .map(h::from_u32s)
                .collect::<Vec<_>>(),
        )?),
        path: m.batch_opening(b, i)?,
    })
}

fn position(manifest: &Manifest, theorem: &str) -> (usize, usize) {
    manifest
        .batches
        .iter()
        .enumerate()
        .find_map(|(i, batch)| {
            batch
                .iter()
                .position(|entry| entry.name == theorem)
                .map(|j| (i, j))
        })
        .expect("theorem in fixture")
}

// Reconstruct the policy from the known PhaseA declarations and the canonical
// tree shape. The verifier checks these assumptions against the open proof.
fn policy_prefix(manifest: &Manifest, count: usize) -> Vec<AcceptedNode> {
    fn tree<T>(
        items: &[T],
        out: &mut Vec<AcceptedNode>,
        leaf: &impl Fn(&T, &mut Vec<AcceptedNode>),
    ) {
        if let [item] = items {
            leaf(item, out);
        } else {
            let (l, r) = items.split_at(h::largest_power_of_two_below(items.len()));
            tree(l, out, leaf);
            tree(r, out, leaf);
            out.push(AcceptedNode::Branch);
        }
    }
    let mut out = Vec::new();
    tree(&manifest.batches[..count], &mut out, &|batch, out| {
        tree(batch, out, &|e, out| {
            let axioms: &[&str] = match e.name.as_str() {
                "baseP" | "throughDelta" | "throughLet" => &["baseP"],
                "baseProof" | "useAxiom" => &["baseP", "baseProof"],
                _ => &[],
            };
            out.push(AcceptedNode::Entry {
                declaration: name(&e.name),
                axioms: axioms.iter().map(|s| name(s)).collect(),
            });
        })
    });
    out
}

fn other_key(run: &Path, plan: &Plan) -> Result<Vec<u8>> {
    // A separate transcript key over the same AIRs and roots. Authenticate the sample
    // under that key before using it in the production verifier negative test.
    let (first, j) = vlean_join::generate_keys()?;
    let n = plan.nodes.last().unwrap();
    assert_eq!(n.layer, 2);
    let mut pk = j.proving_key().clone();
    pk.vk_pre_hash[0] += F::ONE;
    let vk = pk.get_vk();
    let e = Engine::new(pk.params.clone());
    let children = n
        .children
        .iter()
        .map(|i| {
            Ok(Proof::<SC>::decode_from_bytes_using_vk(
                &first.proving_key().get_vk().inner,
                &fs::read(run.join(format!("joins/{i}.proof")))?,
            )?)
        })
        .collect::<Result<Vec<_>>>()?;
    let ctx = j.proving_ctx(&children, vlean_prove::Mode::Replace(&[]))?;
    let p = e
        .prove(&e.device().transport_pk_to_device(&pk), ctx)
        .map_err(|e| eyre::eyre!("{e:?}"))?;
    e.verify(&vk, &p)
        .map_err(|err| eyre::eyre!("other key: {err:?}"))?;
    Ok(p.encode_to_vec()?)
}
fn check_failed_replan(run: &Path, binary: &Path, args: &[&Path]) -> Result<()> {
    let certificates = || -> std::io::Result<std::collections::BTreeSet<PathBuf>> {
        fs::read_dir(run.join("certificates"))?
            .map(|entry| entry.map(|entry| entry.path()))
            .filter(|entry| entry.as_ref().is_ok_and(|path| path.is_file()))
            .collect()
    };
    let cached = certificates()?;
    let jobs = fs::read_dir(run.join("jobs"))?.collect::<std::io::Result<Vec<_>>>()?;
    let published = ["plan.json", "manifest.json", "binding.json"]
        .map(|name| run.join(name))
        .into_iter()
        .chain(cached.iter().cloned())
        .chain(jobs.iter().map(|entry| entry.path()))
        .map(|path| Ok((fs::read(&path)?, path)))
        .collect::<std::io::Result<Vec<_>>>()?;
    let stamp = run.join("plan.sha256");
    let original = fs::read(&stamp)?;
    fs::write(&stamp, b"interrupted plan checksum")?;
    let shim = run.join("systemd-run");
    fs::write(
        &shim,
        r#"#!/bin/bash
if [[ ${@: -2:1} == plan ]]; then
    echo "injected planning scope failure" >&2
    exit 1
fi
PATH=${PATH#*:}
exec systemd-run "$@"
"#,
    )?;
    fs::set_permissions(&shim, fs::Permissions::from_mode(0o700))?;
    let path = std::env::join_paths(
        std::iter::once(run.to_path_buf()).chain(
            std::env::var_os("PATH")
                .iter()
                .flat_map(std::env::split_paths),
        ),
    )?;
    let failed = Command::new("timeout")
        .args(["--kill-after=5s", "180"])
        .arg(binary)
        .args(args)
        .env("PATH", path)
        .output()?;
    let stderr = String::from_utf8_lossy(&failed.stderr);
    assert_eq!(failed.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("Replanning") && stderr.contains("read plan checksum"),
        "{stderr}"
    );
    assert!(stderr.contains("plan worker 0 failed"), "{stderr}");
    assert_eq!(certificates()?, cached);
    for (expected, path) in published {
        assert_eq!(fs::read(&path)?, expected, "{path:?}");
    }
    fs::write(stamp, original)?;
    Ok(())
}

#[test]
fn verify_and_resume_phase_a() -> Result<()> {
    support::in_scratch(check_resume)
}

#[test]
fn schedules_prove_the_same_statement() -> Result<()> {
    support::in_scratch(|scratch| {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let bin = env!("CARGO_BIN_EXE_vlean");
        let invoke = |args: &[&std::ffi::OsStr], jobs: &str| -> Result<(String, String)> {
            let output = Command::new("timeout")
                .args(["--kill-after=5s", "600", bin])
                .args(args)
                .env("VLEAN_JOBS", jobs)
                .env("VLEAN_PLAN_WORKERS", jobs)
                .env(
                    "VLEAN_MACHINE_MEMORY_MIB",
                    if jobs == "1" { "10240" } else { "20480" },
                )
                // Leave room for four jobs even when available host memory
                // would give one proof all sixteen threads by default.
                .env("VLEAN_KERNEL_THREADS", "4")
                .env("VLEAN_RECURSION_THREADS", "4")
                .env("RAYON_NUM_THREADS", "16")
                .env_remove("VLEAN_CPU_SLOTS")
                .output()?;
            ensure!(
                output.status.success(),
                "{args:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            Ok((
                String::from_utf8(output.stdout)?,
                String::from_utf8(output.stderr)?,
            ))
        };
        let arg = std::ffi::OsStr::new;
        let address = invoke(
            &[
                arg("hash"),
                arg("useAxiom"),
                arg("--export"),
                export.as_os_str(),
            ],
            "1",
        )?
        .0;
        let mut results = Vec::new();
        for jobs in ["1", "4"] {
            let run = scratch.join(jobs);
            fs::create_dir(&run)?;
            let publication = run.join("result.vlean");
            let claim = run.join("result.vclaim");
            if jobs == "1" {
                invoke(
                    &[
                        arg("plan"),
                        export.as_os_str(),
                        arg("--rows"),
                        arg("380"),
                        arg("--work-dir"),
                        run.as_os_str(),
                    ],
                    jobs,
                )?;
            }
            let (report, diagnostics) = invoke(
                &[
                    arg("prove"),
                    export.as_os_str(),
                    arg("--json"),
                    arg("--rows"),
                    arg("380"),
                    arg("--work-dir"),
                    run.as_os_str(),
                    arg("-o"),
                    publication.as_os_str(),
                ],
                jobs,
            )?;
            let json: serde_json::Value = serde_json::from_str(&report)?;
            let peak = json["timing"]["peak_proof_jobs"].as_u64().unwrap();
            if jobs == "1" {
                assert_eq!(peak, 1);
            } else {
                if std::thread::available_parallelism().is_ok_and(|n| n.get() >= 4) {
                    assert!(peak > 1, "parallel run did not overlap proof jobs");
                }
                assert!(
                    diagnostics
                        .lines()
                        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
                        .any(|event| event["event"] == "job_finish"
                            && event["stage"] == "early-join"
                            && event["success"] == true),
                    "{diagnostics}"
                );
            }
            invoke(
                &[
                    arg("open"),
                    publication.as_os_str(),
                    arg("useAxiom"),
                    arg("-o"),
                    claim.as_os_str(),
                ],
                jobs,
            )?;
            let (verified, _) = invoke(
                &[
                    arg("verify"),
                    arg("--json"),
                    claim.as_os_str(),
                    arg("--address"),
                    arg(address.trim()),
                    arg("--allow-any-axioms"),
                    arg("--strict-publication"),
                    publication.as_os_str(),
                    arg("--export"),
                    export.as_os_str(),
                ],
                jobs,
            )?;
            let verified: serde_json::Value = serde_json::from_str(&verified)?;
            assert_eq!(verified["result"], "accepted");
            assert_eq!(verified["after"], json["after"]);
            assert_eq!(verified["before"], json["before"]);
            assert_eq!(verified["proven"][0]["address"], address.trim());
            // Completion order may change batch boundaries, paths and roots.
            // Compare every published declaration and the verified opening,
            // including the axiom bounds, across the two layouts.
            let manifest: Manifest = serde_json::from_slice(&fs::read(run.join("manifest.json"))?)?;
            let mut entries: Vec<_> = manifest
                .batches
                .into_iter()
                .flatten()
                .map(|e| (e.name, e.address, e.info, e.axioms))
                .collect();
            entries.sort_unstable();
            assert_eq!(entries.len(), 10);
            results.push((
                manifest.before_root,
                entries,
                json["covered"].clone(),
                json["skipped"].clone(),
                json["excluded"].clone(),
                verified["proven"].clone(),
            ));
        }
        assert_eq!(results[0], results[1]);
        Ok(())
    })
}

#[test]
#[ignore = "generates a real kernel and Link proof in systemd scopes"]
fn a_promoted_unit_proves_whole_and_preserves_its_pin() -> Result<()> {
    support::in_scratch(|scratch| {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/IdProof.ndjson");
        let bin = Path::new(env!("CARGO_BIN_EXE_vlean"));
        let publication = scratch.join("whole.vlean");
        let run = scratch.join("work");
        let budget = [
            Path::new("--ordinary-rows"),
            Path::new("12"),
            Path::new("--rows"),
            Path::new("250"),
            Path::new("--work-dir"),
            &run,
        ];
        let prove = || {
            let mut args = vec![Path::new("prove"), &export];
            args.extend(budget);
            args.extend([Path::new("-o"), &publication]);
            cli(bin, &args)
        };
        prove()?;
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        assert_eq!(plan.batches.len(), 1);
        assert!(plan.pieces.is_empty());
        let batch = &plan.batches[0];
        assert_eq!(batch.units, ["idProof"]);
        assert!(batch.rows > 12 && batch.rows <= 250);
        let verifier = Verifier::local()?;
        let check = || -> Result<()> {
            let doc = vlean_verify::wire::Document::load(&publication)?;
            verifier.authenticate(&doc)?;
            Ok(())
        };
        check()?;
        let pin = fs::read(run.join("after.vlist"))?;
        fs::remove_file(&publication)?;
        prove()?;
        check()?;
        assert_eq!(fs::read(run.join("after.vlist"))?, pin);

        let attempt = Command::new(bin)
            .arg("prove")
            .arg(&export)
            .args(["--ordinary-rows", "13", "--rows", "250", "--work-dir"])
            .arg(&run)
            .arg("-o")
            .arg(scratch.join("other.vlean"))
            .output()?;
        let diagnostic = String::from_utf8(attempt.stderr)?;
        ensure!(
            !attempt.status.success() && diagnostic.contains("pinned"),
            "{diagnostic}"
        );
        assert_eq!(fs::read(run.join("after.vlist"))?, pin);
        Ok(())
    })
}

#[test]
fn streamed_cut_proves_a_rearrange() -> Result<()> {
    support::in_scratch(|run| {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/IdProof.ndjson");
        let bin = Path::new(env!("CARGO_BIN_EXE_vlean"));
        let publication = run.join("cut.vlean");
        let diagnostics = cli(
            bin,
            &[
                Path::new("prove"),
                &export,
                Path::new("--work-dir"),
                &run,
                Path::new("--rows"),
                Path::new("12"),
                Path::new("-o"),
                &publication,
            ],
        )?;
        let events: Vec<serde_json::Value> = diagnostics
            .lines()
            .filter_map(|line| serde_json::from_str(line).ok())
            .collect();
        let rearrange = events
            .iter()
            .find(|e| e["event"] == "plan_join" && e["rearrange"] == true)
            .ok_or_eyre("cut did not stream a Rearrange descriptor")?;
        ensure!(
            events.iter().any(|e| e["event"] == "job_finish"
                && e["stage"] == "early-join"
                && e["index"] == rearrange["index"]
                && e["success"] == true),
            "streamed Rearrange did not prove: {diagnostics}"
        );
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        assert!(plan.pieces.len() > 1 && !plan.prunes.is_empty());
        let doc = vlean_verify::wire::Document::load(&publication)?;
        Verifier::local()?.authenticate(&doc)?;
        Ok(())
    })
}

#[test]
fn a_full_scope_kernel_retry_does_not_block_the_batch_stream() -> Result<()> {
    support::in_scratch(|run| {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let bin = env!("CARGO_BIN_EXE_vlean");
        let search = std::env::var_os("PATH").unwrap();
        let real = std::env::split_paths(&search)
            .map(|p| p.join("systemd-run"))
            .find(|p| p.is_file())
            .unwrap();
        let path = std::env::join_paths(
            std::iter::once(run.clone()).chain(std::env::split_paths(&search)),
        )?;
        let wrapper = run.join("systemd-run");
        fs::write(
            &wrapper,
            r#"#!/bin/sh
for arg do stage=$last; last=$arg; done
wait_file() {
    i=0
    until [ -e "$1" ] || [ "$i" -ge 400 ]; do
        i=$((i + 1))
        sleep .05
    done
    [ -e "$1" ]
}
case "$stage:$last" in
    plan:0)
        # Replay materialized planner descriptors. A real scope must exec in
        # its launcher child and cannot be invoked from this shell as a grandchild.
        first=1
        while IFS= read -r line; do
            printf '%s\n' "$line"
            case "$line" in
                *'"event":"plan_batch"'*)
                    if [ "$first" = 1 ]; then wait_file "$OOM" || exit 75; first=0; fi
                    ;;
            esac
        done < "$PLAN_EVENTS"
        wait_file "$OTHER" || exit 75
        exit 0
        ;;
    kernel:0)
        if [ ! -e "$OOM" ]; then touch "$OOM"; exit 72; fi
        # A later K has now completed and the originally killed K has been
        # admitted at its full cap. The separate OOM probe proves to completion.
        echo "stop after the streamed kernels" >&2
        exit 75
        ;;
    kernel:*)
        if [ -e "$OOM" ]; then touch "$OTHER"; fi
        ;;
esac
exec "$SYSTEMD_RUN" "$@"
"#,
        )?;
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))?;
        let work = run.join("stream.work");
        let publication = run.join("result.vlean");
        let budget = ["--rows", "65", "--memory-mib", "4096"];
        let planned = cli(
            Path::new(bin),
            &[
                Path::new("plan"),
                &export,
                Path::new("--rows"),
                Path::new("65"),
                Path::new("--memory-mib"),
                Path::new("4096"),
                Path::new("--work-dir"),
                &work,
            ],
        )?;
        let artifacts = ["plan.json", "manifest.json"].map(|file| fs::read(work.join(file)));
        let stream = planned
            .lines()
            .filter(|line| {
                serde_json::from_str::<serde_json::Value>(line)
                    .is_ok_and(|v| v["event"] == "plan_batch")
            })
            .collect::<Vec<_>>()
            .join("\n")
            + "\n";
        fs::write(run.join("plan.stdout"), stream)?;
        // Keep the real index and descriptor files, but force the launcher to
        // depend on the stub's stream instead of loading the index up front.
        for marker in ["plan.sha256", "after.vlist"] {
            fs::rename(work.join(marker), run.join(marker))?;
        }
        let output = Command::new("timeout")
            .args(["--kill-after=5s", "600", bin, "prove"])
            .arg(&export)
            .args(budget)
            .args(["--partial", "--work-dir"])
            .arg(&work)
            .arg("-o")
            .arg(&publication)
            .env("PATH", path)
            .env("SYSTEMD_RUN", real)
            .env("PLAN_EVENTS", run.join("plan.stdout"))
            .env("OOM", run.join("oom"))
            .env("OTHER", run.join("other"))
            .env("VLEAN_MACHINE_MEMORY_MIB", "6400")
            .env("VLEAN_JOBS", "1")
            .env("RAYON_NUM_THREADS", "4")
            .env("VLEAN_KERNEL_THREADS", "2")
            .env("VLEAN_RECURSION_THREADS", "2")
            .output()?;
        let stderr = String::from_utf8(output.stderr)?;
        ensure!(
            output.status.code() == Some(1) && stderr.contains("stop after the streamed kernels"),
            "{stderr}"
        );
        let events: Vec<serde_json::Value> = stderr
            .lines()
            .filter_map(|line| serde_json::from_str(line).ok())
            .collect();
        let job = |event: &str, stage: &str, index: Option<u64>| {
            events
                .iter()
                .position(|v| {
                    v["event"] == event
                        && v["stage"] == stage
                        && index.is_none_or(|i| v["index"] == i)
                })
                .unwrap()
        };
        let oom = job("job_finish", "kernel", Some(0));
        assert_eq!(events[oom]["exit"], 72);
        let retry = events[oom + 1..]
            .iter()
            .find(|event| {
                event["event"] == "job_start" && event["stage"] == "kernel" && event["index"] == 0
            })
            .expect("full-cap kernel retry");
        assert_eq!(retry["memory_mib"], 4096, "{stderr}");
        assert!(
            events[oom + 1..job("job_finish", "plan", None)]
                .iter()
                .any(|v| {
                    v["event"] == "job_start" && v["stage"] == "kernel" && v["index"] != 0
                }),
            "{stderr}"
        );
        assert!(
            events.iter().any(|e| e["event"] == "job_finish"
                && e["stage"] == "kernel"
                && e["index"] != 0
                && e["success"] == true),
            "{stderr}"
        );
        for (file, expected) in ["plan.json", "manifest.json"].into_iter().zip(artifacts) {
            assert_eq!(fs::read(work.join(file))?, expected?);
        }
        assert!(!publication.exists());
        Ok(())
    })
}

fn check_resume(run: PathBuf) -> Result<()> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let input = dir.join("../../tests/lean/PhaseA.ndjson");
    let executable = File::open(env!("CARGO_BIN_EXE_vlean"))?;
    let binary = PathBuf::from(format!(
        "/proc/{}/fd/{}",
        std::process::id(),
        executable.as_raw_fd()
    ));
    let scope = Command::new("systemd-run")
        .args([
            "--scope",
            "-q",
            "-p",
            "MemoryMax=10G",
            "-p",
            "MemorySwapMax=0",
            "true",
        ])
        .output()
        .wrap_err("workflow requires systemd-run and cgroup v2 memory scopes")?;
    ensure!(
        scope.status.success(),
        "workflow requires permission to start a memory-limited systemd scope: {}",
        String::from_utf8_lossy(&scope.stderr)
    );
    eprintln!("PhaseA workflow artifacts: {}", run.display());
    let p = Path::new;
    let publication = run.join("phase.vlean");
    let prove_args = [
        p("prove"),
        &input,
        p("--work-dir"),
        &run,
        p("--rows"),
        p("380"),
        p("-o"),
        &publication,
    ];
    let prove = || cli(&binary, &prove_args);
    let plan_args = |rows: &'static str| {
        [
            p("plan"),
            &input,
            p("--work-dir"),
            &run,
            p("--rows"),
            p(rows),
        ]
    };
    let create_plan = |rows| -> Result<Plan> {
        cli(&binary, &plan_args(rows))?;
        vlean_plan::pipeline::read_plan(&run)
    };
    let old_plan = create_plan("320")?;
    let old = certificate_paths::ordinary_certificates(&run, &old_plan)?;
    assert_eq!(old.len(), 4);
    let stale = old
        .iter()
        .map(|(_, p)| Ok((p.clone(), fs::read(p)?)))
        .collect::<Result<Vec<_>>>()?;
    let plan = create_plan("380")?;
    let certificates = certificate_paths::ordinary_certificates(&run, &plan)?;
    let (stale_path, stale) = stale
        .into_iter()
        .find(|(path, _)| !certificates.iter().any(|(_, p)| p == path))
        .expect("a certificate specific to the earlier budget");
    assert!(!stale_path.exists());
    assert!(!stale_path.with_extension("check").exists());
    let contents = certificates
        .iter()
        .map(|(_, p)| Ok(fs::read(p)?))
        .collect::<Result<Vec<_>>>()?;
    assert!(certificates.len() >= 3);
    check_failed_replan(&run, &binary, &plan_args("380"))?;
    let jobs = |report: &str| -> Vec<serde_json::Value> {
        report
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter(|event| event["event"] == "job")
            .collect()
    };
    let certificate_events = jobs(&prove()?);
    assert!(!certificate_events
        .iter()
        .any(|job| matches!(job["stage"].as_str(), Some("certificate" | "certificates"))));

    fs::remove_file(&certificates[0].1)?;
    fs::write(&certificates[1].1, &contents[1][..contents[1].len() / 2])?;
    fs::write(&certificates[2].1, &contents[0])?;
    fs::remove_file(certificates[2].1.with_extension("check"))?;
    let report = prove()?;
    assert_eq!(
        jobs(&report)
            .iter()
            .filter(|job| job["stage"] == "certificates" && job["created"] == true)
            .count(),
        1
    );
    for ((_, path), bytes) in certificates.iter().zip(&contents) {
        assert_eq!(fs::read(path)?, *bytes);
    }
    let m: Manifest = serde_json::from_reader(File::open(run.join("manifest.json"))?)?;
    let readproof = || fs::read(run.join("final.proof"));
    assert!(m.batches.len() >= 3);
    let export = Export::read(BufReader::new(File::open(&input)?))?;
    let mut policy = UserPolicy {
        root: m.after_root,
        theorem: name("useAxiom"),
        allowed_axioms: vec![name("baseP"), name("baseProof")],
        before: vec![],
    };
    let (batch, entry) = position(&m, "useAxiom");
    let mut w = opening(&m, batch, entry)?;
    let verifier = Verifier::local()?;
    let proof = readproof()?;
    assert!(
        !verifier
            .verify(&export, &policy, &w, &proof, None)?
            .conditional
    );
    let reject = |p: &UserPolicy, w: &Opening, b: &[u8]| {
        verifier
            .verify(&export, p, w, b, None)
            .err()
            .expect("must reject")
            .to_string()
    };
    // Same hashed statement and allowed list, distinct native rejection reasons.
    policy.theorem = name("idProof");
    assert_eq!(reject(&policy, &w, &proof), "theorem address");
    policy.theorem = name("useAxiom");
    let ax = w.axioms.pop().unwrap();
    assert_eq!(reject(&policy, &w, &proof), "axiom set digest");
    w.axioms.push(ax);
    // Dropping each allowed name in turn rejects the opening at that axiom's address, whatever
    // order the addresses sort in.
    let mut named = std::collections::BTreeSet::new();
    for i in 0..policy.allowed_axioms.len() {
        let allowed = policy.allowed_axioms.remove(i);
        named.insert(reject(&policy, &w, &proof));
        policy.allowed_axioms.insert(i, allowed);
    }
    let outside = |a| {
        format!(
            "axiom outside allowlist: {}",
            vlean_verify::wire::Hex::from(h::from_u32s(a))
        )
    };
    assert_eq!(named.len(), 2);
    assert_eq!(named, w.axioms.iter().copied().map(outside).collect());
    w.path[0].current_on_right = !w.path[0].current_on_right;
    assert_eq!(reject(&policy, &w, &proof), "theorem opening endpoint");
    w.path[0].current_on_right = !w.path[0].current_on_right;
    // The right half is a genuine open J0 proof. Its after root is the published root.
    let right = *plan.nodes.last().unwrap().children.last().unwrap();
    let right_proof = fs::read(run.join(format!("joins/{right}.proof")))?;
    assert_eq!(reject(&policy, &w, &right_proof), "before or after root");
    let left = plan.nodes.last().unwrap().children[0];
    let left_path = run.join(format!("joins/{left}.proof"));
    let left_proof = fs::read(&left_path)?;
    let closed = verifier.verify(&export, &policy, &w, &right_proof, Some(&left_proof))?;
    closed.require_unconditional()?;
    assert_eq!(closed.before_basis, "closed_prior");
    assert_eq!(closed.prior_proof_sha256.as_ref().unwrap().len(), 64);
    for invalid_prior in [&right_proof, &proof] {
        assert_eq!(
            verifier
                .verify(&export, &policy, &w, &right_proof, Some(invalid_prior))
                .err()
                .unwrap()
                .to_string(),
            "before or after root"
        );
    }
    // An interpreted assumption whose content the consumer knows cannot stand in for the full before tree.
    policy.before.push(AcceptedNode::Entry {
        declaration: name("baseP"),
        axioms: vec![name("baseP")],
    });
    assert_eq!(reject(&policy, &w, &right_proof), "before or after root");
    assert!(verifier
        .verify(&export, &policy, &w, &right_proof, Some(&left_proof))
        .err()
        .unwrap()
        .to_string()
        .contains("or a closed prior"));
    let prefix = h::largest_power_of_two_below(m.batches.len());
    policy.before = policy_prefix(&m, prefix);
    let (other_batch, other_entry) = position(&m, "idProof");
    assert!(other_batch >= prefix);
    let other_opening = opening(&m, other_batch, other_entry)?;
    policy.theorem = name("idProof");
    assert_eq!(
        reject(&policy, &other_opening, &right_proof),
        "theorem check rests on explicit assumptions"
    );
    let conditional =
        verifier.verify_allow_assumptions(&export, &policy, &other_opening, &right_proof, None)?;
    assert!(conditional.require_unconditional().is_err());
    assert_eq!(conditional.before_basis, "assumptions");
    assert!(conditional.theorem_assumption_index.is_none());
    assert!(conditional.assumed_axioms_missing_self.is_empty());
    assert!(conditional.conditional);
    assert_eq!(
        conditional.assumed_triples_in_leaf_order.len(),
        m.batches[..prefix].iter().map(Vec::len).sum::<usize>()
    );
    for (triple, entry) in conditional
        .assumed_triples_in_leaf_order
        .iter()
        .zip(m.batches[..prefix].iter().flatten())
    {
        assert_eq!((triple.address, triple.info), (entry.address, entry.info));
        assert_eq!(
            triple.axiom_set,
            h::to_u32s(&h::axiom_set(
                &entry
                    .axioms
                    .iter()
                    .copied()
                    .map(h::from_u32s)
                    .collect::<Vec<_>>()
            )?)
        );
    }
    // A unary lift of the last link retains the earlier admitted theorem.
    policy.theorem = name("useAxiom");
    let last = m.batches.len() - 1;
    assert!(batch < last);
    policy.before = policy_prefix(&m, last);
    let occurrence = m.batches[..batch].iter().map(Vec::len).sum::<usize>() + entry;
    let self_case = |bytes: &[u8]| -> Result<()> {
        let checked = verifier.verify_allow_assumptions(&export, &policy, &w, bytes, None)?;
        ensure!(
            checked.theorem_assumption_index == Some(occurrence),
            "assumed theorem occurrence"
        );
        ensure!(
            checked.require_unconditional().is_err(),
            "conditional result accepted as unconditional"
        );
        Ok(())
    };
    {
        let e = Engine::new(openvm_stark_sdk::config::app_params_with_100_bits_security(
            24,
        ));
        let (_, k) = vlean_circuit::KernelCircuit::new().keygen(&e);
        let l = vlean_prove::LinkProver::new(std::sync::Arc::new(k))?;
        let last = Proof::<SC>::decode_from_bytes_using_vk(
            &l.proving_key().get_vk().inner,
            &fs::read(run.join(format!("links/{last}.proof")))?,
        )?;
        drop(l);
        let (first, _) = vlean_join::generate_keys()?;
        let proof = first
            .prove(&[last], vlean_prove::Mode::Replace(&[]))?
            .encode_to_vec()?;
        self_case(&proof)?;
    }
    policy.before.clear();
    let link = fs::read(run.join("links/0.proof"))?;
    let msg = reject(&policy, &w, &link);
    assert_eq!(msg, "final proof does not use the join frame");
    let other = other_key(&run, &plan)?;
    assert!(reject(&policy, &w, &other).contains("root STARK"));
    // A cached proof can survive a layout change at the same file index.
    fs::write(&left_path, &right_proof)?;
    fs::write(&stale_path, &stale)?;
    let partial = certificates[0].1.with_extension("partial-123-0");
    fs::write(&partial, &contents[0][..16])?;
    fs::write(&certificates[0].1, &stale)?;
    let forged = &certificates[1].1;
    fs::write(forged, &contents[0])?;
    let check = forged.with_extension("check");
    let mut hint: serde_json::Value = serde_json::from_reader(File::open(&check)?)?;
    hint["digest"] = serde_json::json!(<[u8; 32]>::from(Sha256::digest(&contents[0])));
    hint["bytes"] = serde_json::json!(contents[0].len());
    serde_json::to_writer(File::create(check)?, &hint)?;
    // Make the shared worker fail after publishing its prefix. Restore the
    // last certificate when the first per-batch scope starts.
    let (_, blocked) = certificates.last().unwrap();
    fs::rename(blocked, run.join("fallback-certificate"))?;
    fs::create_dir(blocked)?;
    fs::write(
        run.join("fallback-filename"),
        blocked.file_name().unwrap().as_encoded_bytes(),
    )?;
    let scope_shim = run.join("systemd-run");
    fs::write(
        &scope_shim,
        r#"#!/bin/bash
PATH=${PATH#*:}
args=("$@")
if [[ ${args[-2]} == certificate ]]; then
    run=${args[-3]}
    filename=$(< "$run/fallback-filename")
    if [[ -d "$run/certificates/$filename" ]]; then
        rmdir -- "$run/certificates/$filename" || exit "$?"
        mv -- "$run/fallback-certificate" "$run/certificates/$filename" || exit "$?"
    fi
fi
exec systemd-run "$@"
"#,
    )?;
    fs::set_permissions(&scope_shim, fs::Permissions::from_mode(0o700))?;
    let path = std::env::join_paths(
        std::iter::once(run.clone()).chain(
            std::env::var_os("PATH")
                .iter()
                .flat_map(std::env::split_paths),
        ),
    )?;
    let report = cli_with_path(&binary, &prove_args, Some(&path))?;
    assert!(
        report.contains("retrying certificates in per-batch scopes"),
        "{report}"
    );
    assert!(!stale_path.exists());
    assert!(!partial.exists());
    assert!(
        report.contains(&format!(
            "rebuilding {} after before or after root",
            left_path.display()
        )),
        "{report}"
    );
    let reported = jobs(&report);
    assert!(reported
        .iter()
        .any(|job| job["stage"] == "certificates" && job["success"] == false));
    assert!(!reported
        .iter()
        .any(|job| job["stage"] == "certificate" && job["index"] == certificates[0].0));
    assert_eq!(fs::read(&certificates[0].1)?, contents[0]);
    let created = reported
        .iter()
        .filter(|v| v["created"] == true)
        .collect::<Vec<_>>();
    assert_eq!(created.len(), 1);
    assert_eq!(created[0]["stage"], "join");
    assert_eq!(created[0]["index"], left);
    let kernels = reported
        .iter()
        .filter(|v| v["stage"] == "kernel")
        .collect::<Vec<_>>();
    assert_eq!(kernels.len(), plan.batches.len());
    assert!(kernels.iter().all(|v| v["created"] == false));
    assert_eq!(fs::read(forged)?, contents[0]);
    verifier.verify(&export, &policy, &w, &readproof()?, None)?;

    let kernel = run
        .join("kernel")
        .join(forged.file_name().unwrap())
        .with_extension("proof");
    fs::rename(kernel, run.join("withheld-kernel.proof"))?;
    let report = prove()?;
    let created = jobs(&report)
        .into_iter()
        .filter(|v| v["created"] == true)
        .collect::<Vec<_>>();
    assert_eq!(created.len(), 2);
    assert_eq!(created[0]["stage"], "certificate");
    assert_eq!(created[1]["stage"], "kernel");
    for job in created {
        assert_eq!(job["index"], certificates[1].0);
    }
    for ((_, path), bytes) in certificates.iter().zip(&contents) {
        assert_eq!(fs::read(path)?, *bytes);
    }
    verifier.verify(&export, &policy, &w, &readproof()?, None)?;
    Ok(())
}

#[test]
#[ignore = "production split K, Link, Join and Rearrange proofs"]
fn judgment_split_e2e() -> Result<()> {
    support::in_scratch(check_split)
}
fn check_split(run: PathBuf) -> Result<()> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let input = dir.join("../../tests/lean/IdProof.ndjson");
    let bin = Path::new(env!("CARGO_BIN_EXE_vlean"));
    let p = Path::new;
    let publication = run.join("split.vlean");
    let args = [
        p("prove"),
        &input,
        p("--work-dir"),
        &run,
        p("--rows"),
        p("12"),
        p("-o"),
        &publication,
    ];
    // Interrupt the production pipeline at its first proof worker.
    let wrapper = run.join("systemd-run");
    fs::write(&wrapper, "#!/bin/sh\nfor arg do stage=$last; last=$arg; done\nif [ \"$stage:$last\" = kernel:0 ]; then exit 75; fi\nexec \"$SYSTEMD_RUN\" \"$@\"\n")?;
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))?;
    let path = std::env::var_os("PATH").unwrap();
    let real = std::env::split_paths(&path)
        .map(|dir| dir.join("systemd-run"))
        .find(|p| p.is_file())
        .expect("systemd-run on PATH");
    let path =
        std::env::join_paths(std::iter::once(run.clone()).chain(std::env::split_paths(&path)))?;
    let interrupted = Command::new(bin)
        .args(args)
        .env("PATH", path)
        .env("SYSTEMD_RUN", real)
        .output()?;
    ensure!(
        !interrupted.status.success()
            && String::from_utf8_lossy(&interrupted.stderr).contains("kernel worker 0"),
        "unexpected interruption: {}",
        String::from_utf8_lossy(&interrupted.stderr)
    );
    let plan: Plan = vlean_plan::pipeline::read_plan(&run)?;
    ensure!(
        plan.pieces.len() > 1 && plan.prunes.len() == 1,
        "expected split and prune"
    );
    ensure!(
        plan.manifest.before_root == h::to_u32s(&h::empty()),
        "strict E"
    );
    // A valid producer certificate from a different job cannot be resumed as piece one.
    let expected = vlean_refcheck::check(
        plan.pieces[&1]
            .certificate
            .as_ref()
            .expect("IdProof embeds its pieces"),
    )?;
    let saved: serde_json::Value = serde_json::from_reader(File::open(run.join("plan.json"))?)?;
    let key = saved["batches"][1]["piece"]["source"].as_str().unwrap();
    let stale = run.join(format!("certificates/{key}.bin"));
    let replacement = run.join("wrong-piece.bin");
    plan.pieces[&0]
        .certificate
        .as_ref()
        .expect("IdProof embeds its pieces")
        .write(File::create(&replacement)?, vlean_cert::Format::Bincode)?;
    fs::rename(replacement, &stale)?;
    let output = cli(bin, &args)?;
    fs::write(run.join("jobs.log"), &output)?;
    ensure!(
        output
            .lines()
            .filter_map(|s| serde_json::from_str::<serde_json::Value>(s).ok())
            .any(|x| x["stage"] == "certificate" && x["index"] == 1 && x["created"] == true),
        "damaged piece was not repaired"
    );
    let replaced = vlean_cert::Certificate::read(
        BufReader::new(File::open(stale)?),
        vlean_cert::Format::Bincode,
        1 << 24,
    )?;
    ensure!(
        vlean_refcheck::check(&replaced)?.exports == expected.exports,
        "stale piece survived resume"
    );
    let export = Export::read(BufReader::new(File::open(&input)?))?;
    let policy = UserPolicy {
        root: plan.manifest.after_root,
        theorem: name("idProof"),
        allowed_axioms: vec![],
        before: vec![],
    };
    let proof = fs::read(run.join("final.proof"))?;
    let open = opening(&plan.manifest, 0, 0)?;
    let publication = serde_json::from_reader(File::open(run.join("manifest.json"))?)?;
    let verifier = Verifier::local()?;
    verifier
        .verify_publication(&export, &policy, &open, &proof, &publication)?
        .require_unconditional()?;
    // The last two links extend the first two. Their unpruned root contains the
    // theorem. A closed proof of the mixed prefix discharges its assumptions.
    let end = plan.nodes[plan.prunes.keys().next().copied().unwrap()].children[0];
    let [left, right] = plan.nodes[end].children.as_slice() else {
        eyre::bail!("expected balanced split tree")
    };
    let prior = fs::read(run.join(format!("joins/{left}.proof")))?;
    let extension = fs::read(run.join(format!("joins/{right}.proof")))?;
    let mut mixed_policy = policy;
    mixed_policy.root = plan.nodes[*right].after;
    let mut mixed_open = open;
    let [vlean_plan::pieces::Item::Open { path, .. }] =
        plan.prunes.values().next().unwrap().items.as_slice()
    else {
        eyre::bail!("expected theorem leaf")
    };
    mixed_open.path = path.clone();
    verifier
        .verify(
            &export,
            &mixed_policy,
            &mixed_open,
            &extension,
            Some(&prior),
        )?
        .require_unconditional()?;
    // Authenticate the same mixed root and its complete physical leaf layout.
    // Give every judgment a real declaration's display name to test typed openings.
    let mixed_manifest = |count: usize| -> Result<vlean_plan::Manifest> {
        let mut m: Manifest = serde_json::from_value(serde_json::to_value(&plan.manifest)?)?;
        m.after_root = plan.batches[count - 1].after;
        m.batches = plan.batches[..count]
            .iter()
            .map(|b| {
                b.export_payloads
                    .iter()
                    .map(|p| vlean_plan::Entry {
                        name: "idProof".into(),
                        address: p[0],
                        info: p[1],
                        axioms: vec![],
                    })
                    .collect()
            })
            .collect();
        Ok(m)
    };
    let physical = mixed_manifest(plan.batches.len())?;
    mixed_policy.before =
        policy_prefix(&physical, h::largest_power_of_two_below(plan.batches.len()));
    assert_eq!(
        verifier
            .verify_allow_assumptions(&export, &mixed_policy, &mixed_open, &extension, None)
            .err()
            .unwrap()
            .to_string(),
        "before or after root"
    );
    mixed_policy.before.clear();
    let mixed_publication: vlean_verify::Publication =
        serde_json::from_value(serde_json::to_value(&physical)?)?;
    ensure!(
        physical.after_root == mixed_policy.root,
        "unexpected mixed endpoint"
    );
    assert!(mixed_publication
        .check_layout(&export, mixed_policy.root)
        .unwrap_err()
        .to_string()
        .contains("interface mismatch"));
    // Send corrupted and missing judgment openings to Link with the actual K proof.
    let (_, vk) = vlean_circuit::KernelCircuit::new().keygen(&Engine::new(
        openvm_stark_sdk::config::app_params_with_100_bits_security(24),
    ));
    let batch = plan.batches.last().unwrap();
    let all = batch
        .imports
        .iter()
        .map(|o| vlean_hash::from_u32s(o.core))
        .collect::<Vec<_>>();
    let imports = h::import_fold(&all)?;
    let cores = batch
        .export_payloads
        .iter()
        .map(|d| {
            h::core(
                &h::from_u32s(d[0]),
                &h::from_u32s(d[1]),
                &h::from_u32s(d[2]),
            )
        })
        .collect::<Vec<_>>();
    let key = h::to_u32s(&h::compress(&imports, &h::export_tree(&cores)))
        .map(|x| format!("{x:08x}"))
        .concat();
    let child = Proof::<SC>::decode_from_bytes_using_vk(
        &vk.inner,
        &fs::read(run.join(format!("kernel/{key}.proof")))?,
    )?;
    let link = vlean_prove::LinkProver::new(std::sync::Arc::new(vk))?;
    let convert = |path: &[vlean_plan::Step]| {
        path.iter()
            .map(|s| vlean_link::Level {
                sibling: h::from_u32s(s.sibling),
                current_on_right: s.current_on_right,
            })
            .collect::<Vec<_>>()
    };
    let anchor_path = convert(&batch.anchor_path);
    let mut paths = batch
        .imports
        .iter()
        .map(|i| convert(&i.path))
        .collect::<Vec<_>>();
    let payloads = batch
        .export_payloads
        .iter()
        .map(|p| p.map(h::from_u32s))
        .collect::<Vec<_>>();
    let check = |paths: &[Vec<vlean_link::Level>]| {
        let openings = paths
            .iter()
            .zip(&all)
            .map(|(path, &core)| vlean_prove::Opening {
                path: path.clone(),
                core,
            })
            .collect::<Vec<_>>();
        link.proving_ctx(
            &child,
            &vlean_prove::Boundary {
                before: h::from_u32s(batch.before),
                anchor: h::from_u32s(batch.anchor),
                anchor_path: &anchor_path,
                append: batch.append,
                imports: &openings,
                export_payloads: &payloads,
            },
        )
        .err()
    };
    assert!(check(&paths[..paths.len() - 1])
        .unwrap()
        .to_string()
        .contains("boundary mismatch"));
    let j = plan.pieces[&(plan.batches.len() - 1)]
        .imports
        .iter()
        .position(|o| matches!(o, vlean_plan::pieces::Occurrence::Judgment { .. }))
        .unwrap();
    let producer = plan
        .batches
        .iter()
        .position(|b| b.export_leaves.contains(&h::to_u32s(&h::leaf(&all[j]))))
        .unwrap();
    let correct = paths[j].clone();
    paths[j] = convert(&physical.batch_opening(producer, 0)?);
    assert!(check(&paths)
        .unwrap()
        .to_string()
        .contains("opening does not reach"));
    // Attempt to reuse the producer's own path just after its insertion. If it
    // was the last producer, take an earlier tree where the fact is absent.
    if producer + 1 < plan.batches.len() - 1 {
        paths[j] = convert(&mixed_manifest(producer + 1)?.batch_opening(producer, 0)?);
    } else {
        paths[j] = convert(&mixed_manifest(1)?.batch_opening(0, 0)?);
    }
    assert!(check(&paths)
        .unwrap()
        .to_string()
        .contains("opening does not reach"));
    paths[j] = correct;
    paths[j][0].sibling = h::empty();
    assert!(check(&paths)
        .unwrap()
        .to_string()
        .contains("opening does not reach"));
    println!(
        "split {} K proofs, {} recursive nodes, final root {:?}, verified from E; jobs {}",
        plan.pieces.len(),
        plan.nodes.len() - plan.pieces.len(),
        plan.manifest.after_root,
        run.display()
    );
    Ok(())
}

#[test]
#[cfg(debug_assertions)]
fn a_conditional_kernel_finishes_while_its_provider_is_recording() -> Result<()> {
    support::in_scratch(|scratch| check_conditional_kernel(scratch, false))
}

#[test]
#[cfg(debug_assertions)]
fn a_failed_conditional_kernel_releases_the_placed_batch() -> Result<()> {
    support::in_scratch(|scratch| check_conditional_kernel(scratch, true))
}

#[cfg(debug_assertions)]
fn check_conditional_kernel(scratch: PathBuf, fail: bool) -> Result<()> {
    use std::{
        io::{BufRead, Write},
        process::Stdio,
    };
    let export = scratch.join("conditional.ndjson");
    let base = include_str!("../../../tests/lean/PhaseA.ndjson");
    let mut fixture = File::create(&export)?;
    // Keep baseP and baseProof. Add declarations importing baseP until
    // the planner forms two ordinary multi-unit ranges.
    for line in base.lines().take(7) {
        writeln!(fixture, "{line}")?;
    }
    for i in 3..34 {
        writeln!(
            fixture,
            "{}",
            serde_json::json!({"in":i,"str":{"pre":0,"str":format!("testAxiom{i}")}})
        )?;
        writeln!(
            fixture,
            "{}",
            serde_json::json!({"axiom":{"isUnsafe":false,"levelParams":[],"name":i,"type":1}})
        )?;
    }
    drop(fixture);

    let run = scratch.join("run");
    let publication = scratch.join("result.vlean");
    let provider_gate = scratch.join("provider");
    let failure_gate = scratch.join("fail");
    let mut prove = Command::new("timeout");
    prove
        .args([
            "--kill-after=5s",
            "360",
            env!("CARGO_BIN_EXE_vlean"),
            "prove",
        ])
        .arg(&export)
        .args(["--rows", "225", "--memory-mib", "4096", "--work-dir"])
        .arg(&run)
        .arg("-o")
        .arg(&publication)
        .env("VLEAN_PLAN_TEST_WORKER_FAULT", "batch:0:gate")
        .env("VLEAN_PLAN_TEST_WORKER_GATE", &provider_gate)
        .env("VLEAN_MACHINE_MEMORY_MIB", "12288")
        // Leave CPU for the provider's kernel while the conditional
        // attempt is still running and publication keys are being built.
        .env("VLEAN_PLAN_WORKERS", "2")
        .env("VLEAN_JOBS", "3")
        .env_remove("VLEAN_CPU_SLOTS")
        .env("VLEAN_KERNEL_THREADS", "2")
        .env("VLEAN_RECURSION_THREADS", "2")
        .env("RAYON_NUM_THREADS", "8")
        .stdout(Stdio::null())
        .stderr(Stdio::piped());
    if fail {
        let shim = scratch.join("systemd-run");
        fs::write(
            &shim,
            r#"#!/bin/bash
if [[ ${@: -2:1} == conditional-kernel ]]; then
    for ((attempt=0; attempt<900; ++attempt)); do
        if [[ -f $VLEAN_TEST_FAIL_GATE ]]; then exit 73; fi
        sleep .1
    done
    exit 75
fi
PATH=${PATH#*:}
exec systemd-run "$@"
"#,
        )?;
        fs::set_permissions(shim, fs::Permissions::from_mode(0o700))?;
        let path = std::env::join_paths(
            std::iter::once(scratch.clone()).chain(
                std::env::var_os("PATH")
                    .iter()
                    .flat_map(std::env::split_paths),
            ),
        )?;
        prove
            .env("PATH", path)
            .env("VLEAN_TEST_FAIL_GATE", &failure_gate);
    }

    let mut child = prove.spawn()?;
    let mut log = String::new();
    let mut events = Vec::new();
    let mut early = None;
    let mut unpublished = false;
    for line in BufReader::new(child.stderr.take().unwrap()).lines() {
        let line = line?;
        log.push_str(&line);
        log.push('\n');
        let Ok(event) = serde_json::from_str::<serde_json::Value>(&line) else {
            continue;
        };
        let start = event["event"] == "job_start" && event["stage"] == "conditional-kernel";
        let checked = event["event"] == "conditional_kernel" && event["state"] == "verified";
        if early.is_none() && (if fail { start } else { checked }) {
            early = event[if fail { "index" } else { "ticket" }]
                .as_u64()
                .map(|ticket| (ticket, events.len()));
            unpublished = !publication.exists() && !run.join("plan.json").exists();
            // The first recorder is held until the conditional attempt
            // reaches the milestone this test needs.
            fs::write(&provider_gate, b"release")?;
        }
        if fail && event["event"] == "conditional_kernel" && event["state"] == "bound" {
            fs::write(&failure_gate, b"fail after placement")?;
        }
        events.push(event);
    }
    let status = child.wait()?;
    ensure!(status.success(), "{log}");
    let (ticket, early) = early.ok_or_else(|| eyre::eyre!("no pre-placement kernel: {log}"))?;
    assert!(unpublished, "{log}");
    let (resolved, event) = events
        .iter()
        .enumerate()
        .find(|(_, event)| {
            event["event"] == "conditional_kernel"
                && event["state"] == if fail { "fallback" } else { "adopted" }
                && event["ticket"] == ticket
        })
        .ok_or_else(|| eyre::eyre!("conditional kernel did not resolve: {log}"))?;
    let batch = &event["batch"];
    let placement = events
        .iter()
        .position(|event| event["event"] == "plan_batch" && event["index"] == *batch)
        .unwrap();
    assert!(early < placement && placement < resolved, "{log}");
    let regular = events.iter().position(|event| {
        event["event"] == "job_start" && event["stage"] == "kernel" && event["index"] == *batch
    });
    if fail {
        assert!(failure_gate.is_file(), "{log}");
        assert!(regular.is_some_and(|start| start > resolved), "{log}");
    } else {
        assert!(regular.is_none(), "{log}");
    }
    assert!(
        events[resolved + 1..].iter().any(|event| {
            event["event"] == "job_start" && event["stage"] == "link" && event["index"] == *batch
        }),
        "{log}"
    );
    assert!(fs::read_dir(run.join("conditional-kernels"))?
        .next()
        .is_none());
    let doc = vlean_verify::wire::Document::load(&publication)?;
    Verifier::local()?.authenticate(&doc)?;
    Ok(())
}
