use eyre::{ensure, eyre, Result};
use std::{
    fs::File,
    path::{Path, PathBuf},
};
use vlean_plan::{Budget, Manifest, Mode, WorkerLimit};

const PLANNER_STACK: usize = 128 << 20;

fn arg(args: &mut impl Iterator<Item = String>, what: &str) -> Result<String> {
    args.next().ok_or_else(|| eyre!("missing {what}"))
}
fn run(workers: Option<WorkerLimit>) -> Result<()> {
    let mut args = std::env::args().skip(1);
    let action = arg(&mut args, "command (plan, run, worker, opening)")?;
    match action.as_str() {
        "cut-floor" => {
            let f = File::open(arg(&mut args, "certificate")?)?;
            ensure!(args.next().is_none(), "unexpected argument");
            let n = f.metadata()?.len();
            let c = vlean_cert::Certificate::read(
                std::io::BufReader::new(f),
                vlean_cert::Format::Bincode,
                n,
            )?;
            println!(
                "{}",
                vlean_plan::cut::mandatory_cost(&c, &vlean_plan::cut::KernelCosts::new())?
            );
        }
        "cut-recorded" => {
            let cert = PathBuf::from(arg(&mut args, "certificate")?);
            let rows = arg(&mut args, "piece rows")?.parse()?;
            let memory_mib = arg(&mut args, "worker MiB")?.parse()?;
            let input = args.next();
            if let Some(input) = input {
                let index = arg(&mut args, "unit index")?.parse()?;
                let run = PathBuf::from(arg(&mut args, "run directory")?);
                ensure!(args.next().is_none(), "unexpected argument");
                vlean_plan::recorded::plan(
                    &cert,
                    Budget { rows, memory_mib },
                    Some((Path::new(&input), index, &run)),
                )?;
            } else {
                vlean_plan::recorded::plan(&cert, Budget { rows, memory_mib }, None)?;
            }
        }
        "plan" | "estimate" => {
            let input = arg(&mut args, "export")?;
            let run = PathBuf::from(arg(&mut args, "run directory")?);
            let mut mode = None;
            let mut rows = None;
            let mut memory = None;
            let mut base = None;
            let mut replay = false;
            let mut report_path = None;
            let mut selection = vlean_plan::Selection::default();
            let mut paths = vec![];
            let mut failed = vec![];
            while let Some(key) = args.next() {
                match key.as_str() {
                    "--strict" => {
                        ensure!(mode.replace(Mode::Strict).is_none(), "select one mode");
                    }
                    "--assume" => {
                        ensure!(mode.replace(Mode::Assume).is_none(), "select one mode");
                    }
                    "--replay" if action == "estimate" => replay = true,
                    "--report" if action == "plan" => {
                        report_path = Some(arg(&mut args, "measurement report")?)
                    }
                    "--name" => {
                        selection.names.insert(arg(&mut args, "declaration")?);
                    }
                    "--first" => selection.first = Some(arg(&mut args, "unit count")?.parse()?),
                    "--failed-unit" => failed.push(arg(&mut args, "unit")?),
                    "--rows" => rows = Some(arg(&mut args, "rows")?.parse()?),
                    "--chunk-rows" => {
                        selection.chunk_rows =
                            Some(arg(&mut args, "singleton rows per packing chunk")?.parse()?)
                    }
                    "--memory-mib" => memory = Some(arg(&mut args, "memory")?.parse()?),
                    "--base" => {
                        base = Some(serde_json::from_reader::<_, Manifest>(File::open(arg(
                            &mut args,
                            "base manifest",
                        )?)?)?)
                    }
                    "--prune-rows" => {
                        selection.prune_rows =
                            Some(arg(&mut args, "prune table row limit")?.parse()?)
                    }
                    "--record-rows" => {
                        selection.record_rows = Some(arg(&mut args, "recorder row limit")?.parse()?)
                    }
                    "--coverage" => paths.push(PathBuf::from(arg(&mut args, "coverage records")?)),
                    _ => eyre::bail!("unknown argument {key}"),
                }
            }
            ensure!(!paths.is_empty(), "missing coverage records");
            let budget = Budget {
                rows: rows.unwrap_or(250_000),
                memory_mib: memory.unwrap_or(10240),
            };
            let mut records = vlean_plan::records(&paths)?;
            for unit in failed {
                records.fail(&unit)?;
            }
            let mode = mode.ok_or_else(|| eyre!("select --strict or --assume"))?;
            if action == "estimate" {
                let stats = if replay {
                    let plan = vlean_plan::plan_selected(
                        Path::new(&input),
                        &records,
                        budget,
                        mode,
                        base.as_ref(),
                        &selection,
                    )?;
                    let mut estimate = vlean_plan::estimate_plan(&plan)?;
                    estimate["estimates"]["batch_work"] = "measured packed replay".into();
                    estimate["estimates"]["batch_rows"] =
                        serde_json::json!(plan.batches.iter().map(|b| b.rows).collect::<Vec<_>>());
                    estimate["estimates"]["batch_memory_mib"] = serde_json::json!(plan
                        .batches
                        .iter()
                        .map(|b| b.estimate_mib)
                        .collect::<Vec<_>>());
                    estimate["estimates"]["batch_indices"] = serde_json::json!(plan
                        .batches
                        .iter()
                        .map(|b| &b.indices)
                        .collect::<Vec<_>>());
                    estimate
                } else {
                    vlean_plan::estimate(
                        Path::new(&input),
                        &records,
                        budget,
                        mode,
                        base.as_ref(),
                        &selection,
                    )?
                };
                std::fs::create_dir_all(&run)?;
                serde_json::to_writer_pretty(File::create(run.join("estimate.json"))?, &stats)?;
                println!("{stats}");
                return Ok(());
            }
            // With workers, the original CLI thread has not started background work.
            let (plan, timings) = unsafe {
                vlean_plan::plan_selected_in(
                    Path::new(&input),
                    &run,
                    &records,
                    budget,
                    mode,
                    base.as_ref(),
                    &selection,
                    workers,
                )
            }?;
            let queue = &timings.singleton_queue;
            let cuts = &timings.cut_queue;
            eprintln!(
                "{}",
                serde_json::json!({
                    "event": "plan_timing",
                    "seconds": {
                        "export_load": timings.export_load.as_secs_f64(),
                        "singleton_recording": timings.singleton_recording.as_secs_f64(),
                        "singleton_worker_startup": timings.singleton_worker_startup.as_secs_f64(),
                        "cost_model_setup": timings.cost_model_setup.as_secs_f64(),
                        "packing": timings.packing.as_secs_f64(),
                        "oversized_cuts": timings.oversized_cuts.as_secs_f64(),
                        "assembly": timings.assembly.as_secs_f64(),
                    },
                    "ordinary_certificates": timings.certificates.map(|certificates| serde_json::json!({
                        "kept": certificates.kept,
                        "missing": certificates.missing,
                        "bytes": certificates.bytes,
                        "writing_seconds": certificates.writing.as_secs_f64(),
                    })),
                    "worker_seconds": {
                        "singleton_recording": queue.usage.cpu.as_secs_f64(),
                        "oversized_cuts": cuts.usage.cpu.as_secs_f64(),
                    },
                    "worker_elapsed_seconds": {
                        "singleton_recording": timings.singleton_worker_recording.as_secs_f64(),
                        "oversized_cuts": cuts.recording.as_secs_f64(),
                    },
                    "packing_chunks": {
                        "workers": timings.packing_workers,
                        "coordinator_retries": timings.packing_coordinator_retries,
                        "ordered_replay_seconds": timings.ordered_replay.as_secs_f64(),
                        "chunks": timings.packing_chunks.iter().map(|chunk| serde_json::json!({
                            "units": chunk.units,
                            "singleton_rows": chunk.singleton_rows,
                            "pre_replay_batches": chunk.batches,
                            "seconds": chunk.elapsed.as_secs_f64(),
                        })).collect::<Vec<_>>(),
                        "replay_rerecordings": timings.replay_rerecordings,
                        "singleton_rerecordings": timings.singleton_rerecordings,
                        "singleton_rerecording_seconds": timings.singleton_rerecording.as_secs_f64(),
                    },
                    "singleton_certificates": {
                        "coordinator_recordings": timings.singleton_rerecordings,
                        "coordinator_seconds": timings.singleton_rerecording.as_secs_f64(),
                        "worker_recordings": timings.singleton_worker_rerecordings,
                        "worker_cpu_seconds": timings.singleton_worker_rerecording_cpu.as_secs_f64(),
                        "wall_seconds": timings.singleton_certificate_wall.as_secs_f64(),
                    },
                    "oversized_cut_queue": {
                        "dispatched": cuts.dispatched,
                        "distant_dispatched": cuts.distant_dispatched,
                        "used": cuts.used,
                        "discarded": cuts.discarded,
                        "discarded_faults": cuts.discarded_faults,
                        "cancelled": cuts.cancelled,
                        "max_in_flight": cuts.max_in_flight,
                        "serial_retries": cuts.serial_retries,
                        "busy_seconds": cuts.busy.as_secs_f64(),
                        "cuts": cuts.cuts.iter().map(|cut| serde_json::json!({
                            "unit": cut.unit,
                            "seconds": cut.elapsed.as_secs_f64(),
                            "worker": cut.worker,
                            "terminal_used": cut.used,
                        })).collect::<Vec<_>>(),
                    },
                    "singleton_queue": {
                        "workers": queue.workers,
                        "dispatched": queue.dispatched,
                        "collected": queue.collected,
                        "used": queue.used,
                        "discarded": queue.discarded,
                        "discarded_faults": queue.discarded_faults,
                        "cancelled": queue.cancelled,
                        "max_in_flight": queue.max_in_flight,
                        "coordinator_recordings": queue.coordinator_recordings,
                        "serial_retries": queue.serial_retries,
                        "busy_seconds": queue.busy.as_secs_f64(),
                        "wall_seconds": queue.wall.as_secs_f64(),
                        "lookahead_idle_seconds": queue.lookahead_idle.as_secs_f64(),
                        "prefix_seconds": queue.prefix_time.as_secs_f64(),
                        "minor_faults": queue.usage.minor_faults,
                        "major_faults": queue.usage.major_faults,
                    },
                })
            );
            if let Some(path) = report_path {
                // Omit the piece certificate bodies so a measurement driver
                // can inspect large plans without decoding the stores again.
                let pieces = plan
                    .pieces
                    .iter()
                    .map(|(i, p)| {
                        (
                            i,
                            serde_json::json!({
                                "cost":p.cost,"imports":p.imports
                            }),
                        )
                    })
                    .collect::<std::collections::BTreeMap<_, _>>();
                let excluded = plan
                    .excluded
                    .iter()
                    .filter(|e| selection.names.contains(&e.name))
                    .collect::<Vec<_>>();
                serde_json::to_writer(
                    File::create(path)?,
                    &serde_json::json!({
                        "pieces":pieces,"prunes":plan.prunes,"excluded":excluded
                    }),
                )?;
            }
            println!("{}", plan.statistics()?);
        }
        "run" | "worker" => {
            let input = PathBuf::from(arg(&mut args, "export")?);
            let run = PathBuf::from(arg(&mut args, "run directory")?);
            if action == "run" {
                // Workers run in Linux systemd scopes. Keep executing the same inode
                // even if the installed binary is replaced while a run is active.
                let executable = PathBuf::from(format!("/proc/{}/exe", std::process::id()));
                vlean_plan::pipeline::execute(&executable, &input, &run)?
            } else {
                let stage = arg(&mut args, "stage")?;
                let i = arg(&mut args, "index")?.parse()?;
                vlean_plan::pipeline::timed_worker(&input, &run, &stage, i)?
            }
        }
        "replace" | "embed" | "rearrange" | "lift" => {
            use vlean_plan::publication::{compose, Operation};
            let out = PathBuf::from(arg(&mut args, "output directory")?);
            let left = PathBuf::from(arg(&mut args, "publication")?);
            match action.as_str() {
                "replace" | "embed" => {
                    let right = PathBuf::from(arg(&mut args, "replacement publication")?);
                    let path = arg(&mut args, "root-down path")?;
                    ensure!(args.next().is_none(), "unexpected argument");
                    let op = if action == "embed" {
                        Operation::Embed(&right, &path)
                    } else {
                        Operation::Replace(&right, &path)
                    };
                    compose(&left, &out, op)?;
                }
                "rearrange" => compose(&left, &out, Operation::Rearrange(args.collect()))?,
                _ => {
                    ensure!(args.next().is_none(), "unexpected argument");
                    compose(&left, &out, Operation::Lift)?;
                }
            }
        }
        "manifest-cores" => {
            let m: Manifest = serde_json::from_reader(File::open(arg(&mut args, "manifest")?)?)?;
            ensure!(args.next().is_none(), "unexpected argument");
            let entries = m
                .batches
                .iter()
                .flatten()
                .map(|entry| Ok((entry.address, vlean_hash::to_u32s(&entry.core()?))))
                .collect::<Result<Vec<_>>>()?;
            serde_json::to_writer(std::io::stdout().lock(), &entries)?;
        }
        "opening" => {
            let m: Manifest = serde_json::from_reader(File::open(arg(&mut args, "manifest")?)?)?;
            let position = arg(&mut args, "batch index or base")?;
            let index: usize = arg(&mut args, "entry")?.parse()?;
            let (e, path) = if position == "leaf" {
                m.leaf_opening(index)?
            } else if position == "base" {
                m.base_entry_opening(index)?
            } else {
                let batch = position.parse::<usize>()?;
                let entry = m
                    .batches
                    .get(batch)
                    .and_then(|b| b.get(index))
                    .ok_or_else(|| eyre!("entry position"))?;
                (entry.clone(), m.batch_opening(batch, index)?)
            };
            let w = vlean_verify::Opening {
                address: e.address,
                axioms: e.axioms.clone(),
                axiom_set: vlean_hash::to_u32s(&vlean_hash::axiom_set(
                    &e.axioms
                        .iter()
                        .copied()
                        .map(vlean_hash::from_u32s)
                        .collect::<Vec<_>>(),
                )?),
                path,
            };
            println!("{}", serde_json::to_string(&w)?);
        }
        _ => eyre::bail!("unknown command {action}"),
    }
    Ok(())
}
// A parallel run keeps the original OS thread as the fork supervisor.
fn supervisor_stack_is_usable() -> bool {
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    (unsafe { libc::getrlimit(libc::RLIMIT_STACK, &mut limit) }) == 0 && limit.rlim_cur >= 1 << 20
}

fn main() -> Result<()> {
    if std::env::args_os().nth(1).as_deref() == Some(std::ffi::OsStr::new("plan")) {
        let workers = match std::env::var("VLEAN_PLAN_WORKERS") {
            Ok(value) => WorkerLimit {
                requested: value
                    .parse::<std::num::NonZeroUsize>()
                    .map_err(|_| eyre!("VLEAN_PLAN_WORKERS must be a positive integer"))?
                    .get(),
            },
            Err(std::env::VarError::NotPresent) => WorkerLimit {
                requested: std::thread::available_parallelism().map_or(1, |count| count.get()),
            },
            Err(_) => return Err(eyre!("VLEAN_PLAN_WORKERS must be a positive integer")),
        };
        if workers.requested > 1 {
            if supervisor_stack_is_usable() {
                return std::panic::catch_unwind(|| run(Some(workers)))
                    .map_err(|_| eyre!("planner thread failed"))?;
            }
            workers.report(1, "insufficient main-thread stack for the fork supervisor");
        }
    }
    std::thread::Builder::new()
        .stack_size(PLANNER_STACK)
        .spawn(|| run(None))?
        .join()
        .map_err(|_| eyre!("planner thread failed"))?
}
