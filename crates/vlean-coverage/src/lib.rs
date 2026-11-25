//! Linux copy-on-write worker server for scripts/coverage.py. The parent loads the
//! two export readers once. Only single-threaded processes fork. Each child receives
//! increasing unit indices and owns its scratch arena and optional AIR debugger.
mod air;
use eyre::{ensure, Result};
use serde_json::{json, Value};
use std::{
    collections::{HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader, BufWriter, Write},
    os::unix::{
        net::{UnixListener, UnixStream},
        process::CommandExt,
    },
    path::Path,
};
use vlean_hash as hash;
use vlean_trace::{
    certificate::{emit_unit, Boundary},
    env::{self, ConstInfo, ConstKind, Declaration, Env},
    fragment::{observed_gaps, observed_kernel_steps},
    inductive,
    tc::{Options, TypeChecker},
};

fn members(d: &Declaration) -> Vec<&ConstInfo> {
    match d {
        Declaration::Simple(c) => vec![c],
        Declaration::Inductive { types, ctors, recs } => {
            types.iter().chain(ctors).chain(recs).collect()
        }
    }
}

fn native(env: &mut Env, d: &Declaration, unfold_theorems: bool) -> vlean_trace::tc::R<()> {
    let cp = env.store.checkpoint();
    let opts = Options { unfold_theorems };
    let result = match d {
        Declaration::Simple(c) => TypeChecker::new(env, opts).check_simple(c),
        Declaration::Inductive { types, ctors, recs } => {
            inductive::add_inductive(env, opts, types.clone(), ctors.clone(), recs.clone())
                .map(|_| ())
        }
    };
    if matches!(d, Declaration::Inductive { .. }) {
        for c in members(d) {
            env.consts.remove(&c.name);
        }
    }
    env.store.rollback(cp);
    result
}

fn failure(class: &str, sub: &str, reason: impl ToString) -> Value {
    json!({"class":class,"sub_class":sub,"reason":reason.to_string()})
}

fn panic_reason(payload: &(dyn std::any::Any + Send)) -> &str {
    payload
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("panic without a string payload")
}

fn check_reference(cert: &vlean_cert::Certificate) -> Result<vlean_refcheck::CheckedBatch, Value> {
    match std::panic::catch_unwind(|| vlean_refcheck::check(cert)) {
        Ok(Ok(batch)) => Ok(batch),
        Ok(Err(error)) => Err(failure("replay-reject", "reference-check", error)),
        Err(payload) => Err(failure(
            "replay-reject",
            "reference-panic",
            panic_reason(&*payload),
        )),
    }
}

struct MeasureOptions<'a> {
    max_rows: usize,
    keep: Option<&'a Path>,
    air: bool,
    native_only: bool,
}
struct Scan {
    env: Env,
    decls: Vec<Declaration>,
    boundary: Boundary,
    expected: HashMap<u32, hash::Digest>,
    fields: HashMap<u32, vlean_refcheck::Core>,
    cores: HashSet<[[u32; 8]; 3]>,
    #[cfg(feature = "census-metrics")]
    core_units: HashMap<[u32; 8], usize>,
}

impl Scan {
    fn load(input: &Path, manifest: &Path) -> Result<Self> {
        let reader = || File::open(input).map(|f| BufReader::with_capacity(1 << 20, f));
        let mut source = vlean_import::Import::new();
        source.read(reader()?)?;
        let expected = (0..source.decls.len())
            .map(|i| (source.decls[i].name, source.core(i as u32)))
            .collect::<HashMap<_, _>>();
        let fields: HashMap<_, _> = (0..source.decls.len())
            .map(|i| {
                let decl = &source.decls[i];
                let (name, address, info, ax) = (decl.name, decl.address, decl.info, decl.axioms);
                let axioms = source.axiom_set_digest(ax);
                (
                    name,
                    vlean_refcheck::Core {
                        address: hash::to_u32s(&address),
                        info: hash::to_u32s(&info),
                        axioms: hash::to_u32s(&axioms),
                    },
                )
            })
            .collect();
        let cores = fields
            .values()
            .map(|c| [c.address, c.info, c.axioms])
            .collect();
        // Only the frozen declaration metadata is needed by Boundary::from_export.
        let mut metadata = vlean_import::Import::new();
        metadata.names = std::mem::take(&mut source.names);
        metadata.decls = std::mem::take(&mut source.decls);
        metadata.axiom_sets = std::mem::take(&mut source.axiom_sets);
        metadata.blocks = std::mem::take(&mut source.blocks);
        drop(source);
        let mut source = metadata;
        let (mut env, mut decls) = env::load(reader()?).map_err(eyre::Report::msg)?;
        env.store.separate_input_index();
        decls.retain(|d| members(d).iter().all(|c| expected.contains_key(&c.name)));
        let boundary = Boundary::from_export(&env, &decls, &mut source)?;
        #[cfg(feature = "census-metrics")]
        let mut core_units = HashMap::new();
        let mut seen = HashSet::new();
        let mut out = BufWriter::new(File::create(manifest)?);
        for (i, d) in decls.iter().enumerate() {
            let cs = members(d);
            let kind = match cs[0].kind {
                ConstKind::Axiom => "axiom",
                ConstKind::Def { .. } => "definition",
                ConstKind::Thm { .. } => "theorem",
                ConstKind::Quot(_) => "quotient",
                ConstKind::Opaque { .. } => "opaque",
                _ => "inductive-block",
            };
            for c in &cs {
                ensure!(
                    expected.contains_key(&c.name) && seen.insert(c.name),
                    "mismatched importer member"
                );
            }
            #[cfg(feature = "census-metrics")]
            for c in &cs {
                core_units
                    .entry(hash::to_u32s(&expected[&c.name]))
                    .or_insert(i);
            }
            let names: Vec<_> = cs.iter().map(|c| env.name_string(c.name)).collect();
            writeln!(
                out,
                "{}",
                json!({"index":i,"name":names[0],"kind":kind,"members":names})
            )?;
        }
        ensure!(
            seen.len() == expected.len(),
            "importer declarations missing from port"
        );
        out.flush()?;
        Ok(Self {
            env,
            decls,
            boundary,
            expected,
            fields,
            cores,
            #[cfg(feature = "census-metrics")]
            core_units,
        })
    }

    fn worker(
        &mut self,
        mut sock: UnixStream,
        max_rows: usize,
        keep: Option<&Path>,
        air: bool,
        native_only: bool,
    ) -> Result<()> {
        writeln!(sock, "{}", std::process::id())?;
        let requests = BufReader::new(sock.try_clone()?)
            .lines()
            .map(|l| Ok(l?.parse()?));
        self.measure(
            &mut 0,
            requests,
            &mut sock,
            MeasureOptions {
                max_rows,
                keep,
                air,
                native_only,
            },
        )
    }

    fn measure(
        &mut self,
        next: &mut usize,
        requests: impl Iterator<Item = Result<usize>>,
        mut sock: impl Write,
        options: MeasureOptions<'_>,
    ) -> Result<()> {
        let MeasureOptions {
            max_rows,
            keep,
            air,
            native_only,
        } = options;
        let mut debugger = None;
        for i in requests {
            let i = i?;
            ensure!(
                *next <= i && i < self.decls.len(),
                "worker index out of order"
            );
            writeln!(sock, "{}", json!({"phase":"prefix"}))?;
            for d in &self.decls[*next..i] {
                for c in members(d) {
                    self.env.add(c.clone());
                }
            }
            let d = &self.decls[i];
            *next = i + 1;
            writeln!(sock, "{}", json!({"phase":"native"}))?;
            #[cfg(feature = "recorder-metrics")]
            vlean_trace::emission::metrics::reset();
            let check = || native(&mut self.env, d, false);
            let observe = || {
                if native_only {
                    observed_kernel_steps(check)
                } else {
                    observed_gaps(check)
                }
            };
            #[cfg(feature = "census-metrics")]
            let ((accepted, steps), counts) = vlean_trace::tc::census::count(observe);
            #[cfg(not(feature = "census-metrics"))]
            let (accepted, steps) = observe();
            let checked = json!({"phase":"native-checked", "steps":steps});
            #[cfg(feature = "census-metrics")]
            let checked = {
                let mut checked = checked;
                checked["port_counts"] = json!(counts);
                checked
            };
            #[cfg(feature = "recorder-metrics")]
            let checked = {
                let mut checked = checked;
                let metrics = vlean_trace::emission::metrics::snapshot();
                checked["native_events"] = metrics.native_events.into();
                checked["cache_hits"] = json!(metrics.cache_hits);
                checked
            };
            writeln!(sock, "{checked}")?;
            let result = if let Err(e) = accepted {
                if native(&mut self.env, d, true).is_ok() {
                    failure("uncovered", "theorem-unfolding", e)
                } else {
                    failure("kernel-reject", "native-rejection", e)
                }
            } else if native_only {
                json!({"class":"native-ok", "sub_class":"opaque-accepted"})
            } else {
                writeln!(sock, "{}", json!({"phase":"emit","steps":steps}))?;
                let start = std::time::Instant::now();
                let emission = emit_unit(&mut self.env, &mut self.boundary, d, max_rows);
                let emit_seconds = start.elapsed().as_secs_f64();
                #[cfg(feature = "recorder-metrics")]
                writeln!(
                    sock,
                    "{}",
                    json!({"phase":"emit","metrics":vlean_trace::emission::metrics::snapshot()})
                )?;
                let mut result = match emission {
                    Err((e, hit)) => {
                        if hit {
                            json!({"class":"resource-limit","sub_class":"live-rows","reason":max_rows})
                        } else {
                            let cause = e.refusal();
                            failure(
                                if cause.uncovered() {
                                    "uncovered"
                                } else {
                                    "recorder-defect"
                                },
                                cause.label(),
                                e,
                            )
                        }
                    }
                    Ok(cert) => {
                        let stores = json!({"expressions":cert.stores.expressions.rows.len(),"levels":cert.stores.levels.rows.len(),"expression_arrays":cert.stores.expression_arrays.rows.len(),"level_arrays":cert.stores.level_arrays.rows.len(),"axiom_sets":cert.stores.axiom_sets.len(),"slots":cert.slots.rows.len()});
                        writeln!(
                            sock,
                            "{}",
                            json!({"phase":"replay","emit_seconds":emit_seconds,"rule_rows":cert.rules.len(),"store_rows":stores})
                        )?;
                        let checked = check_reference(&cert);
                        let expected = members(d)
                            .iter()
                            .map(|c| self.expected[&c.name])
                            .collect::<Vec<_>>();
                        let mut result = match checked {
                            Err(rejection) => rejection,
                            Ok(batch)
                                if batch.export_root
                                    != hash::to_u32s(&hash::export_tree(&expected))
                                    || batch
                                        .exports
                                        .iter()
                                        .ne(members(d).iter().map(|c| &self.fields[&c.name]))
                                    || batch.imports.iter().any(|c| {
                                        !self.cores.contains(&[c.address, c.info, c.axioms])
                                    }) =>
                            {
                                failure(
                                    "replay-reject",
                                    "importer-commitment",
                                    "public boundary differs from importer",
                                )
                            }
                            Ok(batch) if air => {
                                writeln!(sock, "{}", json!({"phase":"air"}))?;
                                match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                                    debugger
                                        .get_or_insert_with(air::Debugger::new)
                                        .check(&cert, &batch)
                                })) {
                                    Ok(Ok(())) => {
                                        json!({"class":"ok","sub_class":"ok","export_root":batch.export_root})
                                    }
                                    Ok(Err(e)) => failure("air-reject", "trace-generation", e),
                                    Err(p) => failure("air-reject", "debugger", panic_reason(&*p)),
                                }
                            }
                            Ok(batch) => {
                                #[cfg(feature = "census-metrics")]
                                let deps = batch
                                    .imports
                                    .iter()
                                    .map(|c| {
                                        let core = hash::core(
                                            &hash::from_u32s(c.address),
                                            &hash::from_u32s(c.info),
                                            &hash::from_u32s(c.axioms),
                                        );
                                        self.core_units[&hash::to_u32s(&core)]
                                    })
                                    .collect::<std::collections::BTreeSet<_>>();
                                #[cfg(feature = "census-metrics")]
                                writeln!(
                                    sock,
                                    "{}",
                                    json!({"phase":"replay", "replayed_dependencies":deps})
                                )?;
                                json!({"class":"ok","sub_class":"ok","export_root":batch.export_root})
                            }
                        };
                        if let Some(dir) = keep {
                            let pending = dir.join(format!(".{i}.partial"));
                            let mut writer = BufWriter::new(File::create(&pending)?);
                            #[cfg(feature = "census-metrics")]
                            let filename = if std::env::var_os("VLEAN_CENSUS_COMPRESS").is_some() {
                                let mut encoder = zstd::Encoder::new(&mut writer, 1)?;
                                {
                                    let mut buffered = BufWriter::new(&mut encoder);
                                    cert.write(&mut buffered, vlean_cert::Format::Bincode)?;
                                    buffered.flush()?;
                                }
                                encoder.finish()?;
                                format!("{i}.bin.zst")
                            } else {
                                cert.write(&mut writer, vlean_cert::Format::Bincode)?;
                                format!("{i}.bin")
                            };
                            #[cfg(not(feature = "census-metrics"))]
                            let filename = {
                                cert.write(&mut writer, vlean_cert::Format::Bincode)?;
                                format!("{i}.bin")
                            };
                            writer.flush()?;
                            std::fs::rename(pending, dir.join(filename))?;
                        }
                        result["store_rows"] = stores;
                        result["rule_rows"] = cert.rules.len().into();
                        #[cfg(feature = "census-metrics")]
                        {
                            let mut counts = std::collections::BTreeMap::new();
                            for row in &cert.rules {
                                *counts.entry(&row.rule).or_insert(0usize) += 1;
                            }
                            result["rule_counts"] = json!(counts);
                        }
                        result
                    }
                };
                result["emit_seconds"] = emit_seconds.into();
                result
            };
            for c in members(d) {
                self.env.add(c.clone());
            }
            writeln!(sock, "{result}")?;
        }
        Ok(())
    }
}

/// Measure and replay admission units sequentially in the caller's bounded worker.
pub fn record(
    input: &Path,
    manifest: &Path,
    output: &Path,
    limit: usize,
    present: &HashSet<[u32; 8]>,
) -> Result<()> {
    let mut scan = Scan::load(input, manifest)?;
    let mut out = BufWriter::new(File::create(output)?);
    let mut next = 0;
    for line in BufReader::new(File::open(manifest)?).lines() {
        let mut unit: Value = serde_json::from_str(&line?)?;
        let i = unit["index"].as_u64().unwrap() as usize;
        if members(&scan.decls[i])
            .iter()
            .all(|c| present.contains(&hash::to_u32s(&scan.expected[&c.name])))
        {
            unit["class"] = "initial".into();
            writeln!(out, "{unit}")?;
            continue;
        }
        // Reuse the recorder and its frozen export prefix, retaining only the final observation.
        let mut events = Vec::new();
        scan.measure(
            &mut next,
            std::iter::once(Ok(i)),
            &mut events,
            MeasureOptions {
                max_rows: limit,
                keep: None,
                air: false,
                native_only: false,
            },
        )?;
        let last = events
            .lines()
            .last()
            .transpose()?
            .ok_or_else(|| eyre::eyre!("missing recording result"))?;
        let result: Value = serde_json::from_str(&last)?;
        ensure!(
            result["class"] != "recorder-defect"
                && result["sub_class"] != "importer-commitment"
                && result["sub_class"] != "reference-panic",
            "recording {} in {input:?} failed: {result}",
            unit["name"]
        );
        unit.as_object_mut()
            .unwrap()
            .extend(result.as_object().unwrap().clone());
        unit.as_object_mut().unwrap().remove("emit_seconds");
        if unit["class"] != "ok" {
            unit["class"] = format!(
                "{}: {}: {}",
                unit["class"].as_str().unwrap(),
                unit["sub_class"].as_str().unwrap_or("unknown"),
                unit["reason"]
                    .as_str()
                    .map(str::to_owned)
                    .unwrap_or_else(|| unit["reason"].to_string())
            )
            .into();
        }
        writeln!(out, "{unit}")?;
    }
    out.flush()?;
    Ok(())
}

// Fork clears the Linux parent-death signal. Install it at both edges of the
// supervisor/loader/worker tree, then close the race with an already-dead parent.
fn stop_with_parent(parent: libc::pid_t) -> Result<()> {
    if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } == -1 {
        return Err(std::io::Error::last_os_error().into());
    }
    ensure!(
        unsafe { libc::getppid() } == parent,
        "coverage parent exited"
    );
    Ok(())
}

pub fn legacy_main() -> Result<()> {
    if std::env::args().nth(1).as_deref() == Some("--census-metrics") {
        ensure!(
            cfg!(feature = "census-metrics"),
            "rebuild with --features census-metrics"
        );
        println!("census-metrics");
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("--count-simple") {
        let args: Vec<_> = std::env::args().skip(2).collect();
        let [input, index, manifest] = args.as_slice() else {
            eyre::bail!("--count-simple EXPORT UNIT MANIFEST")
        };
        let i: usize = index.parse()?;
        let mut scan = Scan::load(Path::new(input), Path::new(manifest))?;
        let Some(Declaration::Simple(c)) = scan.decls.get(i) else {
            eyre::bail!("counting requires one simple admission")
        };
        for d in &scan.decls[..i] {
            for c in members(d) {
                scan.env.add(c.clone());
            }
        }
        let counts = vlean_trace::certificate::count_simple(scan.env, &scan.boundary, c.clone())?;
        println!(
            "{}",
            json!({"index":i,"rule_rows":counts.rule_counts.values().sum::<usize>(),"rule_counts":counts.rule_counts,"peak_live_emission_rows":counts.peak_live_emission_rows})
        );
        return Ok(());
    }
    let mut args = std::env::args().skip(1);
    if std::env::args().nth(1).as_deref() != Some("--worker") {
        let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/coverage.py");
        return Err(std::process::Command::new("python3")
            .arg(script)
            .args(args)
            .env("VLEAN_COVERAGE_BINARY", std::env::current_exe()?)
            .exec()
            .into());
    }
    args.next();
    let args = args.collect::<Vec<_>>();
    let [input, socket, manifest, rows, keep, air] = args.as_slice() else {
        eyre::bail!("invoke via scripts/coverage.py INPUT OUTPUT")
    };
    stop_with_parent(std::env::var("VLEAN_COVERAGE_PARENT")?.parse()?)?;
    let loader = unsafe { libc::getpid() };
    let rows = rows.parse()?;
    let mut scan = Scan::load(Path::new(input), Path::new(manifest))?;
    let listener = UnixListener::bind(socket)?;
    ensure!(
        std::fs::read_dir("/proc/self/task")?.count() == 1,
        "fork requires a single-threaded loader"
    );
    // No background threads or inherited userspace locks. Auto-reap worker processes.
    unsafe {
        libc::signal(libc::SIGCHLD, libc::SIG_IGN);
    }
    println!("ready");
    for sock in listener.incoming() {
        let sock = sock?;
        let pid = unsafe { libc::fork() };
        ensure!(pid >= 0, "fork failed: {}", std::io::Error::last_os_error());
        if pid == 0 {
            drop(listener);
            stop_with_parent(loader)?;
            let result = scan.worker(
                sock,
                rows,
                (keep != "-").then(|| Path::new(keep)),
                air == "air",
                air == "native",
            );
            if let Err(e) = &result {
                eprintln!("worker: {e:#}");
            }
            unsafe { libc::_exit(i32::from(result.is_err())) }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::Shutdown;

    // Send real worker requests over its normal transport. The corpus is small enough
    // to request selected declarations in one connection without an executor.
    fn fixture(file: &str, names: &[&str], cap: usize) -> Vec<Value> {
        fixture_with(file, names, cap, |_, _| {})
    }

    fn fixture_with(
        file: &str,
        names: &[&str],
        cap: usize,
        change: impl FnOnce(&mut Scan, usize),
    ) -> Vec<Value> {
        let scratch = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../target")
            .join(format!(
                "coverage-test-{}-{file}-{cap}-{:?}",
                std::process::id(),
                std::thread::current().id()
            ));
        let path = format!(
            "{}/../../tests/lean/{file}.ndjson",
            env!("CARGO_MANIFEST_DIR")
        );
        let mut scan = Scan::load(Path::new(&path), &scratch).unwrap();
        let manifest = std::fs::read_to_string(&scratch).unwrap();
        std::fs::remove_file(scratch).unwrap();
        let (mut client, sock) = UnixStream::pair().unwrap();
        let mut selected = Vec::new();
        for line in manifest.lines() {
            let row: Value = serde_json::from_str(line).unwrap();
            if names.contains(&row["name"].as_str().unwrap()) {
                selected.push(row["index"].as_u64().unwrap() as usize);
                writeln!(client, "{}", row["index"]).unwrap();
            }
        }
        assert_eq!(selected.len(), names.len());
        change(&mut scan, selected[0]);
        client.shutdown(Shutdown::Write).unwrap();
        let reader = std::thread::spawn(move || {
            BufReader::new(client)
                .lines()
                .skip(1)
                .map(|line| serde_json::from_str::<Value>(&line.unwrap()).unwrap())
                .filter(|row| row.get("class").is_some())
                .collect()
        });
        scan.worker(sock, cap, None, false, false).unwrap();
        reader.join().unwrap()
    }

    #[test]
    fn positive_and_capped() {
        assert_eq!(fixture("PhaseA", &["idProof"], 32768)[0]["class"], "ok");
        let row = fixture("PhaseA", &["idProof"], 1).remove(0);
        assert_eq!(row["class"], "resource-limit");
        assert_eq!(row["sub_class"], "live-rows");
    }
    // Faults at different boundaries of the same real theorem must remain distinct.
    #[test]
    fn distinguish_kernel_recorder_and_public_commitment_failures() {
        let run = |change: fn(&mut Scan, usize)| {
            fixture_with("PhaseA", &["idProof"], 32768, change).remove(0)
        };
        let bad_proof = run(|scan, i| {
            let Declaration::Simple(c) = &mut scan.decls[i] else {
                unreachable!()
            };
            c.kind = ConstKind::Thm { value: c.ty };
        });
        assert_eq!(bad_proof["class"], "kernel-reject");
        let changed_interface = run(|scan, i| {
            let Declaration::Simple(c) = &mut scan.decls[i] else {
                unreachable!()
            };
            c.kind = ConstKind::Axiom;
        });
        assert_eq!(changed_interface["class"], "recorder-defect");
        let wrong_commitment = run(|scan, i| {
            let name = members(&scan.decls[i])[0].name;
            scan.expected.insert(name, hash::ZERO);
        });
        assert_eq!(wrong_commitment["class"], "replay-reject");
        assert_eq!(wrong_commitment["sub_class"], "importer-commitment");
    }

    #[test]
    fn blocks_and_quotients() {
        let rows = fixture(
            "VectorAttach",
            &["Nat", "Quot", "Quot.liftOn", "funext"],
            32768,
        );
        assert_eq!(
            rows.iter()
                .map(|r| r["sub_class"].as_str().unwrap())
                .collect::<Vec<_>>(),
            ["ok"; 4]
        );
    }
}
