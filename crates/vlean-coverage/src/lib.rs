//! Admission-unit recording, measurement and replay for the planner.
mod air;
use eyre::{ensure, Result};
use serde_json::{json, Value};
use std::{
    collections::{HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader, BufWriter, Write},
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

pub fn check_native(
    env: &mut Env,
    d: &Declaration,
    unfold_theorems: bool,
) -> vlean_trace::tc::R<()> {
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
        decls.retain(|d| members(d).iter().any(|c| expected.contains_key(&c.name)));
        let boundary = Boundary::from_export(&env, &decls, &mut source)?;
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
        })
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
            let check = || check_native(&mut self.env, d, false);
            let (accepted, steps) = if native_only {
                observed_kernel_steps(check)
            } else {
                observed_gaps(check)
            };
            let checked = json!({"phase":"native-checked", "steps":steps});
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
                if check_native(&mut self.env, d, true).is_ok() {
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
                                json!({"class":"ok","sub_class":"ok","export_root":batch.export_root})
                            }
                        };
                        if let Some(dir) = keep {
                            let pending = dir.join(format!(".{i}.partial"));
                            let mut writer = BufWriter::new(File::create(&pending)?);
                            cert.write(&mut writer, vlean_cert::Format::Bincode)?;
                            writer.flush()?;
                            std::fs::rename(pending, dir.join(format!("{i}.bin")))?;
                        }
                        result["store_rows"] = stores;
                        result["rule_rows"] = cert.rules.len().into();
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
    mut progress: impl FnMut(usize, usize, u64),
) -> Result<RecordTimings> {
    let start = std::time::Instant::now();
    let mut scan = Scan::load(input, manifest)?;
    let input_read = start.elapsed();
    let mut output_write = std::time::Duration::ZERO;
    let mut native_check = std::time::Duration::ZERO;
    let total = scan.decls.len();
    let mut rows = 0;
    let mut out = BufWriter::new(File::create(output)?);
    let mut next = 0;
    for line in BufReader::new(File::open(manifest)?).lines() {
        let mut unit: Value = serde_json::from_str(&line?)?;
        let i = unit["index"].as_u64().unwrap() as usize;
        progress(i, total, rows);
        if members(&scan.decls[i])
            .iter()
            .all(|c| present.contains(&hash::to_u32s(&scan.expected[&c.name])))
        {
            unit["class"] = "initial".into();
            let start = std::time::Instant::now();
            writeln!(out, "{unit}")?;
            output_write += start.elapsed();
            continue;
        }
        // Reuse the recorder and its frozen export prefix, retaining only the final observation.
        let mut events = Vec::new();
        let start = std::time::Instant::now();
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
        native_check += start.elapsed();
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
        rows += unit["rule_rows"].as_u64().unwrap_or_default();
        let start = std::time::Instant::now();
        writeln!(out, "{unit}")?;
        output_write += start.elapsed();
    }
    let start = std::time::Instant::now();
    out.flush()?;
    output_write += start.elapsed();
    progress(total, total, rows);
    Ok(RecordTimings {
        input_read,
        native_check,
        output_write,
    })
}

pub struct RecordTimings {
    pub input_read: std::time::Duration,
    pub native_check: std::time::Duration,
    pub output_write: std::time::Duration,
}

#[cfg(test)]
mod g7;

#[cfg(test)]
mod tests {
    use super::*;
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
        let mut selected = Vec::new();
        for line in manifest.lines() {
            let row: Value = serde_json::from_str(line).unwrap();
            if names.contains(&row["name"].as_str().unwrap()) {
                selected.push(row["index"].as_u64().unwrap() as usize);
            }
        }
        assert_eq!(selected.len(), names.len());
        change(&mut scan, selected[0]);
        let mut observations = Vec::new();
        scan.measure(
            &mut 0,
            selected.into_iter().map(Ok),
            &mut observations,
            MeasureOptions {
                max_rows: cap,
                keep: None,
                air: false,
                native_only: false,
            },
        )
        .unwrap();
        observations
            .lines()
            .map(|line| serde_json::from_str::<Value>(&line.unwrap()).unwrap())
            .filter(|row| row.get("class").is_some())
            .collect()
    }

    #[test]
    fn rejects_partially_listed_inductive_block() {
        // Take Nonempty and its dependencies up to the first block.
        let fixture = include_str!("../../../tests/lean/JudgmentBoundary.ndjson");
        let (prefix, blocks) = fixture.split_at(fixture.find(r#"{"inductive":"#).unwrap());
        let mut block: Value = serde_json::from_str(blocks.lines().next().unwrap()).unwrap();
        let input = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../target")
            .join(format!("coverage-block-{}.ndjson", std::process::id()));
        let manifest = input.with_extension("manifest");
        let load = |block: &Value| {
            std::fs::write(&input, format!("{prefix}{block}\n")).unwrap();
            Scan::load(&input, &manifest)
        };

        let scan = load(&block).unwrap();
        assert_eq!(scan.decls.len(), 1);
        assert_eq!(scan.expected.len(), 3); // Nonempty, Nonempty.intro, Nonempty.rec

        // Reuse an interned universe name for the extra constructor below.
        let extra_name = members(&scan.decls[0])[0].lparams[0];
        assert!(!scan.expected.contains_key(&extra_name));

        // The importer skips the whole block when it is unsafe. Intake requires
        // every member record to state the same safety.
        let mark = |block: &mut Value, unsafe_block: bool| {
            for field in ["types", "ctors", "recs"] {
                for member in block["inductive"][field].as_array_mut().unwrap() {
                    member["isUnsafe"] = json!(unsafe_block);
                }
            }
        };
        mark(&mut block, true);
        let scan = load(&block).unwrap();
        assert!(scan.decls.is_empty());
        assert!(scan.expected.is_empty());

        // An unlisted constructor fails export intake, which this asserts. The
        // recorder's member check remains as a guard that intake makes unreachable.
        mark(&mut block, false);
        let mut extra = block["inductive"]["ctors"][0].clone();
        extra["name"] = json!(extra_name);
        extra["cidx"] = json!(1);
        block["inductive"]["ctors"]
            .as_array_mut()
            .unwrap()
            .push(extra);
        let err = load(&block)
            .err()
            .expect("accepted a partially listed block");
        assert!(
            err.to_string().ends_with(": constructor owner or index"),
            "{err}"
        );
        std::fs::remove_file(input).unwrap();
        std::fs::remove_file(manifest).unwrap();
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
