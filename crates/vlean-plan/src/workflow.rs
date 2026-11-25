//! Locked, content-bound planning and publication from a Lean export.
use crate::{pipeline, publication, tree::Arena, Budget, Entry, Manifest, Plan, Token};
use eyre::{ensure, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io::{self, BufReader},
    path::{Path, PathBuf},
};
use vlean_hash as h;
use vlean_verify::{
    wire::{self, Document, Hex, Kind, Record},
    Export,
};

#[derive(Serialize, Deserialize, PartialEq)]
struct Binding {
    software: String,
    export: String,
    initial: Hex,
    rows: u64,
    memory_mib: u64,
}
fn checksum(path: &Path) -> Result<String> {
    let mut hash = Sha256::new();
    io::copy(&mut File::open(path)?, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}
fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}
fn write<T: Serialize>(path: &Path, value: &T) -> Result<()> {
    pipeline::publish(path, |w| Ok(serde_json::to_writer(w, value)?))
}
fn base_manifest(doc: &Document) -> Result<Manifest> {
    let words = |d: Hex| h::to_u32s(&d.digest());
    let mut sets: Vec<Vec<crate::Words>> = Vec::new();
    let mut before = Vec::new();
    for r in &doc.records()[1..] {
        before.push(match r {
            Record::Leaf {
                name,
                address,
                info,
                set,
                ..
            } => Token::Entry(Entry {
                name: name.clone(),
                address: words(*address),
                info: words(*info),
                axioms: sets[*set].clone(),
            }),
            Record::Set { axioms, .. } => {
                sets.push(axioms.iter().copied().map(words).collect::<Vec<_>>());
                continue;
            }
            Record::Node {} => Token::Branch,
            Record::Empty {} => Token::Empty,
            _ => eyre::bail!("expected fully expanded initial layout"),
        });
    }
    Ok(Manifest {
        before,
        before_root: words(doc.after),
        after_root: words(doc.after),
        after: None,
        library_base: None,
        batches: vec![],
        subtrees: vec![],
    })
}
#[derive(Default, Deserialize, Serialize)]
struct Recovery {
    isolated: std::collections::HashSet<usize>,
    failed: std::collections::HashSet<usize>,
}
pub fn prepare_worker(input: &Path, run: &Path, stage: &str) -> Result<()> {
    let config: Binding = read(&run.join("binding.json"))?;
    pipeline::check_scope(&pipeline::scope_directory()?, config.memory_mib)?;
    let budget = Budget {
        rows: config.rows,
        memory_mib: config.memory_mib,
    };
    let doc = Document::load(&run.join("initial.vlist"))?;
    let base = base_manifest(&doc)?;
    let records = run.join("records.ndjson");
    match stage {
        "record" => {
            let mut a = Arena::default();
            a.read(&base)?;
            let cores = a.entries.keys().map(h::to_u32s).collect();
            vlean_coverage::record(input, &run.join("units.ndjson"), &records, 1 << 20, &cores)?;
        }
        "plan" | "recover-plan" => {
            let recovery: Recovery = if stage == "recover-plan" {
                read(&run.join("recovery.json"))?
            } else {
                Recovery::default()
            };
            let plan = crate::plan_selected(
                input,
                &crate::records(&[records])?,
                budget,
                crate::Mode::Strict,
                Some(&base),
                &crate::Selection {
                    isolated: recovery.isolated,
                    failed: recovery.failed,
                    ..Default::default()
                },
            )?;
            ensure!(
                plan.assumed.is_empty(),
                "strict plan introduced assumptions"
            );
            pipeline::save_locked(run, &plan)?;
        }
        _ => eyre::bail!("unknown preparation worker"),
    }
    Ok(())
}
#[derive(Serialize)]
pub struct Report<'a> {
    before: Hex,
    after: Hex,
    #[serde(flatten)]
    inventory: &'a crate::Inventory,
    batches: Vec<BatchReport<'a>>,
}
#[derive(Serialize)]
struct BatchReport<'a> {
    members: &'a [String],
    rows: u64,
    memory_mib: u64,
}
pub fn report(p: &Plan) -> Report<'_> {
    Report {
        before: h::from_u32s(p.manifest.before_root).into(),
        after: h::from_u32s(p.manifest.after_root).into(),
        inventory: &p.inventory,
        batches: p
            .batches
            .iter()
            .map(|b| BatchReport {
                members: &b.units,
                rows: b.rows,
                memory_mib: b.estimate_mib,
            })
            .collect(),
    }
}
pub struct Request<'a> {
    pub input: &'a Path,
    pub initial: Option<&'a Path>,
    pub bases: &'a [PathBuf],
    pub budget: Budget,
    pub work: &'a Path,
    pub output: Option<&'a Path>,
    pub partial: bool,
}
/// Return the completed plan and whether the requested operation succeeded.
pub fn run(req: Request<'_>) -> Result<(Plan, bool)> {
    let Request {
        input,
        initial,
        bases,
        budget,
        work,
        output,
        partial,
    } = req;
    budget.validate()?;
    let _lock = pipeline::lock_run(work)?;
    let exe = PathBuf::from(format!("/proc/{}/exe", std::process::id()));
    let base = match initial {
        Some(p) => wire::expanded_list(p, bases)?,
        None => Document::from_records(vec![
            Record::header(Kind::List, Hex::empty(), Hex::empty()),
            Record::Empty {},
        ])?,
    };
    let binding = Binding {
        software: checksum(&exe)?,
        export: checksum(input)?,
        initial: base.after,
        rows: budget.rows,
        memory_mib: budget.memory_mib,
    };
    let after = work.join("after.vlist");
    let pinned = output.is_some() && after.try_exists()?;
    let binding_path = work.join("binding.json");
    let same = read::<Binding>(&binding_path).ok().as_ref() == Some(&binding);
    ensure!(
        !pinned || same,
        "existing after.vlist belongs to a different export, initial tree, budget or executable"
    );
    let cache = |stage: &str, file: &str| -> Result<()> {
        let path = work.join(file);
        let stamp = work.join(format!("{stage}.sha256"));
        let valid = same
            && checksum(&path)
                .ok()
                .zip(fs::read_to_string(&stamp).ok())
                .is_some_and(|(a, b)| a == b);
        if !valid {
            ensure!(
                !(pinned && stage == "plan"),
                "pinned plan is absent or stale"
            );
            pipeline::scoped(&exe, input, work, stage, 0, budget.memory_mib, true)?;
            pipeline::publish(&stamp, |w| {
                Ok(std::io::Write::write_all(w, checksum(&path)?.as_bytes())?)
            })?;
        }
        Ok(())
    };
    if !same {
        if after.try_exists()? {
            fs::rename(&after, work.join("previous-after.vlist"))?;
        }
        // Invalidating both stamps before installing the new binding survives interruption.
        for stage in ["record", "plan"] {
            let stamp = work.join(format!("{stage}.sha256"));
            if stamp.try_exists()? {
                fs::rename(&stamp, stamp.with_extension("previous"))?;
            }
        }
        write(&binding_path, &binding)?;
    }
    if !same
        || wire::expanded_list(&work.join("initial.vlist"), &[])
            .ok()
            .is_none_or(|d| d.after != base.after)
    {
        base.save(&work.join("initial.vlist"))?;
    }
    cache("record", "records.ndjson")?;
    cache("plan", "plan.json")?;
    let export = Export::read(BufReader::new(File::open(input)?))?;
    let mut recovery = Recovery::default();
    loop {
        let p = pipeline::load(work)?;
        ensure!(
            p.assumed.is_empty() && base.after.digest() == h::from_u32s(p.manifest.before_root),
            "initial root differs from strict plan"
        );
        let clean = p.inventory.excluded.is_empty();
        let list = clean
            .then(|| publication::after_list(&p.manifest, &export, Some(&base)))
            .transpose()?;
        if pinned {
            let old = Document::load(&after)?;
            ensure!(
                old.kind == Kind::List && list.as_ref().is_some_and(|d| d.after == old.after),
                "pinned plan changed"
            );
        }
        if let Some(out) = output {
            if p.batches.is_empty() || (!clean && !partial) {
                return Ok((p, false));
            }
            if let Err(error) = pipeline::execute_locked(&exe, input, work, true) {
                let Some(&pipeline::KernelFailure(i)) = error.downcast_ref() else {
                    return Err(error);
                };
                if pinned {
                    return Err(error);
                }
                let indices = &p.batches[i].indices;
                if indices.len() == 1 {
                    // A fresh retry of the isolated witness must fail in K too. Signals,
                    // cgroup failures and I/O never qualify as declaration failures.
                    match pipeline::scoped(&exe, input, work, "kernel", i, budget.memory_mib, true)
                    {
                        Ok(()) => continue,
                        Err(e) if e.is::<pipeline::KernelFailure>() => {
                            ensure!(
                                recovery.failed.insert(indices[0]),
                                "failed unit was selected again"
                            );
                        }
                        Err(e) => return Err(e),
                    }
                } else {
                    recovery.isolated.extend(indices);
                }
                write(&work.join("recovery.json"), &recovery)?;
                pipeline::scoped(
                    &exe,
                    input,
                    work,
                    "recover-plan",
                    0,
                    budget.memory_mib,
                    true,
                )?;
                pipeline::publish(&work.join("plan.sha256"), |w| {
                    Ok(io::Write::write_all(
                        w,
                        checksum(&work.join("plan.json"))?.as_bytes(),
                    )?)
                })?;
                continue;
            }
            // Publish last: an error must preserve an existing -o file.
            if !pinned {
                if let Some(list) = list {
                    list.save(&after)?;
                }
            }
            publication::write_publication(
                &p.manifest,
                &fs::read(work.join("final.proof"))?,
                &export,
                out,
            )?;
        } else if let Some(list) = list {
            list.save(&after)?;
        }
        return Ok((p, true));
    }
}
