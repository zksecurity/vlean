//! Assemble a publication from the planned entries and the final proof.
use crate::{
    files,
    input::open_export,
    planner::{Inventory, DIRECTORY_LIMIT},
    tree::Accumulator,
    Entry, Layout, Plan,
};
use eyre::{ensure, OptionExt, Result, WrapErr};
use rustc_hash::FxHashMap;
use serde_json::json;
use sha2::{Digest as _, Sha256};
use std::{
    fs,
    io::BufReader,
    path::{Path, PathBuf},
    sync::mpsc::{channel, Receiver, Sender},
    time::Instant,
};
use vlean_dag::Library;
use vlean_hash as h;
use vlean_verify::{
    wire::{open_input, Declaration, Document, Hex, Kind, Record, Sets},
    DeclarationIndex, Export, Verifier,
};

fn hex(words: crate::Words) -> Result<Hex> {
    Ok(crate::digest(words)?.into())
}

/// A canonical tree in postorder.
fn subtree<T>(
    items: &[T],
    leaf: &mut impl FnMut(&T, &mut Vec<Record>) -> Result<()>,
    out: &mut Vec<Record>,
) -> Result<()> {
    if let [item] = items {
        return leaf(item, out);
    }
    let (left, right) = items.split_at(h::largest_power_of_two_below(items.len()));
    subtree(left, leaf, out)?;
    subtree(right, leaf, out)?;
    out.push(Record::Node {});
    Ok(())
}

fn records(
    plan: &Plan,
    layout: &Layout,
    mut opening: impl FnMut(&Entry) -> Result<Declaration>,
) -> Result<Vec<Record>> {
    ensure!(
        layout.len() == plan.batches.len() && layout.iter().all(|batch| !batch.is_empty()),
        "layout differs from the plan"
    );
    let initial = plan.initial.map(hex).transpose()?;
    let mut tree = initial.map_or_else(Accumulator::default, |root| {
        Accumulator::from_root(root.digest())
    });
    for (batch, entries) in plan.batches.iter().zip(layout) {
        let cores = entries
            .iter()
            .map(Entry::core)
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            h::to_u32s(&tree.append(&cores)?.after) == batch.after,
            "layout roots differ from the plan"
        );
    }
    let mut out = vec![Record::header(
        Kind::Publication,
        initial.unwrap_or_else(Hex::empty),
        tree.root().into(),
    )];
    let mut sets = Sets::default();
    let mut leaf = |entry: &Entry, out: &mut Vec<Record>| {
        let (address, info) = (hex(entry.address)?, hex(entry.info)?);
        let axioms = entry
            .axioms
            .iter()
            .copied()
            .map(hex)
            .collect::<Result<Vec<_>>>()?;
        let decl = opening(entry)?;
        let set = sets.intern(&axioms, out);
        out.push(Record::Leaf {
            name: entry.name.clone(),
            address,
            info,
            decl,
            set,
        });
        Ok(())
    };
    if let Some(root) = initial {
        out.push(Record::Base { root });
    }
    subtree(
        layout,
        &mut |entries: &Vec<Entry>, out| subtree(entries, &mut leaf, out),
        &mut out,
    )?;
    if initial.is_some() {
        out.push(Record::Node {});
    }
    Ok(out)
}

/// Write the publication of a proved plan. The final proof is verified under the embedded
/// keys before the file is created.
pub fn publish(dir: &Path, export: &Path, output: &Path) -> Result<()> {
    let (path, records) = prepare(dir, export, output, Source::Export)?;
    finish(&path, records, output)
}

/// Publish from the recording that was planned. The extra graph check catches
/// mix-ups between different recordings of the same export.
pub fn publish_recording(dir: &Path, recording: &Path, output: &Path) -> Result<()> {
    let (path, records) = prepare(dir, recording, output, Source::Recording)?;
    finish(&path, records, output)
}

/// Resolve the declarations on a host thread while the caller proves the recursive tree.
/// Only a successful callback can publish. The final proof is authenticated as in [`publish`].
pub fn publish_during_recursion(
    dir: &Path,
    export: &Path,
    output: &Path,
    recurse: impl FnOnce() -> Result<()>,
) -> Result<()> {
    let (path, records) = std::thread::scope(|scope| {
        let prepare = std::thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, || prepare(dir, export, output, Source::Stream))?;
        let result = recurse();
        let prepared = prepare
            .join()
            .map_err(|_| eyre::eyre!("publication thread panicked"))?;
        result?;
        prepared
    })?;
    finish(&path, records, output)
}

/// Read the export and resolve its declarations while `prove` makes the plan and proves it, from
/// the kernel batches to the final proof. `prove` runs on the calling thread and sends one message
/// when the plan is sealed. The openings are then matched with the sealed layout, under the checks
/// of [`publish`]. Only a successful `prove` can publish. Its return value (the worker’s run lock)
/// is kept alive through the final proof read, authentication and save.
///
/// The parsed export is in memory next to the planner and the kernel witnesses, and the host
/// budget does not count it. If `prove` fails, its error is returned once the export is read.
pub fn publish_during_proving<T>(
    dir: &Path,
    export: &Path,
    output: &Path,
    prove: impl FnOnce(Sender<()>) -> Result<T>,
) -> Result<()> {
    check_absent(output)?;
    let capture = match std::env::var("VLEAN_GPU_IMPORT_OPENINGS").as_deref() {
        Ok("1") => true,
        Ok("0") | Err(std::env::VarError::NotPresent) => false,
        _ => eyre::bail!("VLEAN_GPU_IMPORT_OPENINGS must be 0 or 1"),
    };
    let (_guard, (path, records)) = std::thread::scope(|scope| {
        let (sealed, wait) = channel();
        let prepare = std::thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, move || {
                prepare_early(dir, export, output, &wait, capture).inspect_err(|error| {
                    eprintln!(
                        "{}",
                        json!({"event": "early_publication_failed", "error": format!("{error:#}")})
                    );
                })
            })?;
        let result = prove(sealed);
        let prepared = prepare
            .join()
            .map_err(|_| eyre::eyre!("publication thread panicked"))?;
        let guard = result?;
        prepared.map(|pair| (guard, pair))
    })?;
    finish(&path, records, output)
}

fn check_absent(output: &Path) -> Result<()> {
    match output.symlink_metadata() {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e).wrap_err_with(|| format!("inspect output {}", output.display())),
        Ok(_) => eyre::bail!("output {} already exists", output.display()),
    }
}

fn check_export(plan: &Plan, sha256: impl AsRef<[u8]>) -> Result<()> {
    ensure!(
        files::hex(sha256) == plan.export_sha256,
        "the plan was made from another export"
    );
    Ok(())
}

/// The sealed plan, its layout and the path of the final proof.
fn load(dir: &Path) -> Result<(Plan, Layout, PathBuf)> {
    let plan = Plan::load(dir)?;
    let layout = files::load_json(&dir.join("layout.json"), &plan.layout)?;
    let path = plan.node_proof(dir, plan.nodes.len() - 1);
    Ok((plan, layout, path))
}

fn read_export(export: &Path) -> Result<Export> {
    let context = || format!("read export {}", export.display());
    Export::read(BufReader::new(open_export(export).wrap_err_with(context)?)).wrap_err_with(context)
}

fn open(declarations: &mut DeclarationIndex<'_>, entry: &Entry) -> Result<Declaration> {
    declarations.opening(&entry.name, hex(entry.address)?, hex(entry.info)?)
}

enum Source {
    Export,
    Recording,
    // The streaming planner has already checked the graphs.
    Stream,
}

fn prepare(
    dir: &Path,
    export: &Path,
    output: &Path,
    source: Source,
) -> Result<(PathBuf, Vec<Record>)> {
    check_absent(output)?;
    let (plan, layout, path) = load(dir)?;
    let context = || format!("read export {}", export.display());
    let file = open_input(export).wrap_err_with(context)?;
    let (mut input, embedded) = vlean_dag::export_reader(file).wrap_err_with(context)?;
    match source {
        Source::Recording => {
            ensure!(embedded, "{} is not a recording", export.display());
            fs::metadata(&path).wrap_err_with(|| format!("read final proof {}", path.display()))?;
            let library = Library::from_file(input.into_inner(), DIRECTORY_LIMIT)
                .wrap_err_with(|| format!("open registry {}", export.display()))?;
            ensure!(
                files::hex(library.checksum()) == plan.registry_sha256,
                "the plan was made from another registry"
            );
            check_export(&plan, library.input_sha256())?;
        }
        Source::Export | Source::Stream => {
            ensure!(
                !embedded || matches!(source, Source::Stream),
                "use --registry for a recording"
            );
            let mut hash = Sha256::new();
            std::io::copy(&mut input, &mut hash)?;
            check_export(&plan, hash.finalize())?;
        }
    }
    let export = read_export(export)?;
    let mut declarations = DeclarationIndex::new(&export);
    let records = records(&plan, &layout, |entry| open(&mut declarations, entry))?;
    Ok((path, records))
}

/// Check the retained fields and digest payloads against the declaration they open.
fn checked_opening(entry: &Entry, pair: vlean_import::openings::Opening) -> Result<Declaration> {
    use vlean_import::openings::Preimage;
    let [address, info] = pair;
    let check = |Preimage(tag, fields, payload): Preimage, expected| -> Result<_> {
        ensure!(
            h::to_u32s(&h::hash_tagged(tag, &fields, &payload)?) == expected,
            "imported declaration preimage mismatch for {:?}",
            entry.name
        );
        Ok(vlean_verify::wire::Preimage(
            tag,
            fields,
            payload.into_iter().map(Hex::from).collect(),
        ))
    };
    Ok([check(address, entry.address)?, check(info, entry.info)?])
}

/// [`prepare`] for a plan that does not exist yet. The openings come from the inventory of the
/// export, and nothing is matched with the plan before the message on `sealed`.
fn prepare_early(
    dir: &Path,
    export: &Path,
    output: &Path,
    sealed: &Receiver<()>,
    capture: bool,
) -> Result<(PathBuf, Vec<Record>)> {
    check_absent(output)?;
    let mut clock = Instant::now();
    let mut lap = || {
        std::mem::replace(&mut clock, Instant::now())
            .elapsed()
            .as_secs_f64()
    };
    let mut retained = Vec::new();
    let mut inventory = Inventory::read_inner(export, capture.then_some(&mut retained))?;
    let (tree, _) = inventory.initial()?;
    let initial_root = h::to_u32s(&tree.root());
    drop(tree);
    let inventory_seconds = lap();
    let sha256 = inventory.sha256;
    let mut openings = FxHashMap::default();
    let export_seconds;
    if capture {
        // Match by ordinal before filtering entries covered by an initial proof.
        // Rehash the exact pair we will publish, and still authenticate the final document.
        ensure!(
            retained.len() == inventory.entries.len(),
            "wrong opening count"
        );
        export_seconds = 0.;
        let mut pairs = retained.into_iter().enumerate();
        for (index, entry) in inventory.remaining() {
            let (_, pair) = pairs
                .find(|(i, _)| *i == index)
                .ok_or_eyre("missing imported opening")?;
            let declaration = checked_opening(&entry, pair)?;
            openings.insert((entry.name, entry.address, entry.info), declaration);
        }
    } else {
        let export = read_export(export)?;
        export_seconds = lap();
        let mut declarations = DeclarationIndex::new(&export);
        for (_, entry) in inventory.remaining() {
            let declaration = open(&mut declarations, &entry)?;
            openings.insert((entry.name, entry.address, entry.info), declaration);
        }
    }
    let count = openings.len();
    let opening_seconds = lap();
    sealed
        .recv()
        .wrap_err("proving stopped before the plan was sealed")?;
    let wait_seconds = lap();
    let (plan, layout, path) = load(dir)?;
    check_export(&plan, sha256)?;
    ensure!(
        plan.batches[0].before == initial_root,
        "initial publication changed"
    );
    let records = records(&plan, &layout, |entry| {
        openings
            .remove(&(entry.name.clone(), entry.address, entry.info))
            .ok_or_eyre("the layout has a declaration that is not in the export")
    })?;
    ensure!(
        openings.is_empty(),
        "the layout omits exported declarations"
    );
    println!(
        "{}",
        json!({"event": "early_publication", "declarations": count, "import_openings":capture,
            "inventory_seconds": inventory_seconds, "export_seconds": export_seconds,
            "opening_seconds": opening_seconds, "wait_seconds": wait_seconds,
            "assembly_seconds": lap()})
    );
    Ok((path, records))
}

fn finish(path: &Path, mut records: Vec<Record>, output: &Path) -> Result<()> {
    let proof = fs::read(path).wrap_err_with(|| format!("read final proof {}", path.display()))?;
    records.push(Record::proof(&proof));
    let declarations = records
        .iter()
        .filter(|r| matches!(r, Record::Leaf { .. }))
        .count();
    let document = Document::from_records(records)?;
    Verifier::local()?
        .authenticate(&document)
        .wrap_err("verify the final proof")?;
    document.save(output)?;
    println!(
        "{}",
        json!({"event": "publication", "output": output, "root": document.after,
            "declarations": declarations})
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{plan, Budget};
    use std::fs::File;
    use vlean_record::Recorder;

    #[test]
    fn both_retained_hash_inputs_are_checked() -> Result<()> {
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        for side in 0..2 {
            let mut retained = Vec::new();
            let inventory = Inventory::read_inner(&fixture, Some(&mut retained))?;
            let mut pair = retained.remove(0);
            pair[side].2.push(h::ZERO);
            assert!(checked_opening(&inventory.entries[0], pair).is_err());
        }
        Ok(())
    }

    #[test]
    fn early_openings_give_the_same_records() -> Result<()> {
        let run = || -> Result<()> {
            let temp =
                std::env::temp_dir().join(format!("vlean-gpu-publish-{}", std::process::id()));
            let _ = fs::remove_dir_all(&temp);
            fs::create_dir(&temp)?;
            let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
            for name in [
                "PhaseA",
                "InductiveAdmission",
                "NestedAdmission",
                "QuotientCases",
                "LiteralAdmission",
            ] {
                let export = fixtures.join(format!("{name}.ndjson"));
                let registry = temp.join(format!("{name}.vreg"));
                let (recorder, _) = Recorder::load(File::open(&export)?)?;
                recorder.export_partitioned(&registry, 2, 3, u64::MAX)?;
                let dir = temp.join(name);
                let budget = Budget {
                    device_mib: 8192,
                    host_mib: 16384,
                };
                plan(&registry, &export, &dir, budget)?;
                let output = temp.join("out.vlean");
                let (sealed, wait) = channel();
                sealed.send(())?;
                let (path, early) = prepare_early(&dir, &export, &output, &wait, false)?;
                sealed.send(())?;
                let (direct_path, direct) = prepare_early(&dir, &export, &output, &wait, true)?;
                assert_eq!(direct_path, path);
                assert_eq!(serde_json::to_vec(&direct)?, serde_json::to_vec(&early)?);
                let (expected_path, expected) = prepare(&dir, &export, &output, Source::Export)?;
                assert_eq!(path, expected_path);
                assert!(early.iter().any(|r| matches!(r, Record::Leaf { .. })));
                assert_eq!(serde_json::to_vec(&early)?, serde_json::to_vec(&expected)?);

                // A recording with its export gives the same records on every path.
                let recording = temp.join(format!("{name}-recording.vreg"));
                vlean_dag::write_standalone(
                    &recording,
                    &fs::read(&export)?,
                    File::open(&registry)?,
                )?;
                let (_, records) = prepare(&dir, &recording, &output, Source::Stream)?;
                assert_eq!(
                    serde_json::to_vec(&records)?,
                    serde_json::to_vec(&expected)?
                );
                for capture in [false, true] {
                    sealed.send(())?;
                    let (_, records) = prepare_early(&dir, &recording, &output, &wait, capture)?;
                    assert_eq!(
                        serde_json::to_vec(&records)?,
                        serde_json::to_vec(&expected)?
                    );
                }
            }
            fs::remove_dir_all(&temp)?;
            Ok(())
        };
        std::thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn(run)?
            .join()
            .unwrap()
    }
}
