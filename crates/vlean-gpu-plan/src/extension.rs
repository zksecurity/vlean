//! The inputs of a run that goes on from an earlier publication.
use crate::tree::Accumulator;
use eyre::{ensure, Result, WrapErr};
use serde_json::json;
use std::{
    fs::{self, File},
    io::{BufReader, BufWriter, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
};
use vlean_record::{members, Metadata, Recorder};
use vlean_verify::{
    wire::{self, Document, Hex, Kind, Record},
    write_with_axioms, Export, Verifier,
};

/// Write to the new directory `dir` what proves `export` on top of `initial`:
///
/// - `initial.vlean`: the proof of `initial` with its whole tree, for `VLEAN_GPU_INITIAL`. The
///   layers below it are found like everywhere else, in `bases` or next to it.
/// - `export.ndjson`: the export. A theorem without a proof names the axioms it has in the tree.
/// - `units`: what the tree does not have, for `vlean-record --units`.
///
/// A file that needs no change is a link to the original.
pub fn prepare(export: &Path, initial: &Path, bases: &[PathBuf], dir: &Path) -> Result<()> {
    let newest = Document::load(initial)?;
    ensure!(
        newest.kind == Kind::Publication && newest.before == Hex::empty(),
        "{} is not a publication proved from the empty tree",
        initial.display()
    );
    Verifier::local()?
        .authenticate(&newest)
        .wrap_err_with(|| format!("authenticate {}", initial.display()))?;
    write_inputs(export, initial, newest, bases, dir)
}

/// [`prepare`] with the authenticated publication `newest`, read from `initial`.
fn write_inputs(
    export: &Path,
    initial: &Path,
    newest: Document,
    bases: &[PathBuf],
    dir: &Path,
) -> Result<()> {
    fs::create_dir(dir).wrap_err_with(|| format!("create {}", dir.display()))?;
    let layered = |r: &Record| matches!(r, Record::Base { .. });
    let complete = dir.join("initial.vlean");
    let document = if newest.records().iter().any(layered) {
        let document = whole(&newest, wire::expanded_list(initial, bases)?)?;
        document.save(&complete)?;
        document
    } else {
        symlink(fs::canonicalize(initial)?, &complete)?;
        newest
    };
    let (tree, _) = Accumulator::from_document(&document)?;

    let snapshot = dir.join("export.ndjson");
    let (mut recorder, mut metadata) = load(export)?;
    if metadata.import.skipped.units.is_empty() {
        symlink(fs::canonicalize(export)?, &snapshot)?;
    } else {
        name_axioms(export, &document, &snapshot)?;
        (recorder, metadata) = load(&snapshot)?;
    }
    drop(document);
    let import = &metadata.import;
    let mut units = Vec::new();
    let mut declarations = 0;
    for (unit, declaration) in recorder.declarations().iter().enumerate() {
        let members = members(declaration);
        let known = members
            .iter()
            .filter(|c| tree.contains(&metadata.cores[import.by_name[&c.name] as usize]))
            .count();
        ensure!(
            known == 0 || known == members.len(),
            "the initial tree has only a part of {}",
            recorder.name(members[0])
        );
        if known == 0 {
            units.push(unit);
            declarations += members.len();
        }
    }
    ensure!(!units.is_empty(), "the initial tree has every declaration");
    let mut out = BufWriter::new(File::create_new(dir.join("units"))?);
    for unit in &units {
        writeln!(out, "{unit}")?;
    }
    out.into_inner()?.sync_all()?;
    println!(
        "{}",
        json!({"event": "prepared", "units": units.len(), "declarations": declarations,
            "exported_units": recorder.declarations().len()})
    );
    Ok(())
}

fn load(export: &Path) -> Result<(Recorder, Metadata)> {
    Recorder::load(wire::open_input(export)?)
        .wrap_err_with(|| format!("read export {}", export.display()))
}

/// The proof of `newest` on the whole tree `list`.
fn whole(newest: &Document, list: Document) -> Result<Document> {
    let mut records = list.records().to_vec();
    records[0] = Record::header(Kind::Publication, Hex::empty(), newest.after);
    records.push(Record::proof(newest.proof_bytes()?));
    Document::from_records(records)
}

/// Copy the export and name the axioms of the theorems whose proofs it leaves out.
fn name_axioms(export: &Path, initial: &Document, output: &Path) -> Result<()> {
    let read = || -> Result<_> { Ok(BufReader::new(wire::open_input(export)?)) };
    let source = Export::read(read()?).wrap_err_with(|| format!("read {}", export.display()))?;
    let entries = initial.records().iter().filter_map(|record| match record {
        Record::Leaf {
            address, info, set, ..
        } => Some((*address, *info, initial.axioms(*set).to_vec())),
        _ => None,
    });
    let omitted = source.omitted_axioms(entries, || {
        Document::from_records(initial.records().to_vec())
    })?;
    let mut out = BufWriter::new(File::create_new(output)?);
    write_with_axioms(read()?, &omitted, &mut out)?;
    out.into_inner()?.sync_all()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{plan, publish, Budget};
    use eyre::OptionExt;
    use vlean_hash as h;

    const PHASE: &str = include_str!("../../../tests/lean/PhaseA.ndjson");

    fn save(before: Vec<Record>, after: Hex, path: &Path) -> Result<Document> {
        let mut records = before;
        records[0] = Record::header(Kind::Publication, Hex::empty(), after);
        records.push(Record::proof(b"unchecked"));
        let document = Document::from_records(records)?;
        document.save(path)?;
        Ok(document)
    }

    /// The leaves of `PhaseA`, whose axiom sets are the first two records.
    fn leaves(temp: &Path) -> Result<Vec<Record>> {
        let export = temp.join("all.ndjson");
        fs::write(&export, PHASE)?;
        let (registry, dir) = (temp.join("all.vreg"), temp.join("all"));
        let (recorder, _) = load(&export)?;
        recorder.export_partitioned(&registry, 2, usize::MAX, u64::MAX)?;
        let budget = Budget {
            device_mib: 8192,
            host_mib: 16384,
        };
        plan(&registry, &export, &dir, budget)?;
        publish::unproved(&dir, &export, &temp.join("all.vlean"))
    }

    fn check() -> Result<()> {
        let temp = std::env::temp_dir().join(format!("vlean-gpu-extension-{}", std::process::id()));
        let _ = fs::remove_dir_all(&temp);
        fs::create_dir(&temp)?;
        let records = leaves(&temp)?;
        let find = |wanted: &str| -> Result<(Record, Vec<Hex>, h::Digest)> {
            let found = records.iter().find_map(|record| match record {
                Record::Leaf {
                    name,
                    address,
                    info,
                    set,
                    ..
                } if name == wanted => Some((record.clone(), *address, *info, *set)),
                _ => None,
            });
            let (record, address, info, set) = found.ok_or_eyre("missing leaf")?;
            let axioms = records.iter().find_map(|record| match record {
                Record::Set { id, axioms } if *id == set => Some(axioms.clone()),
                _ => None,
            });
            let axioms = axioms.ok_or_eyre("missing set")?;
            let digests: Vec<_> = axioms.iter().map(|a| a.digest()).collect();
            let core = h::core(&address.digest(), &info.digest(), &h::axiom_set(&digests)?);
            Ok((record, axioms, core))
        };
        let numbered = |record: Record, new: usize| match record {
            Record::Leaf {
                name,
                address,
                info,
                decl,
                ..
            } => Record::Leaf {
                name,
                address,
                info,
                decl,
                set: new,
            },
            other => other,
        };
        let header = || Record::header(Kind::Publication, Hex::empty(), Hex::empty());

        // `baseP` is in the lowest layer, and `useAxiom`, which rests on it, in the one above.
        let (leaf, axioms, core) = find("baseP")?;
        let lower_root = h::leaf(&core);
        let set = Record::Set { id: 0, axioms };
        fs::create_dir(temp.join("elsewhere"))?;
        let lower = temp.join("elsewhere/lower");
        save(
            vec![header(), set, numbered(leaf, 0)],
            lower_root.into(),
            &lower,
        )?;
        let (leaf, axioms, core) = find("useAxiom")?;
        let upper = temp.join("upper");
        let upper_root = Hex::from(h::node(&lower_root, &h::leaf(&core)));
        let set = Record::Set { id: 0, axioms };
        let base = Record::Base {
            root: lower_root.into(),
        };
        let records = vec![header(), base, set, numbered(leaf, 0), Record::Node {}];
        save(records, upper_root, &upper)?;

        // The proof of `useAxiom` is left out.
        let export = temp.join("export.ndjson");
        let omitted = PHASE.replace(r#","value":19"#, "");
        assert_ne!(omitted, PHASE);
        fs::write(&export, omitted)?;
        let run = |name: &str, bases: &[PathBuf]| {
            let dir = temp.join(name);
            write_inputs(&export, &upper, Document::load(&upper)?, bases, &dir).map(|()| dir)
        };
        let dir = run("inputs", std::slice::from_ref(&lower))?;
        let initial = Document::load(&dir.join("initial.vlean"))?;
        assert_eq!((initial.before, initial.after), (Hex::empty(), upper_root));
        assert_eq!(initial.proof_bytes()?, b"unchecked");
        let (tree, depth) = Accumulator::from_document(&initial)?;
        assert_eq!((Hex::from(tree.root()), depth), (upper_root, 1));

        let (recorder, metadata) = load(&dir.join("export.ndjson"))?;
        assert!(metadata.import.skipped.units.is_empty());
        let units = fs::read_to_string(dir.join("units"))?;
        let selected: Vec<usize> = units.lines().map(str::parse).collect::<Result<_, _>>()?;
        let name = |unit: usize| recorder.name(members(&recorder.declarations()[unit])[0]);
        let left: Vec<_> = (0..recorder.declarations().len())
            .filter(|unit| !selected.contains(unit))
            .map(name)
            .collect();
        assert_eq!(left, ["baseP", "useAxiom"]);

        let error = run("lost", &[]).unwrap_err().to_string();
        assert!(error.contains("unresolved base"), "{error}");
        Ok(fs::remove_dir_all(&temp)?)
    }

    #[test]
    fn a_run_goes_on_from_a_layer_with_a_theorem_whose_proof_is_left_out() -> Result<()> {
        std::thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn(check)?
            .join()
            .unwrap()
    }
}
