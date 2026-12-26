//! Assemble a publication from the planned entries and the final proof.
use crate::{files, tree::Accumulator, Entry, Layout, Plan};
use eyre::{ensure, Result, WrapErr};
use serde_json::json;
use sha2::{Digest as _, Sha256};
use std::{
    fs::{self, File},
    io::BufReader,
    path::Path,
};
use vlean_hash as h;
use vlean_verify::{
    wire::{Document, Hex, Kind, Record, Sets},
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

fn records(plan: &Plan, layout: &Layout, export: &Export) -> Result<Vec<Record>> {
    ensure!(
        layout.len() == plan.batches.len() && layout.iter().all(|batch| !batch.is_empty()),
        "layout differs from the plan"
    );
    let mut tree = Accumulator::default();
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
        Hex::empty(),
        tree.root().into(),
    )];
    let mut sets = Sets::default();
    let mut declarations = DeclarationIndex::new(export);
    let mut leaf = |entry: &Entry, out: &mut Vec<Record>| {
        let (address, info) = (hex(entry.address)?, hex(entry.info)?);
        let axioms = entry
            .axioms
            .iter()
            .copied()
            .map(hex)
            .collect::<Result<Vec<_>>>()?;
        let decl = declarations.opening(&entry.name, address, info)?;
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
    subtree(
        layout,
        &mut |entries: &Vec<Entry>, out: &mut Vec<Record>| subtree(entries, &mut leaf, out),
        &mut out,
    )?;
    Ok(out)
}

/// Write the publication of a proved plan. The final proof is verified under locally generated
/// keys before the file is created.
pub fn publish(dir: &Path, export: &Path, output: &Path) -> Result<()> {
    let (path, records) = prepare(dir, export, output)?;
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
            .spawn_scoped(scope, || prepare(dir, export, output))?;
        let result = recurse();
        let prepared = prepare
            .join()
            .map_err(|_| eyre::eyre!("publication thread panicked"))?;
        result?;
        prepared
    })?;
    finish(&path, records, output)
}

fn prepare(dir: &Path, export: &Path, output: &Path) -> Result<(std::path::PathBuf, Vec<Record>)> {
    ensure!(
        output.symlink_metadata().is_err(),
        "output {} already exists",
        output.display()
    );
    let plan = Plan::load(dir)?;
    let layout: Layout = files::load_json(&dir.join("layout.json"), &plan.layout)?;
    let path = plan.node_proof(dir, plan.nodes.len() - 1);
    let context = || format!("read export {}", export.display());
    let mut hash = Sha256::new();
    std::io::copy(&mut File::open(export).wrap_err_with(context)?, &mut hash)?;
    ensure!(
        files::hex(hash.finalize()) == plan.export_sha256,
        "the plan was made from another export"
    );
    let export = Export::read(BufReader::new(File::open(export)?)).wrap_err_with(context)?;
    Ok((path, records(&plan, &layout, &export)?))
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
