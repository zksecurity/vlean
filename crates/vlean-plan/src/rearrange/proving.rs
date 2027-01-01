use super::{Item, Layout, Plan, Report, Source};
use crate::{
    pipeline::{levels, lock_run, proof, publish, Scopes},
    timing::Job,
    Budget, Step,
};
use eyre::{ensure, Result, WrapErr};
use openvm_stark_backend::codec::Encode;
use serde::{Deserialize, Serialize};
use std::{
    fs::{self, DirBuilder, File},
    io::{BufReader, ErrorKind, Write},
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};
use vlean_prove::{JoinProver, Mode};
use vlean_verify::{
    wire::{self, Document, Hex, Kind, Record, Sets},
    Verifier,
};

const MEMORY_MIB: u64 = 10240;

/// Return the authenticated publication and the effects of the proved plan.
pub fn prove(
    input: &Path,
    bases: &[PathBuf],
    source: Source<'_>,
    work: &Path,
    output: &Path,
) -> Result<(Document, Report)> {
    let recipe = match source {
        Source::Recipe(path) => Some(path),
        Source::Tree(_) => None,
    };
    wire::distinct_output(
        output,
        std::iter::once(input)
            .chain(recipe)
            .chain(bases.iter().map(PathBuf::as_path)),
    )?;
    let (layout, plan) = Layout::plan(input, bases, Some(output), source)?;
    ensure!(
        plan.report.publishable,
        "a vlean publication requires at least one declaration"
    );
    let doc = Document::load(input)?;
    ensure!(
        doc.kind == Kind::Publication
            && doc.before == plan.report.before
            && doc.after == plan.report.input.root,
        "input roots or kind changed while reading {input:?}"
    );
    Budget {
        rows: 1,
        memory_mib: MEMORY_MIB,
    }
    .validate()?;
    let verifier = Verifier::local()?;
    verifier
        .authenticate(&doc)
        .wrap_err_with(|| format!("authenticate {}", input.display()))?;

    let scratch = Scratch::create(work, "rearrange")?;
    let run = scratch.path();
    let lock = lock_run(run)?;
    publish(&run.join("input.proof"), |w| {
        Ok(w.write_all(doc.proof_bytes()?)?)
    })?;
    drop(doc);
    let items = plan.items.iter().map(WitnessItem::from).collect::<Vec<_>>();
    publish(&run.join("items.json"), |w| {
        Ok(serde_json::to_writer(w, &items)?)
    })?;
    drop(items);
    let executable = format!("/proc/{}/exe", std::process::id());
    Scopes::new(Path::new(&executable), input, run, &lock)?.launch(
        "rearrange",
        0,
        MEMORY_MIB,
        None,
        None,
    )?;

    let proof = fs::read(run.join("rearrange.proof"))?;
    drop(lock);
    drop(scratch);
    let result = materialize(&layout, &plan, &proof)?;
    verifier
        .authenticate(&result)
        .wrap_err("authenticate rearranged publication")?;
    Ok((result, plan.report))
}

fn materialize(layout: &Layout, plan: &Plan, proof: &[u8]) -> Result<Document> {
    let mut source_records = Vec::new();
    let mut source_sets = Vec::new();
    for record in &layout.input.records()[1..] {
        match record {
            Record::Set { axioms, .. } => source_sets.push(axioms.as_slice()),
            other => source_records.push(other),
        }
    }
    let mut records = vec![Record::header(
        Kind::Publication,
        plan.report.before,
        plan.report.output.root,
    )];
    let mut sets = Sets::default();
    for item in &plan.items {
        match *item {
            Item::Empty => records.push(Record::Empty {}),
            Item::Branch => records.push(Record::Node {}),
            Item::Open { source, .. } => {
                for record in &source_records[layout.nodes[source].first..=source] {
                    let mut record = (*record).clone();
                    if let Record::Leaf { set, .. } = &mut record {
                        *set = sets.intern(source_sets[*set], &mut records);
                    }
                    records.push(record);
                }
            }
        }
    }
    records.push(Record::proof(proof));
    Document::from_records(records)
}

// Each worker only writes inside its own directory, even when --work-dir
// contains inputs or is shared by concurrent commands.
pub(crate) struct Scratch(PathBuf);

impl Scratch {
    pub(crate) fn path(&self) -> &Path {
        &self.0
    }

    pub(crate) fn create(work: &Path, kind: &str) -> Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        fs::create_dir_all(work).wrap_err_with(|| format!("create work directory {work:?}"))?;
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let run = work.join(format!("{kind}-{}-{id}", std::process::id()));
            match DirBuilder::new().mode(0o700).create(&run) {
                Ok(()) => return Ok(Self(run)),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e).wrap_err_with(|| format!("create {run:?}")),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Deserialize, Serialize)]
pub(crate) enum WitnessItem {
    Empty,
    Open { root: Hex, path: Vec<Step> },
    Branch,
}

impl WitnessItem {
    /// Pass the items on in the form the join prover takes.
    pub(crate) fn with_items<T>(
        witness: &[Self],
        run: impl FnOnce(&[vlean_prove::Item<'_>]) -> Result<T>,
    ) -> Result<T> {
        let paths = witness
            .iter()
            .filter_map(|item| match item {
                Self::Open { path, .. } => Some(levels(path)),
                _ => None,
            })
            .collect::<Result<Vec<_>>>()?;
        let mut paths = paths.iter();
        let items = witness
            .iter()
            .map(|item| match item {
                Self::Empty => vlean_prove::Item::Empty,
                Self::Branch => vlean_prove::Item::Branch,
                Self::Open { root, .. } => {
                    vlean_prove::Item::Open(root.digest(), paths.next().unwrap())
                }
            })
            .collect::<Vec<_>>();
        run(&items)
    }
}

impl From<&Item> for WitnessItem {
    fn from(item: &Item) -> Self {
        match item {
            Item::Empty => Self::Empty,
            Item::Branch => Self::Branch,
            Item::Open { root, path, .. } => Self::Open {
                root: *root,
                path: path
                    .iter()
                    .map(|step| Step {
                        sibling: vlean_hash::to_u32s(&step.sibling),
                        current_on_right: step.current_on_right,
                    })
                    .collect(),
            },
        }
    }
}

pub(crate) fn worker(run: &Path, timings: &Job) -> Result<bool> {
    let witness = timings.measure("descriptor_read", || -> Result<Vec<WitnessItem>> {
        Ok(serde_json::from_reader(BufReader::new(File::open(
            run.join("items.json"),
        )?))?)
    })?;
    let (first, recursive) = timings.measure("keygen", vlean_join::generate_keys)?;
    let vk = first.proving_key().get_vk();
    let child = timings.measure("input_read", || proof(&vk, &run.join("input.proof")))?;
    let ctx = timings.measure("trace", || {
        WitnessItem::with_items(&witness, |items| {
            recursive.proving_ctx(&[child], Mode::Rearrange(items))
        })
    })?;
    let rearranged = timings.measure("prove", || recursive.prove_ctx(ctx))?;
    timings.measure("output_write", || {
        publish(&run.join("rearrange.proof"), |w| {
            Ok(w.write_all(&rearranged.encode_to_vec()?)?)
        })
    })?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_hash as h;
    use vlean_verify::wire::Preimage;

    fn leaf(name: &str, set: usize, axioms: &[h::Digest]) -> Result<(Record, h::Digest)> {
        let hashed_name = h::name_str(&h::name_anon(), name)?;
        let ty = h::expr_sort(&h::level_zero());
        let address = h::hash_tagged(h::tag::ADDR_THM, &[0], &[hashed_name, ty])?;
        let info = h::hash_tagged(h::tag::INFO_THM, &[0], &[ty])?;
        let root = h::leaf(&h::core(&address, &info, &h::axiom_set(axioms)?));
        Ok((
            Record::Leaf {
                name: name.into(),
                address: address.into(),
                info: info.into(),
                decl: [
                    Preimage(
                        h::tag::ADDR_THM,
                        vec![0],
                        vec![hashed_name.into(), ty.into()],
                    ),
                    Preimage(h::tag::INFO_THM, vec![0], vec![ty.into()]),
                ],
                set,
            },
            root,
        ))
    }

    #[test]
    fn materializes_openings_and_interns_only_kept_axiom_sets() -> Result<()> {
        let temp = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/tmp");
        let scratch = Scratch::create(&temp, "rearrange")?;
        let path = scratch.0.join("input.vlean");
        let removed = h::name_str(&h::name_anon(), "removed")?;
        let retained = h::name_str(&h::name_anon(), "retained")?;
        let (a, ar) = leaf("a", 0, &[removed])?;
        let (b, br) = leaf("b", 1, &[])?;
        let (c, cr) = leaf("c", 2, &[retained])?;
        let before = Hex::from(ar);
        let after = Hex::from(h::node(&ar, &h::node(&br, &cr)));
        Document::from_records(vec![
            Record::header(Kind::Publication, before, after),
            Record::Set {
                id: 0,
                axioms: vec![removed.into()],
            },
            a,
            Record::Set {
                id: 1,
                axioms: vec![],
            },
            b,
            Record::Set {
                id: 2,
                axioms: vec![retained.into()],
            },
            c,
            Record::Node {},
            Record::Node {},
            Record::proof(b"input"),
        ])?
        .save(&path)?;

        let (layout, plan) = Layout::plan(&path, &[], None, Source::Tree("(RR,(empty,R))"))?;
        let output = materialize(&layout, &plan, b"output")?;
        assert_eq!(output.before, before);
        assert_eq!(
            output.after,
            Hex::from(h::node(&cr, &h::node(&h::empty(), &h::node(&br, &cr))))
        );
        assert_eq!(output.proof_bytes()?, b"output");
        let sets = output
            .records()
            .iter()
            .filter_map(|record| match record {
                Record::Set { id, axioms } => Some((*id, axioms.as_slice())),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(sets, [(0, [Hex::from(retained)].as_slice()), (1, &[])]);
        let leaves = output
            .records()
            .iter()
            .filter_map(|record| match record {
                Record::Leaf { name, set, .. } => Some((name.as_str(), *set)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(leaves, [("c", 0), ("b", 1), ("c", 0)]);
        Ok(())
    }
}
