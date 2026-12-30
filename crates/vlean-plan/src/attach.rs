//! Put the theorems of claims next to a library: from `E → M` and claims `E → R`, prove
//! `E → node(M, Y)`, where the leaves of Y are theorems that the claims open.
//!
//! The first claim is rearranged to its own leaves Y1, each later one to `node(E, Yi)`. Replacing
//! that E by the claims before it gives `node(node(Y1, Y2), Y3)` and so on. The last claim's shape
//! also reserves an E on the left of everything, which the library replaces.
use crate::{
    base::Proven,
    pipeline::{levels, lock_run, proof, publish, Scopes},
    rearrange::{Scratch, WitnessItem},
    timing::Job,
    Budget, Step,
};
use eyre::{ensure, eyre, Result, WrapErr};
use openvm_stark_backend::{codec::Encode, proof::Proof};
use p3_field::PrimeField32;
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
};
use vlean_circuit::SC;
use vlean_hash as h;
use vlean_prove::{JoinProver, Mode};
use vlean_verify::{
    wire::{self, Document, Hex, Kind, Record, Sets},
    Export, Verifier,
};

const MEMORY_MIB: u64 = 10240;

/// How the worker combines the proofs `claim-I.proof` and `library.proof`.
#[derive(Deserialize, Serialize)]
struct Recipe {
    claims: Vec<ClaimRecipe>,
    /// The library's place in the final tree.
    library: Vec<Step>,
}
#[derive(Deserialize, Serialize)]
struct ClaimRecipe {
    items: Vec<WitnessItem>,
    /// The place of the claims before this one.
    earlier: Vec<Step>,
}

fn from_empty(path: &Path, before: Hex) -> Result<()> {
    ensure!(
        before == Hex::empty(),
        "{}: expected a proof from the empty tree",
        path.display()
    );
    Ok(())
}

fn load_claim(path: &Path, verifier: &Verifier) -> Result<Document> {
    let doc = Document::load(path)?;
    ensure!(
        doc.kind == Kind::Claim,
        "{}: expected claim, found {}",
        path.display(),
        doc.kind
    );
    from_empty(path, doc.before)?;
    verifier
        .authenticate(&doc)
        .wrap_err_with(|| format!("authenticate {}", path.display()))?;
    Ok(doc)
}

/// Attach the theorems that `export` leaves unproved and the claims open.
pub fn attach(
    library: &Path,
    claims: &[PathBuf],
    export: &Path,
    bases: &[PathBuf],
    work: &Path,
    output: &Path,
) -> Result<Document> {
    let inputs = [library, export].into_iter();
    let others = claims.iter().chain(bases).map(PathBuf::as_path);
    wire::distinct_output(output, inputs.chain(others))?;
    Budget {
        rows: 1,
        memory_mib: MEMORY_MIB,
    }
    .validate()?;
    let verifier = Verifier::local()?;
    let base = Proven::load_protected(library, bases, output, &verifier)?;
    from_empty(library, base.before)?;
    let omitted = Export::read(std::io::BufReader::new(wire::open_input(export)?))
        .wrap_err_with(|| format!("read {}", export.display()))?
        .omitted_theorems()?;
    let wanted: HashMap<_, _> = omitted
        .iter()
        .map(|t| ((t.address, t.info), t.spelling.as_str()))
        .collect();

    let mut records = vec![
        Record::header(Kind::Publication, Hex::empty(), Hex::empty()),
        Record::Base { root: base.after },
    ];
    let mut sets = Sets::default();
    let mut seen = HashSet::new();
    let mut recipe = Recipe {
        claims: Vec::new(),
        library: Vec::new(),
    };
    let mut proofs = Vec::new();
    let mut attached: Option<h::Digest> = None;
    for (i, path) in claims.iter().enumerate() {
        let claim = load_claim(path, &verifier)?;
        let mut leaves = Vec::new();
        let mut renamed = None;
        for opening in claim.openings() {
            let Some(name) = wanted.get(&(opening.address, opening.info)) else {
                // The info of a theorem is its statement without its name.
                if opening.decl[0].0 == h::tag::ADDR_THM {
                    renamed = renamed.or(omitted.iter().find(|t| t.info == opening.info));
                }
                continue;
            };
            if !seen.insert(opening.core) {
                continue;
            }
            let set = sets.intern(opening.axioms, &mut records);
            let record = Record::Leaf {
                name: (*name).to_owned(),
                address: opening.address,
                info: opening.info,
                decl: opening.decl.clone(),
                set,
            };
            leaves.push((h::leaf(&opening.core.digest()), opening.path, record));
        }
        if let (true, Some(theorem)) = (leaves.is_empty(), renamed) {
            eyre::bail!(
                "{} proves the statement of {:?} under another name. If the theorem was renamed, export it under the old name without a proof and prove {:?} from it",
                path.display(),
                theorem.spelling,
                theorem.spelling
            );
        }
        ensure!(
            !leaves.is_empty(),
            "{} proves no further theorem whose proof the export leaves out",
            path.display()
        );
        // The canonical tree over the leaves. Placeholders for other parts go to its left.
        let mut items = Vec::new();
        for token in canonical_postorder(leaves.len()) {
            let Some(leaf) = token else {
                items.push(WitnessItem::Branch);
                records.push(Record::Node {});
                continue;
            };
            let (root, path, record) = &leaves[leaf];
            items.push(WitnessItem::Open {
                root: (*root).into(),
                path: path
                    .iter()
                    .map(|step| Step {
                        sibling: h::to_u32s(&step.1.digest()),
                        current_on_right: step.0 == 1,
                    })
                    .collect(),
            });
            records.push(record.clone());
        }
        let digests: Vec<_> = leaves.iter().map(|(root, ..)| *root).collect();
        let own = h::leaf_tree(&digests);
        let mut earlier = Vec::new();
        let place = |items: &mut Vec<WitnessItem>| {
            items.insert(0, WitnessItem::Empty);
            items.push(WitnessItem::Branch);
        };
        let tree = match attached {
            None => own,
            Some(before) => {
                place(&mut items);
                records.push(Record::Node {});
                earlier.push(Step {
                    sibling: h::to_u32s(&own),
                    current_on_right: false,
                });
                h::node(&before, &own)
            }
        };
        if i + 1 == claims.len() {
            place(&mut items);
            if attached.is_some() {
                earlier.push(Step {
                    sibling: h::to_u32s(&h::empty()),
                    current_on_right: true,
                });
            }
        }
        attached = Some(tree);
        recipe.claims.push(ClaimRecipe { items, earlier });
        proofs.push(claim.proof_bytes()?.to_vec());
    }
    let attached = attached.ok_or_else(|| eyre!("no claim to attach"))?;
    recipe.library.push(Step {
        sibling: h::to_u32s(&attached),
        current_on_right: false,
    });
    records.push(Record::Node {});
    let after = h::node(&base.after.digest(), &attached);
    records[0] = Record::header(Kind::Publication, Hex::empty(), after.into());

    let scratch = Scratch::create(work, "attach")?;
    let run = scratch.path();
    let lock = lock_run(run)?;
    let store = |name: &str, bytes: &[u8]| publish(&run.join(name), |w| Ok(w.write_all(bytes)?));
    store("library.proof", &base.proof)?;
    drop(base);
    for (i, bytes) in proofs.iter().enumerate() {
        store(&format!("claim-{i}.proof"), bytes)?;
    }
    store("recipe.json", &serde_json::to_vec(&recipe)?)?;
    let executable = format!("/proc/{}/exe", std::process::id());
    Scopes::new(Path::new(&executable), library, run, &lock)?
        .launch("attach", 0, MEMORY_MIB, None, None)?;
    records.push(Record::proof(&fs::read(run.join("attached.proof"))?));
    let out = Document::from_records(records)?;
    verifier
        .authenticate(&out)
        .wrap_err("authenticate the attached publication")?;
    Ok(out)
}

/// The canonical tree over `n` leaves in postorder: the index of a leaf, or `None` for a branch.
fn canonical_postorder(n: usize) -> Vec<Option<usize>> {
    fn visit(from: usize, n: usize, out: &mut Vec<Option<usize>>) {
        if n == 1 {
            out.push(Some(from));
            return;
        }
        let left = h::largest_power_of_two_below(n);
        visit(from, left, out);
        visit(from + left, n - left, out);
        out.push(None);
    }
    let mut out = Vec::new();
    visit(0, n, &mut out);
    out
}

pub(crate) fn worker(run: &Path, timings: &Job) -> Result<bool> {
    let recipe = timings.measure("descriptor_read", || -> Result<Recipe> {
        Ok(serde_json::from_slice(&fs::read(run.join("recipe.json"))?)?)
    })?;
    let (first, recursive) = timings.measure("keygen", vlean_join::generate_keys)?;
    let vk = first.proving_key().get_vk();
    let read = |name: &str| timings.measure("input_read", || proof(&vk, &run.join(name)));
    let prove = |children: &[Proof<SC>], mode: Mode<'_>| {
        let ctx = timings.measure("trace", || recursive.proving_ctx(children, mode))?;
        timings.measure("prove", || recursive.prove_ctx(ctx))
    };
    let mut attached: Option<Proof<SC>> = None;
    for (i, claim) in recipe.claims.iter().enumerate() {
        let child = read(&format!("claim-{i}.proof"))?;
        let own = WitnessItem::with_items(&claim.items, |items| {
            prove(&[child], Mode::Rearrange(items))
        })?;
        attached = Some(match attached {
            None => own,
            Some(before) => prove(&[own, before], Mode::Replace(&levels(&claim.earlier)?))?,
        });
    }
    let attached = attached.ok_or_else(|| eyre!("no claim to attach"))?;
    let mut library = read("library.proof")?;
    if library.public_values[0][0].as_canonical_u32() == 1 {
        // Both children of a join come from the recursive layer.
        library = prove(&[library], Mode::Replace(&[]))?;
    }
    let result = prove(
        &[attached, library],
        Mode::Replace(&levels(&recipe.library)?),
    )?;
    timings.measure("output_write", || {
        publish(&run.join("attached.proof"), |w| {
            Ok(w.write_all(&result.encode_to_vec()?)?)
        })
    })?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_postorder_folds_to_the_canonical_tree() -> Result<()> {
        for n in (1..=20).chain([257, 1000]) {
            let leaves: Vec<_> = (0..n)
                .map(|i| h::name_num(&h::name_anon(), &i.to_string()))
                .collect::<std::result::Result<_, _>>()?;
            let mut stack = Vec::new();
            for token in canonical_postorder(n) {
                let node = match token {
                    Some(leaf) => (leaves[leaf], 0),
                    None => {
                        let (right, r) = stack.pop().unwrap();
                        let (left, l): (h::Digest, u32) = stack.pop().unwrap();
                        (h::node(&left, &right), 1 + l.max(r))
                    }
                };
                stack.push(node);
            }
            assert_eq!(stack.len(), 1);
            assert_eq!(stack[0].0, h::leaf_tree(&leaves), "{n}");
            assert_eq!(stack[0].1, n.next_power_of_two().ilog2(), "{n}");
        }
        Ok(())
    }
}
