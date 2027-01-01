//! Put the theorems of claims next to a library.
//!
//! A claim of version 2 has a join proof, which becomes a part of the result: from `E → M` and
//! claims `E → R`, prove `E → node(M, C)`, where the leaves of C are theorems that the claims open.
//!
//! A claim of version 3 has no such proof. Its theorems are assumed: with A for the canonical tree
//! over them, prove `node(E, A) → node(M, A)`, or `node(E, A) → node(M, node(C, A))` with claims of
//! both kinds. What is proved on top of it can be sealed together with the claims.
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
    collections::HashSet,
    fs,
    io::Write,
    path::{Path, PathBuf},
};
use vlean_circuit::SC;
use vlean_hash as h;
use vlean_prove::{JoinProver, Mode};
use vlean_verify::{
    bundle::{Bundle, Statement, MAX_ASSUMPTIONS},
    wire::{self, Declaration, Document, Hex, Kind, Record, Sets},
    Export, OmittedTheorem, Verifier,
};

const MEMORY_MIB: u64 = 10240;

/// The openings of a claim to put next to the library, or its statements, by their positions from
/// zero.
pub struct Take {
    pub claim: PathBuf,
    pub positions: Vec<usize>,
}

/// How the worker combines the proofs `claim-I.proof` and `library.proof`.
#[derive(Deserialize, Serialize)]
struct Recipe {
    claims: Vec<ClaimRecipe>,
    /// The library's place next to the claims.
    library: Vec<Step>,
    /// The place of both next to the assumptions.
    assumed: Vec<Step>,
    /// The final shape, if there are claims and assumptions.
    shape: Vec<WitnessItem>,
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

/// A leaf that a claim supplies.
struct Leaf {
    root: h::Digest,
    axioms: Vec<Hex>,
    record: Record,
}

/// The theorems whose proofs the export leaves out.
struct Wanted(Vec<OmittedTheorem>);

impl Wanted {
    /// The leaf of a theorem under the name that the export has for it.
    fn leaf(
        &self,
        claim: &Path,
        position: usize,
        address: Hex,
        info: Hex,
        decl: &Declaration,
        axioms: &[Hex],
    ) -> Result<Leaf> {
        let found = self
            .0
            .iter()
            .find(|t| (t.address, t.info) == (address, info));
        let Some(theorem) = found else {
            // The info of a theorem is its statement without its name.
            let renamed = self
                .0
                .iter()
                .find(|t| t.info == info && decl[0].0 == h::tag::ADDR_THM);
            if let Some(theorem) = renamed {
                eyre::bail!(
                    "{} proves the statement of {:?} under another name. If the theorem was renamed, export it under the old name without a proof and prove {:?} from it",
                    claim.display(),
                    theorem.spelling,
                    theorem.spelling
                );
            }
            eyre::bail!(
                "number {position} of {} is no theorem whose proof the export leaves out",
                claim.display()
            );
        };
        let digests: Vec<_> = axioms.iter().map(|axiom| axiom.digest()).collect();
        let set = h::axiom_set(&digests)?;
        Ok(Leaf {
            root: h::leaf(&h::core(&address.digest(), &info.digest(), &set)),
            axioms: axioms.to_vec(),
            record: Record::Leaf {
                name: theorem.spelling.clone(),
                address,
                info,
                decl: decl.clone(),
                set: 0,
            },
        })
    }
}

/// The records of the canonical tree over some leaves, and its root.
fn canonical(leaves: Vec<Leaf>, sets: &mut Sets, records: &mut Vec<Record>) -> h::Digest {
    let root = h::leaf_tree(&leaves.iter().map(|leaf| leaf.root).collect::<Vec<_>>());
    let order = canonical_postorder(leaves.len());
    let mut leaves = leaves.into_iter();
    for token in order {
        let Some(leaf) = token.and_then(|_| leaves.next()) else {
            records.push(Record::Node {});
            continue;
        };
        let id = sets.intern(&leaf.axioms, records);
        let mut record = leaf.record;
        if let Record::Leaf { set, .. } = &mut record {
            *set = id;
        }
        records.push(record);
    }
    root
}

fn step(sibling: h::Digest, current_on_right: bool) -> Step {
    Step {
        sibling: h::to_u32s(&sibling),
        current_on_right,
    }
}

/// Check that a claim can state what is proved on top of these theorems. Those of claims of version
/// 3 become assumptions.
fn check_assumptions(takes: &[Take]) -> Result<()> {
    let mut assumptions = 0;
    for Take { claim, positions } in takes {
        if wire::is_bundle(claim)? {
            assumptions += positions.len();
        }
    }
    ensure!(
        assumptions <= MAX_ASSUMPTIONS,
        "{assumptions} theorems are taken from sealed claims, and at most {MAX_ASSUMPTIONS} are possible"
    );
    Ok(())
}

/// Attach theorems that `export` leaves unproved and claims prove.
pub fn attach(
    library: &Path,
    takes: &[Take],
    export: &Path,
    bases: &[PathBuf],
    work: &Path,
    output: &Path,
) -> Result<Document> {
    let inputs = [library, export].into_iter();
    let others = takes
        .iter()
        .map(|take| &take.claim)
        .chain(bases)
        .map(PathBuf::as_path);
    wire::distinct_output(output, inputs.chain(others))?;
    check_assumptions(takes)?;
    Budget {
        rows: 1,
        memory_mib: MEMORY_MIB,
    }
    .validate()?;
    let verifier = Verifier::local()?;
    let base = Proven::load_protected(library, bases, output, &verifier)?;
    from_empty(library, base.before)?;
    let wanted = Export::read(std::io::BufReader::new(wire::open_input(export)?))
        .wrap_err_with(|| format!("read {}", export.display()))?
        .omitted_theorems()?;
    let wanted = Wanted(wanted);

    let mut records = vec![
        Record::header(Kind::Publication, Hex::empty(), Hex::empty()),
        Record::Base { root: base.after },
    ];
    let mut sets = Sets::default();
    let mut seen = HashSet::new();
    let mut first = |address: Hex| {
        ensure!(seen.insert(address), "the theorem {address} is taken twice");
        Ok(())
    };
    let mut recipe = Recipe {
        claims: Vec::new(),
        library: Vec::new(),
        assumed: Vec::new(),
        shape: Vec::new(),
    };
    let mut proofs = Vec::new();
    let mut attached: Option<h::Digest> = None;
    let mut assumed = Vec::new();
    for Take {
        claim: path,
        positions,
    } in takes
    {
        ensure!(
            !positions.is_empty(),
            "nothing is taken from {}",
            path.display()
        );
        let missing = |i: usize| eyre!("{} has no number {i}", path.display());
        if wire::is_bundle(path)? {
            let bundle = Bundle::load(path)?;
            let statements = verifier
                .verify_bundle(&bundle)
                .wrap_err_with(|| format!("verify {}", path.display()))?;
            for &i in positions {
                let Statement { decl, entry, .. } = statements.get(i).ok_or_else(|| missing(i))?;
                first(entry.address)?;
                let axioms = entry.axioms.addresses();
                assumed.push((
                    entry.address,
                    wanted.leaf(path, i, entry.address, entry.info, decl, &axioms)?,
                ));
            }
            continue;
        }
        let claim = load_claim(path, &verifier)?;
        let openings: Vec<_> = claim.openings().collect();
        let mut leaves = Vec::new();
        let mut paths = Vec::new();
        for &i in positions {
            let opening = openings.get(i).ok_or_else(|| missing(i))?;
            first(opening.address)?;
            leaves.push(wanted.leaf(
                path,
                i,
                opening.address,
                opening.info,
                opening.decl,
                opening.axioms,
            )?);
            paths.push(opening.path);
        }
        // The canonical tree over the leaves. Placeholders for other parts go to its left.
        let mut items: Vec<_> = canonical_postorder(leaves.len())
            .into_iter()
            .map(|token| match token {
                None => WitnessItem::Branch,
                Some(i) => WitnessItem::Open {
                    root: leaves[i].root.into(),
                    path: paths[i]
                        .iter()
                        .map(|s| step(s.1.digest(), s.0 == 1))
                        .collect(),
                },
            })
            .collect();
        let own = canonical(leaves, &mut sets, &mut records);
        let mut earlier = Vec::new();
        let place = |items: &mut Vec<WitnessItem>| {
            items.insert(0, WitnessItem::Empty);
            items.push(WitnessItem::Branch);
        };
        attached = Some(match attached {
            None => own,
            Some(before) => {
                place(&mut items);
                records.push(Record::Node {});
                earlier.push(step(own, false));
                h::node(&before, &own)
            }
        });
        recipe.claims.push(ClaimRecipe { items, earlier });
        proofs.push(claim.proof_bytes()?.to_vec());
    }
    // The last claim's shape also has the placeholder for the library.
    if let Some(last) = recipe.claims.last_mut() {
        last.items.insert(0, WitnessItem::Empty);
        last.items.push(WitnessItem::Branch);
        if !last.earlier.is_empty() {
            last.earlier.push(step(h::empty(), true));
        }
    }
    let library_root = base.after.digest();
    let mut before = h::empty();
    let mut beside = attached;
    let mut after = library_root;
    if let Some(attached) = attached {
        recipe.library.push(step(attached, false));
        after = h::node(&library_root, &attached);
    }
    if !assumed.is_empty() {
        assumed.sort_by_key(|(address, _)| *address);
        let leaves = assumed.into_iter().map(|(_, leaf)| leaf).collect();
        let tree = canonical(leaves, &mut sets, &mut records);
        before = h::node(&h::empty(), &tree);
        recipe.assumed.push(step(tree, false));
        if let Some(attached) = attached {
            records.push(Record::Node {});
            let open = |root: h::Digest, path| WitnessItem::Open {
                root: root.into(),
                path,
            };
            recipe.shape = vec![
                open(library_root, vec![step(attached, false), step(tree, false)]),
                open(attached, vec![step(library_root, true), step(tree, false)]),
                open(tree, vec![step(after, true)]),
                WitnessItem::Branch,
                WitnessItem::Branch,
            ];
        }
        beside = Some(attached.map_or(tree, |attached| h::node(&attached, &tree)));
    }
    let beside = beside.ok_or_else(|| eyre!("no claim to attach"))?;
    records.push(Record::Node {});
    records[0] = Record::header(
        Kind::Publication,
        before.into(),
        h::node(&library_root, &beside).into(),
    );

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
pub(crate) fn canonical_postorder(n: usize) -> Vec<Option<usize>> {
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
    let mut result = read("library.proof")?;
    if let Some(attached) = attached {
        if result.public_values[0][0].as_canonical_u32() == 1 {
            // Both children of a join come from the recursive layer.
            result = prove(&[result], Mode::Replace(&[]))?;
        }
        result = prove(
            &[attached, result],
            Mode::Replace(&levels(&recipe.library)?),
        )?;
    }
    if !recipe.assumed.is_empty() {
        result = prove(&[result], Mode::Replace(&levels(&recipe.assumed)?))?;
    }
    if !recipe.shape.is_empty() {
        result = WitnessItem::with_items(&recipe.shape, |items| {
            prove(&[result], Mode::Rearrange(items))
        })?;
    }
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
    use vlean_verify::bundle::Node;

    #[test]
    fn more_assumptions_than_a_claim_can_have_are_refused() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("vlean-attach-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let checked = (|| {
            let statement = crate::seal::tests::statement("t");
            let node = Node::new(0, "codec", &[], &[statement], b"proof")?;
            let (sealed, open) = (dir.join("sealed.vclaim"), dir.join("open.vclaim"));
            fs::write(&sealed, Bundle::new(vec![node])?.write())?;
            fs::write(&open, "{}\n")?;
            let take = |claim: &Path, n: usize| Take {
                claim: claim.to_owned(),
                positions: (0..n).collect(),
            };
            let full = || (0..16).map(|_| take(&sealed, 64)).collect::<Vec<_>>();
            check_assumptions(&full())?;
            // The theorems of claims with a join proof are no assumptions.
            let mut more = full();
            more.push(take(&open, 5));
            check_assumptions(&more)?;
            more.push(take(&sealed, 1));
            let error = check_assumptions(&more).unwrap_err().to_string();
            assert!(error.contains("1025") && error.contains("1024"), "{error}");
            Ok(())
        })();
        fs::remove_dir_all(&dir)?;
        checked
    }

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
