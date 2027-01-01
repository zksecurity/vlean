//! Make a claim of version 3 from a publication.
//!
//! The join circuit first proves the step from the publication's `before` to the canonical tree
//! over the selected theorems alone, whatever their places were. The proof of the claim then hides
//! this one.
use crate::{
    attach::canonical_postorder,
    pipeline::{lock_run, publish, Scopes},
    rearrange::{Scratch, WitnessItem, MAX_OPENING_DEPTH},
    Budget, Step,
};
use eyre::{ensure, OptionExt, Result, WrapErr};
use std::{
    collections::HashSet,
    fs,
    io::Write,
    path::{Path, PathBuf},
};
use vlean_hash as h;
use vlean_verify::{
    bundle::{select, AxiomSet, Bundle, Entry, Node, Statement, MAX_ASSUMPTIONS, MAX_STATEMENTS},
    wire::{self, Document, Hex, Record, Selector},
    ExportName, Verifier,
};

const MEMORY_MIB: u64 = 10240;

pub struct Request<'a> {
    pub publication: &'a Path,
    pub selectors: &'a [Selector],
    pub names: &'a [ExportName],
    /// The axioms that the claim permits for every theorem.
    pub permitted: AxiomSet,
    /// Claims of version 3 that state what the publication assumes.
    pub claims: &'a [PathBuf],
    pub bases: &'a [PathBuf],
    pub work: &'a Path,
    pub output: &'a Path,
}

/// What the proof of a node is made from.
#[cfg_attr(not(feature = "clear-release"), expect(dead_code))]
struct Witness<'a> {
    assumptions: &'a [Entry],
    statements: &'a [Statement],
    /// The axioms that each statement uses.
    exact: &'a [AxiomSet],
    /// A join proof from the first root to the tree over the statements with these axioms.
    joined: &'a [u8],
}

const CAN_PROVE: bool = cfg!(feature = "clear-release");

/// What the proofs of this build are worth.
pub const NOTICE: &str = if cfg!(feature = "clear-release") {
    "This build seals claims for tests only. Their proofs hide nothing: they contain the join proof and the axioms that each theorem uses."
} else {
    "This build has no zero-knowledge prover and cannot seal claims."
};

#[cfg(feature = "clear-release")]
fn prove(witness: &Witness<'_>) -> Result<Node> {
    use vlean_verify::release::clear;
    Node::new(
        clear::NUMBER,
        clear::CODEC,
        witness.assumptions,
        witness.statements,
        &clear::encode(witness.exact, witness.joined),
    )
}

#[cfg(not(feature = "clear-release"))]
fn prove(_: &Witness<'_>) -> Result<Node> {
    unreachable!("checked at the start")
}

pub fn seal(request: &Request<'_>) -> Result<Bundle> {
    let Request {
        publication,
        selectors,
        names,
        permitted,
        claims,
        bases,
        work,
        output,
    } = *request;
    ensure!(
        CAN_PROVE,
        "this build of vlean has no zero-knowledge prover"
    );
    eprintln!("warning: {NOTICE}");
    wire::distinct_output(output, claims.iter().map(PathBuf::as_path))?;
    Budget {
        rows: 1,
        memory_mib: MEMORY_MIB,
    }
    .validate()?;
    let verifier = Verifier::local()?;
    let opened = wire::open_for_output(publication, selectors, names, bases, Some(output))?;
    verifier
        .authenticate(&opened)
        .wrap_err_with(|| format!("authenticate {}", publication.display()))?;

    let (mut statements, mut exact, mut paths) = (Vec::new(), Vec::new(), Vec::new());
    let mut addresses = HashSet::new();
    let named = opened.records().iter().filter_map(|record| match record {
        Record::Opening { name, .. } => Some(name),
        _ => None,
    });
    for (name, opening) in named.zip(opened.openings()) {
        ensure!(
            opening.decl[0].0 == h::tag::ADDR_THM,
            "{name} is not a theorem, and only theorems can be claimed"
        );
        let axioms = AxiomSet::from_addresses(opening.axioms)
            .wrap_err_with(|| format!("{name} uses an axiom that cannot be claimed"))?;
        ensure!(
            axioms.is_subset(permitted),
            "{name} uses the axioms {axioms}, and the claim would permit {permitted}"
        );
        ensure!(
            addresses.insert(opening.address),
            "{name} is selected twice"
        );
        ensure!(
            opening.path.len() <= MAX_OPENING_DEPTH,
            "{name} is {} levels deep, and at most {MAX_OPENING_DEPTH} are possible. Balance the publication with vlean rearrange first",
            opening.path.len()
        );
        exact.push(axioms);
        paths.push(opening.path);
        statements.push(Statement {
            name: name.clone(),
            decl: opening.decl.clone(),
            entry: Entry {
                address: opening.address,
                info: opening.info,
                axioms: permitted,
            },
        });
    }
    ensure!(
        statements.len() <= MAX_STATEMENTS,
        "a claim states at most {MAX_STATEMENTS} theorems"
    );

    let assumptions = assumptions(publication, bases, opened.before, output)?;
    let mut pool = Vec::new();
    let mut references = HashSet::new();
    for path in claims {
        let bundle = Bundle::load(path)?;
        verifier
            .verify_bundle(&bundle)
            .wrap_err_with(|| format!("verify {}", path.display()))?;
        let nodes = bundle.into_nodes().into_iter();
        pool.extend(nodes.filter(|node| references.insert(node.reference())));
    }
    let mut nodes = select(pool, &assumptions)?;
    Bundle::check_size(&nodes, 1, assumptions.len()).wrap_err("the claims given by --with")?;

    let leaves: Vec<_> = statements
        .iter()
        .zip(&exact)
        .map(|(statement, &axioms)| {
            Entry {
                axioms,
                ..statement.entry
            }
            .leaf()
        })
        .collect();
    let items: Vec<_> = canonical_postorder(leaves.len())
        .into_iter()
        .map(|token| match token {
            None => WitnessItem::Branch,
            Some(i) => WitnessItem::Open {
                root: leaves[i].into(),
                path: paths[i]
                    .iter()
                    .map(|step| Step {
                        sibling: h::to_u32s(&step.1.digest()),
                        current_on_right: step.0 == 1,
                    })
                    .collect(),
            },
        })
        .collect();
    let joined = rearrange(publication, work, opened.proof_bytes()?, &items)?;
    verifier.authenticate_roots(opened.before, h::leaf_tree(&leaves).into(), &joined)?;
    nodes.push(prove(&Witness {
        assumptions: &assumptions,
        statements: &statements,
        exact: &exact,
        joined: &joined,
    })?);
    let bundle = Bundle::read(Bundle::new(nodes)?.write().as_bytes())?;
    verifier
        .verify_bundle(&bundle)
        .wrap_err("verify the new claim")?;
    Ok(bundle)
}

fn rearrange(input: &Path, work: &Path, proof: &[u8], items: &[WitnessItem]) -> Result<Vec<u8>> {
    let scratch = Scratch::create(work, "seal")?;
    let run = scratch.path();
    let lock = lock_run(run)?;
    publish(&run.join("input.proof"), |w| Ok(w.write_all(proof)?))?;
    publish(&run.join("items.json"), |w| {
        Ok(serde_json::to_writer(w, items)?)
    })?;
    let executable = format!("/proc/{}/exe", std::process::id());
    Scopes::new(Path::new(&executable), input, run, &lock)?.launch(
        "rearrange",
        0,
        MEMORY_MIB,
        None,
        None,
    )?;
    Ok(fs::read(run.join("rearrange.proof"))?)
}

/// The entries that a publication assumes, if it does not start at the empty tree. They are the last
/// leaves of the layer that `vlean attach` wrote, and their tree tells which ones. Other files with
/// the same `after` can start elsewhere, so what the layers start from tells nothing.
fn assumptions(
    publication: &Path,
    bases: &[PathBuf],
    before: Hex,
    output: &Path,
) -> Result<Vec<Entry>> {
    if before == Hex::empty() {
        return Ok(Vec::new());
    }
    wire::search_layers(publication, bases, output, |layer| {
        last_leaves(layer, before)
    })?
    .ok_or_eyre(format!(
        "{} starts at {before}, which is not from vlean attach",
        publication.display()
    ))
}

/// The last leaves of a layer that are the assumptions of a proof from `before`.
fn last_leaves(layer: &Document, before: Hex) -> Option<Vec<Entry>> {
    let leaves = layer.records().iter().rev().filter_map(|record| {
        let Record::Leaf {
            address, info, set, ..
        } = record
        else {
            return None;
        };
        // Attached theorems of other claims can have other axioms.
        Some(
            AxiomSet::from_addresses(layer.axioms(*set))
                .ok()
                .map(|axioms| Entry {
                    address: *address,
                    info: *info,
                    axioms,
                }),
        )
    });
    let mut entries: Vec<Entry> = leaves
        .take(MAX_ASSUMPTIONS)
        .map_while(|entry| entry)
        .collect();
    entries.reverse();
    let digests: Vec<_> = entries.iter().map(Entry::leaf).collect();
    let start = (0..digests.len()).rev().find(|&start| {
        let tree = h::leaf_tree(&digests[start..]);
        Hex::from(h::node(&h::empty(), &tree)) == before
    })?;
    Some(entries.split_off(start))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use vlean_verify::{
        bundle::Roots,
        wire::{Kind, Preimage},
    };

    /// The leaf of an axiom-free theorem with this name.
    fn leaf(name: &str) -> Record {
        let name_hash = h::name_str(&h::name_anon(), name).unwrap();
        let ty = h::expr_sort(&h::level_zero());
        let decl = [
            Preimage(h::tag::ADDR_THM, vec![0], vec![name_hash.into(), ty.into()]),
            Preimage(h::tag::INFO_THM, vec![0], vec![ty.into()]),
        ];
        let [address, info] = [&decl[0], &decl[1]].map(|preimage| {
            let payload: Vec<_> = preimage.2.iter().map(|hash| hash.digest()).collect();
            h::hash_tagged(preimage.0, &preimage.1, &payload)
                .unwrap()
                .into()
        });
        Record::Leaf {
            name: name.into(),
            address,
            info,
            decl,
            set: 0,
        }
    }

    /// The statement of this theorem without axioms.
    pub(crate) fn statement(name: &str) -> Statement {
        let Record::Leaf {
            name,
            address,
            info,
            decl,
            ..
        } = leaf(name)
        else {
            unreachable!()
        };
        let axioms = AxiomSet::NONE;
        Statement {
            name,
            decl,
            entry: Entry {
                address,
                info,
                axioms,
            },
        }
    }

    fn entry(name: &str) -> Entry {
        statement(name).entry
    }

    #[test]
    fn assumptions_are_found_below_files_that_start_elsewhere() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("vlean-assumptions-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let found = (|| {
            let write = |file: &str, before: Hex, base: Hex, names: &[&str]| -> Result<Hex> {
                let digests: Vec<_> = names.iter().map(|name| entry(name).leaf()).collect();
                let after = Hex::from(h::node(&base.digest(), &h::leaf_tree(&digests)));
                let mut records = vec![
                    Record::header(Kind::Publication, before, after),
                    Record::Set {
                        id: 0,
                        axioms: Vec::new(),
                    },
                    Record::Base { root: base },
                ];
                records.extend(
                    canonical_postorder(names.len())
                        .into_iter()
                        .map(|token| token.map_or(Record::Node {}, |i| leaf(names[i]))),
                );
                records.extend([Record::Node {}, Record::proof(b"proof")]);
                Document::from_records(records)?.save(&dir.join(file))?;
                Ok(after)
            };
            // `library` is in no file, and nothing asks for it.
            let library = Hex::from(entry("library").leaf());
            let assumed = [entry("a"), entry("b"), entry("c")];
            let before = Roots::new(&assumed, []).before;
            let attached = write("base.vlean", before, library, &["other", "a", "b", "c"])?;
            // Both files end at the same root, and the one that starts at `attached` comes first.
            let next = write("first-new.vlean", attached, attached, &["first"])?;
            assert_eq!(write("first.vlean", before, attached, &["first"])?, next);
            write("last.vlean", before, next, &["last"])?;
            let last = dir.join("last.vlean");
            let find = |output: &str| assumptions(&last, &[], before, &dir.join(output));
            assert_eq!(find("new.vclaim")?, assumed);
            for input in ["last.vlean", "first-new.vlean", "base.vlean"] {
                let error = find(input).unwrap_err();
                assert!(error.is::<wire::OutputConflict>(), "{input}: {error:#}");
            }
            Ok(())
        })();
        fs::remove_dir_all(&dir)?;
        found
    }
}
