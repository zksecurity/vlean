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
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
};
use vlean_hash as h;
use vlean_verify::{
    bundle::{select, AxiomSet, Bundle, Entry, Node, Roots, Statement, MAX_STATEMENTS},
    wire::{self, Document, Hex, Kind, Record, Selector},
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

/// The entries that a publication assumes, if it does not start at the empty tree. They are leaves
/// of the layer that `vlean attach` wrote, the lowest one that starts at `before`.
fn assumptions(
    publication: &Path,
    bases: &[PathBuf],
    before: Hex,
    output: &Path,
) -> Result<Vec<Entry>> {
    if before == Hex::empty() {
        return Ok(Vec::new());
    }
    let load = |path: &Path| -> Result<Option<Document>> {
        let mut header = String::new();
        BufReader::new(wire::open_input(path)?).read_line(&mut header)?;
        match serde_json::from_str(&header)? {
            Record::Header { before: other, .. } if other != before => Ok(None),
            _ => Document::load(path).map(Some),
        }
    };
    let mut layer = Document::load(publication)?;
    let mut path = publication.to_owned();
    let mut warned = HashSet::new();
    loop {
        let base = layer.records().iter().find_map(|record| match record {
            Record::Base { root } => Some(*root),
            _ => None,
        });
        let Some(base) = base else { break };
        let (found, below) = wire::resolve(&path, base, bases, &mut warned, load)?;
        wire::distinct_output(output, std::iter::once(found.as_path()))?;
        let Some(below) = below else { break };
        (path, layer) = (found, below);
    }
    ensure!(
        layer.kind == Kind::Publication,
        "{} is no publication",
        path.display()
    );
    let mut entries = Vec::new();
    for record in layer.records() {
        if let Record::Leaf {
            address, info, set, ..
        } = record
        {
            // Attached theorems of other claims can have other axioms.
            entries.push(
                AxiomSet::from_addresses(layer.axioms(*set))
                    .ok()
                    .map(|axioms| Entry {
                        address: *address,
                        info: *info,
                        axioms,
                    }),
            );
        }
    }
    // The assumptions are its last leaves.
    let mut found = Vec::new();
    while let Some(Some(entry)) = entries.pop() {
        found.insert(0, entry);
        if Roots::new(&found, []).before == before {
            return Ok(found);
        }
    }
    None.ok_or_eyre(format!(
        "{} starts at {before}, which is not from vlean attach",
        publication.display()
    ))
}
