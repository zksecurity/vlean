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
#[cfg_attr(
    not(any(feature = "clear-release", feature = "draft-release")),
    expect(dead_code)
)]
struct Witness<'a> {
    assumptions: &'a [Entry],
    statements: &'a [Statement],
    /// The axioms that each statement uses.
    exact: &'a [AxiomSet],
    /// A join proof from the first root to the tree over the statements with these axioms.
    joined: &'a [u8],
}

const CAN_PROVE: bool = cfg!(any(feature = "clear-release", feature = "draft-release"));

/// What the proofs of this build are worth.
pub const NOTICE: &str = if cfg!(feature = "draft-release") {
    "This build seals claims with a zero-knowledge proof system that has not been reviewed. Do not rely on its proofs, or on what they hide."
} else if cfg!(feature = "clear-release") {
    "This build seals claims for tests only. Their proofs hide nothing: they contain the join proof and the axioms that each theorem uses."
} else {
    "This build has no zero-knowledge prover and cannot seal claims."
};

#[cfg(all(feature = "clear-release", not(feature = "draft-release")))]
fn prove(_: &Request<'_>, witness: &Witness<'_>) -> Result<Node> {
    use vlean_verify::release::clear;
    Node::new(
        clear::NUMBER,
        clear::CODEC,
        witness.assumptions,
        witness.statements,
        &clear::encode(witness.exact, witness.joined),
    )
}

#[cfg(not(any(feature = "clear-release", feature = "draft-release")))]
fn prove(_: &Request<'_>, _: &Witness<'_>) -> Result<Node> {
    unreachable!("checked at the start")
}

#[cfg(feature = "draft-release")]
use z0::prove;

/// Proofs of the circuit Z0, made in a scope of their own.
#[cfg(feature = "draft-release")]
pub(crate) mod z0 {
    use super::*;
    use crate::{pipeline::proof, timing::Job};
    use serde::{Deserialize, Serialize};
    use vlean_prove::z0::{normalize, tables, Item, Theorem};
    use vlean_verify::release::z0::{CODEC, NUMBER};
    use vlean_z0::{Engine, Z0};

    /// What the worker needs to know of a statement.
    #[derive(Deserialize, Serialize)]
    struct Selected {
        universes: u64,
        name: Hex,
        ty: Hex,
        incoming: u8,
        permitted: u8,
    }

    pub(super) fn prove(request: &Request<'_>, witness: &Witness<'_>) -> Result<Node> {
        let selected: Vec<_> = witness
            .statements
            .iter()
            .zip(witness.exact)
            .map(|(statement, exact)| {
                let address = &statement.decl[0];
                Selected {
                    universes: address.1[0],
                    name: address.2[0],
                    ty: address.2[1],
                    incoming: exact.bits(),
                    permitted: statement.entry.axioms.bits(),
                }
            })
            .collect();
        let bytes = in_scope(
            request,
            "z0",
            &[
                ("joined.proof", witness.joined.to_vec()),
                ("theorems.json", serde_json::to_vec(&selected)?),
            ],
            "z0.proof",
        )?;
        let Witness {
            assumptions,
            statements,
            ..
        } = witness;
        Node::new(NUMBER, CODEC, assumptions, statements, &bytes)
    }

    pub(crate) fn worker(run: &Path, timings: &Job) -> Result<bool> {
        let selected = timings.measure("descriptor_read", || -> Result<Vec<Selected>> {
            Ok(serde_json::from_slice(&fs::read(
                run.join("theorems.json"),
            )?)?)
        })?;
        let items: Vec<_> = canonical_postorder(selected.len())
            .into_iter()
            .map(|token| match token {
                None => Item::Branch,
                Some(i) => Item::Theorem(Theorem {
                    universes: selected[i].universes,
                    name: selected[i].name.digest(),
                    ty: selected[i].ty.digest(),
                    incoming: selected[i].incoming,
                    permitted: selected[i].permitted,
                }),
            })
            .collect();
        let axioms = AxiomSet::ALL.addresses();
        let axioms = [0, 1, 2].map(|i: usize| axioms[i].digest());
        let (first, recursive) = timings.measure("keygen", vlean_join::generate_keys)?;
        let vk = first.proving_key().get_vk();
        let joined = timings.measure("input_read", || proof(&vk, &run.join("joined.proof")))?;
        let joined = timings.measure("prove", || normalize(&recursive, joined))?;
        let (z0, key) = timings.measure("keygen", || -> Result<_> {
            let z0 = Z0::new(&first, &recursive, axioms)?;
            let (key, _) = vlean_z0::System::keygen(&z0.circuit)?;
            Ok((z0, key))
        })?;
        let tables = timings.measure("trace", || tables(&z0, &joined, &items))?;
        let bytes = timings.measure("prove", || vlean_z0::System::prove(&key, tables))?;
        timings.measure("output_write", || {
            publish(&run.join("z0.proof"), |w| Ok(w.write_all(&bytes)?))
        })?;
        Ok(true)
    }
}

pub fn seal(request: &Request<'_>) -> Result<Bundle> {
    let Request {
        publication,
        selectors,
        names,
        permitted,
        claims,
        bases,
        output,
        ..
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
    let joined = in_scope(
        request,
        "rearrange",
        &[
            ("input.proof", opened.proof_bytes()?.to_vec()),
            ("items.json", serde_json::to_vec(&items)?),
        ],
        "rearrange.proof",
    )?;
    verifier.authenticate_roots(opened.before, h::leaf_tree(&leaves).into(), &joined)?;
    nodes.push(prove(
        request,
        &Witness {
            assumptions: &assumptions,
            statements: &statements,
            exact: &exact,
            joined: &joined,
        },
    )?);
    let bundle = Bundle::read(Bundle::new(nodes)?.write().as_bytes())?;
    verifier
        .verify_bundle(&bundle)
        .wrap_err("verify the new claim")?;
    Ok(bundle)
}

/// Run a worker's stage with these input files, and read its result.
fn in_scope(
    request: &Request<'_>,
    stage: &str,
    files: &[(&str, Vec<u8>)],
    result: &str,
) -> Result<Vec<u8>> {
    let scratch = Scratch::create(request.work, "seal")?;
    let run = scratch.path();
    let lock = lock_run(run)?;
    for (name, bytes) in files {
        publish(&run.join(name), |w| Ok(w.write_all(bytes)?))?;
    }
    let executable = format!("/proc/{}/exe", std::process::id());
    Scopes::new(Path::new(&executable), request.publication, run, &lock)?
        .launch(stage, 0, MEMORY_MIB, None, None)?;
    Ok(fs::read(run.join(result))?)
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
