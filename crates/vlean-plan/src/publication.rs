//! Apply a join to publications, carrying the expanded entry tree to the result.
use crate::{
    pipeline::{levels, proof, publish},
    tree::{AfterItem, Arena},
    Entry, Manifest, Token,
};
use eyre::{ensure, OptionExt, Result};
use openvm_stark_backend::{codec::Encode, proof::Proof};
use p3_field::PrimeField32;
use std::{collections::HashMap, fs, io::Write, path::Path};
use vlean_hash as h;
use vlean_join::{prehashed::Assumption, Before, Item, Mode};
use vlean_spike::SC;

struct Input {
    manifest: Manifest,
    proof: Proof<SC>,
    root: usize,
}

fn load(dir: &Path, vk: &vlean_join::Vk, arena: &mut Arena) -> Result<Input> {
    let manifest = serde_json::from_slice(&fs::read(dir.join("manifest.json"))?)?;
    let root = arena.read(&manifest)?;
    let proof = proof(vk, &dir.join("final.proof"))?;
    ensure!(
        proof.public_values.get(1).is_some_and(|pv| pv.as_slice()
            == [
                h::from_u32s(manifest.before_root),
                h::from_u32s(manifest.after_root)
            ]
            .concat()),
        "input manifest roots"
    );
    Ok(Input {
        manifest,
        proof,
        root,
    })
}

// A selector is a root-down string of L and R. The empty string selects the root.
fn locate(a: &Arena, mut i: usize, path: &str) -> Result<usize> {
    for ch in path.bytes() {
        let kids = a.nodes[i].children.ok_or_eyre("path crosses a leaf")?;
        i = match ch {
            b'L' => kids[0],
            b'R' => kids[1],
            _ => eyre::bail!("invalid direction"),
        };
    }
    Ok(i)
}

fn replace(a: &mut Arena, root: usize, mut from: usize, mut to: usize) -> usize {
    while from != root {
        let (parent, side) = a.nodes[from].parent.unwrap();
        let mut children = a.nodes[parent].children.unwrap();
        children[side] = to;
        to = a.node(children[0], children[1]);
        from = parent;
    }
    to
}

fn manifest(
    a: &Arena,
    root: usize,
    before: Vec<Token>,
    before_root: crate::Words,
    known: &HashMap<h::Digest, Vec<Entry>>,
) -> Manifest {
    let mut after = vec![];
    let mut batches = vec![];
    let mut work = vec![(root, false)];
    while let Some((i, visited)) = work.pop() {
        let n = &a.nodes[i];
        if visited {
            after.push(AfterItem::Branch)
        } else if let Some(entries) = known.get(&n.digest) {
            after.push(AfterItem::Batch(batches.len()));
            batches.push(entries.clone())
        } else if let Some([l, r]) = n.children {
            work.extend([(i, true), (r, false), (l, false)])
        } else if let Some(e) = &n.entry {
            after.push(AfterItem::Entry(e.clone()))
        } else {
            after.push(AfterItem::Empty)
        }
    }
    Manifest {
        before,
        before_root,
        after: Some(after),
        batches,
        after_root: a.words(root),
        subtrees: vec![],
        library_base: None,
    }
}

// A library built on the whole edited base can retain its original batch positions.
fn mixed_extension(
    a: &Arena,
    left: &Input,
    right: &Input,
    before: &[Token],
) -> Result<Option<Manifest>> {
    if left.manifest.before_root == h::to_u32s(&h::empty())
        || a.nodes[left.root].digest == h::empty()
        || right.manifest.batches.is_empty()
    {
        return Ok(None);
    }
    let mut check = Arena::default();
    let ids = right
        .manifest
        .batches
        .iter()
        .map(|xs| check.batch(xs))
        .collect::<Result<Vec<_>>>()?;
    let lib = check.canonical(&ids);
    let base = &a.nodes[left.root];
    if h::node(&base.digest, &check.nodes[lib].digest) != a.nodes[right.root].digest {
        return Ok(None);
    }
    Ok(Some(Manifest {
        before: before.to_vec(),
        before_root: left.manifest.before_root,
        library_base: Some(a.tokens(left.root)),
        batches: right.manifest.batches.clone(),
        after: None,
        after_root: right.manifest.after_root,
        subtrees: vec![],
    }))
}

pub enum Operation<'a> {
    Lift,
    Embed(&'a Path, &'a str),
    Replace(&'a Path, &'a str),
    Rearrange(Vec<String>),
}

pub fn compose(dir: &Path, out: &Path, op: Operation<'_>) -> Result<()> {
    ensure!(!out.exists(), "composition output already exists");
    let mut a = Arena::default();
    let (first, recursive) = vlean_join::generate_keys()?;
    let vk = first.proving_key().get_vk();
    let left = load(dir, &vk, &mut a)?;
    let mut b = Arena::default();
    let before_id = b.before(&left.manifest)?;
    let mut before = b.tokens(before_id);
    let mut before_root = left.manifest.before_root;
    let flag = left
        .proof
        .public_values
        .first()
        .and_then(|m| m.first())
        .ok_or_eyre("missing proof layer")?;
    let key = match flag.as_canonical_u32() {
        1 | 2 => &recursive,
        _ => eyre::bail!("expected published join"),
    };
    let mut known = HashMap::new();
    let mut remember = |m: &Manifest| -> Result<()> {
        for xs in &m.batches {
            let mut a = Arena::default();
            let r = a.batch(xs)?;
            known.insert(a.nodes[r].digest, xs.clone());
        }
        Ok(())
    };
    remember(&left.manifest)?;
    let mut retained_library = None;
    let (root, proof) = match op {
        Operation::Lift => (left.root, key.prove(&[left.proof], Mode::Replace(&[]))?),
        Operation::Embed(context, path) => {
            let context: Manifest = serde_json::from_slice(&fs::read(context)?)?;
            remember(&context)?;
            let outer = a.read(&context)?;
            let from = locate(&a, outer, path)?;
            ensure!(
                a.words(from) == left.manifest.before_root,
                "replacement before root"
            );
            let path = levels(&a.path(from, outer)?)?;
            before = a.tokens(outer);
            before_root = a.words(outer);
            let root = replace(&mut a, outer, from, left.root);
            (root, key.prove(&[left.proof], Mode::Replace(&path))?)
        }
        Operation::Replace(right, path) => {
            let right = load(right, &vk, &mut a)?;
            remember(&right.manifest)?;
            let from = locate(&a, left.root, path)?;
            ensure!(
                a.words(from) == right.manifest.before_root,
                "replacement before root"
            );
            if path.is_empty() {
                retained_library = mixed_extension(&a, &left, &right, &before)?;
            }
            let path = levels(&a.path(from, left.root)?)?;
            let root = replace(&mut a, left.root, from, right.root);
            (
                root,
                key.prove(&[left.proof, right.proof], Mode::Replace(&path))?,
            )
        }
        Operation::Rearrange(tokens) => {
            let mut stack = vec![];
            let mut opened = vec![];
            let mut paths = vec![];
            for token in &tokens {
                match token.as_str() {
                    "empty" => stack.push(a.empty()),
                    "branch" => {
                        let r = stack.pop().ok_or_eyre("missing right item")?;
                        let l = stack.pop().ok_or_eyre("missing left item")?;
                        stack.push(a.node(l, r))
                    }
                    path => {
                        let i = locate(&a, left.root, path)?;
                        opened.push(a.nodes[i].digest);
                        paths.push(levels(&a.path(i, left.root)?)?);
                        // Duplicate occurrences need independent parent pointers.
                        let copy = a.decode(&a.tokens(i), &[])?;
                        stack.push(copy);
                    }
                }
            }
            ensure!(stack.len() == 1, "incomplete rearrangement");
            let mut openings = opened.iter().zip(&paths);
            let items = tokens
                .iter()
                .map(|s| match s.as_str() {
                    "branch" => Item::Branch,
                    "empty" => Item::Empty,
                    _ => {
                        let (x, p) = openings.next().unwrap();
                        Item::Open(*x, p)
                    }
                })
                .collect::<Vec<_>>();
            (stack[0], key.prove(&[left.proof], Mode::Rearrange(&items))?)
        }
    };
    let m = retained_library.unwrap_or_else(|| manifest(&a, root, before, before_root, &known));
    Arena::default().read(&m)?;
    let assumptions = m
        .before
        .iter()
        .map(|t| {
            Ok(match t {
                Token::Entry(e) => Assumption::Entry {
                    address: crate::tree::digest(e.address)?,
                    info: crate::tree::digest(e.info)?,
                    axiom_set: h::axiom_set(
                        &e.axioms
                            .iter()
                            .copied()
                            .map(crate::tree::digest)
                            .collect::<Result<Vec<_>>>()?,
                    )?,
                },
                Token::Empty => Assumption::Empty,
                Token::Branch => Assumption::Branch,
                Token::Subtree(_) => unreachable!(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    vlean_join::verify_root(
        &first,
        &recursive,
        &proof,
        Before::Assumptions(&assumptions),
        a.nodes[root].digest,
    )?;
    let filename = out
        .file_name()
        .ok_or_eyre("missing publication directory name")?;
    let mut staged_name = filename.to_owned();
    staged_name.push(format!(".partial-{}", std::process::id()));
    let staged = out.with_file_name(staged_name);
    fs::create_dir(&staged)?;
    publish(&staged.join("final.proof"), |w| {
        Ok(w.write_all(&proof.encode_to_vec()?)?)
    })?;
    publish(&staged.join("manifest.json"), |w| {
        Ok(serde_json::to_writer(w, &m)?)
    })?;
    Ok(fs::rename(staged, out)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn embed_edits_only_the_selected_occurrence() -> Result<()> {
        let mut a = Arena::default();
        let filler = a.empty();
        let slot = a.empty();
        let old = a.node(filler, slot);
        let replacement = a.leaf(&Entry {
            name: "T".into(),
            address: [1; 8],
            info: [2; 8],
            axioms: vec![],
        })?;
        let from = locate(&a, old, "R")?;
        assert!(locate(&a, old, "RR").is_err());
        let edited = replace(&mut a, old, from, replacement);
        let m = manifest(&a, edited, a.tokens(old), a.words(old), &HashMap::new());
        let mut consumer = Arena::default();
        let root = consumer.read(&m)?;
        assert_eq!(
            consumer.words(root),
            h::to_u32s(&h::node(&h::empty(), &a.nodes[replacement].digest))
        );
        assert!(m.leaf_opening(0)?.1[0].current_on_right);
        Ok(())
    }
}

/// Serialize a finished run, retaining its nonempty before tree by reference.
pub fn write_publication(
    manifest: &Manifest,
    proof: &[u8],
    export: &vlean_verify::Export,
    out: &Path,
) -> Result<()> {
    use vlean_verify::wire::{Document, Record};
    let mut records = layout_records(manifest, export, None, true)?;
    records.push(Record::proof(proof));
    let doc = Document::from_records(records)?;
    vlean_verify::Verifier::local()?.authenticate(&doc)?;
    doc.save(out)
}

/// Encode planned leaves with their public preimages before proof generation.
pub fn after_list(
    manifest: &Manifest,
    export: &vlean_verify::Export,
    base: Option<&vlean_verify::wire::Document>,
) -> Result<vlean_verify::wire::Document> {
    vlean_verify::wire::Document::from_records(layout_records(manifest, export, base, false)?)
}

fn layout_records(
    manifest: &Manifest,
    export: &vlean_verify::Export,
    base: Option<&vlean_verify::wire::Document>,
    publication: bool,
) -> Result<Vec<vlean_verify::wire::Record>> {
    use vlean_verify::wire::{Hex, Kind, Record, Sets};
    let mut a = Arena::default();
    let root = a.read(manifest)?;
    let before = Hex::from(crate::tree::digest(manifest.before_root)?);
    let mut records = vec![Record::header(
        if publication {
            Kind::Publication
        } else {
            Kind::List
        },
        if publication { before } else { Hex::empty() },
        a.nodes[root].digest.into(),
    )];
    let mut sets = Sets::default();
    let mut decls = vlean_verify::DeclarationIndex::new(export);
    if !publication {
        if let Some(doc) = base.filter(|_| before != Hex::empty()) {
            ensure!(
                doc.kind == Kind::List && doc.after == before,
                "initial layout mismatch"
            );
            let mut mapping = Vec::new();
            for record in &doc.records()[1..] {
                match record {
                    Record::Set { axioms, .. } => mapping.push(sets.intern(axioms, &mut records)),
                    Record::Leaf { .. } => {
                        let mut record = record.clone();
                        if let Record::Leaf { set, .. } = &mut record {
                            *set = mapping[*set];
                        }
                        records.push(record);
                    }
                    other => records.push(other.clone()),
                }
            }
        }
        if manifest.batches.is_empty() {
            return Ok(records);
        }
    }
    let subtree = if before != Hex::empty() {
        let [base, new] = a.nodes[root]
            .children
            .ok_or_eyre("missing extension root")?;
        ensure!(
            a.nodes[base].digest == before.digest(),
            "extension base mismatch"
        );
        if publication {
            records.push(Record::Base { root: before });
        }
        new
    } else {
        root
    };
    for token in a.tokens(subtree) {
        let record = match token {
            Token::Entry(e) => {
                let address = Hex::from(crate::tree::digest(e.address)?);
                let info = Hex::from(crate::tree::digest(e.info)?);
                let decl = decls.opening(&e.name, address, info)?;
                let axioms = e
                    .axioms
                    .into_iter()
                    .map(|x| Ok(Hex::from(crate::tree::digest(x)?)))
                    .collect::<Result<Vec<_>>>()?;
                let set = sets.intern(&axioms, &mut records);
                Record::Leaf {
                    name: e.name,
                    address,
                    info,
                    decl,
                    set,
                }
            }
            Token::Empty => Record::Empty {},
            Token::Branch => Record::Node {},
            Token::Subtree(_) => eyre::bail!("unexpanded local subtree"),
        };
        records.push(record)
    }
    if before != Hex::empty() {
        records.push(Record::Node {});
    }
    Ok(records)
}
