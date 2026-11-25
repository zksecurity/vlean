use super::*;
use crate::{Export, Verifier};
use openvm_stark_backend::proof::Proof;
use serde::Serialize;
use std::path::PathBuf;

/// Only inspect a candidate's header until its kind and root match.
fn resolve(from: &Path, wanted: Hex, bases: &[PathBuf]) -> Result<(PathBuf, Document)> {
    let parent = from
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let candidate = |p: &Path| -> Result<Option<Document>> {
        let mut r = BufReader::new(fs::File::open(p)?);
        let mut line = String::new();
        r.read_line(&mut line)?;
        if matches!(serde_json::from_str::<Record>(&line),Ok(Record::Header{kind:Kind::Publication|Kind::List,after,..}) if after==wanted)
        {
            return Ok(Some(Document::load(p)?));
        }
        Ok(None)
    };
    for p in bases {
        if let Some(doc) = candidate(p)? {
            return Ok((p.clone(), doc));
        }
    }
    let mut siblings = Vec::new();
    for entry in fs::read_dir(parent)? {
        let p = entry?.path();
        if matches!(
            p.extension().and_then(|s| s.to_str()),
            Some("vlean" | "vlist")
        ) && p.is_file()
        {
            siblings.push(p)
        }
    }
    siblings.sort();
    for p in siblings {
        if let Ok(Some(doc)) = candidate(&p) {
            return Ok((p, doc));
        }
    }
    bail!("unresolved base {wanted}")
}
struct LayerChain<'a> {
    layers: Vec<(PathBuf, Document)>,
    seen: HashSet<Hex>,
    bases: &'a [PathBuf],
}
impl<'a> LayerChain<'a> {
    fn new(path: &Path, doc: Document, bases: &'a [PathBuf]) -> Self {
        Self {
            seen: HashSet::from([doc.after]),
            layers: vec![(path.to_owned(), doc)],
            bases,
        }
    }
    fn extend(&mut self) -> Result<bool> {
        let (path, d) = self.layers.last().unwrap();
        let Some(id) = d.layout.base else {
            return Ok(false);
        };
        let root = d.layout.nodes[id].hash;
        ensure!(self.seen.insert(root), "cyclic base {root}");
        self.layers.push(resolve(path, root, self.bases)?);
        Ok(true)
    }
    fn premises(
        mut self,
        mut export: Option<&mut crate::export::Resolver>,
    ) -> Result<Vec<Premise>> {
        while self.extend()? {}
        let mut entries = vec![];
        for (_, d) in self.layers.into_iter().rev() {
            for (idx, ..) in d.layout.leaves.iter().copied() {
                let Record::Leaf {
                    name,
                    address,
                    info,
                    set,
                    ..
                } = &d.records[idx]
                else {
                    unreachable!()
                };
                if let Some(ref mut e) = export {
                    e.check_interface(name, address.digest(), info.digest())?;
                }
                entries.push(Premise {
                    address: *address,
                    info: *info,
                    axioms: d.axioms(*set).to_vec(),
                });
            }
        }
        Ok(entries)
    }
}
#[derive(Clone, Debug)]
pub enum Selector {
    Name(String),
    Core(Hex),
}
impl std::str::FromStr for Selector {
    type Err = eyre::Report;
    fn from_str(s: &str) -> Result<Self> {
        Ok(match s.strip_prefix("core=") {
            Some(d) => Self::Core(d.parse()?),
            None => Self::Name(s.into()),
        })
    }
}
pub fn open(publication: &Path, selectors: &[Selector], bases: &[PathBuf]) -> Result<Document> {
    let doc = Document::load(publication)?;
    ensure!(doc.kind == Kind::Publication, "expected publication");
    let mut records = vec![Record::header(Kind::Claim, doc.before, doc.after)];
    let mut layers = LayerChain::new(publication, doc, bases);
    let mut sets = Sets::default();
    for selector in selectors {
        let mut i = 0;
        loop {
            let d = &layers.layers[i].1;
            let mut found = None;
            for &(idx, node, hash) in &d.layout.leaves {
                let Record::Leaf { name, .. } = &d.records[idx] else {
                    unreachable!()
                };
                if match selector {
                    Selector::Name(s) => name == s,
                    Selector::Core(c) => *c == hash,
                } {
                    if let Some((_, _, prev)) = found {
                        ensure!(prev == hash, "ambiguous selector {selector:?}, use core=H")
                    } else {
                        found = Some((idx, node, hash))
                    }
                }
            }
            if let Some((idx, node, _)) = found {
                let Record::Leaf {
                    address,
                    info,
                    decl,
                    set,
                    ..
                } = &d.records[idx]
                else {
                    unreachable!()
                };
                let mut path = d.layout.path(node);
                for (_, ancestor) in layers.layers[..i].iter().rev() {
                    path.extend(ancestor.layout.path(ancestor.layout.base.unwrap()))
                }
                let set = sets.intern(d.axioms(*set), &mut records);
                records.push(Record::Opening {
                    address: *address,
                    info: *info,
                    decl: decl.clone(),
                    set,
                    path,
                });
                break;
            }
            i += 1;
            if i == layers.layers.len() {
                ensure!(layers.extend()?, "missing selector {selector:?}")
            }
        }
    }
    records.push(layers.layers[0].1.records.last().unwrap().clone());
    Document::from_records(records)
}
#[derive(Default)]
pub struct Options {
    pub initial: Option<PathBuf>,
    pub strict: Option<(PathBuf, PathBuf)>,
    pub bases: Vec<PathBuf>,
    pub addresses: Vec<Hex>,
    pub allow: Option<Vec<Hex>>,
}
#[derive(Serialize)]
pub struct Premise {
    pub address: Hex,
    pub info: Hex,
    pub axioms: Vec<Hex>,
}
#[derive(Serialize)]
pub struct Initial {
    pub basis: &'static str,
    pub trusted: Vec<Premise>,
}
#[derive(Serialize)]
pub struct Verdict {
    pub result: &'static str,
    pub before: Hex,
    pub after: Hex,
    pub initial: Initial,
    pub proven: Vec<Premise>,
}

impl Verifier {
    pub fn authenticate(&self, doc: &Document) -> Result<()> {
        let bytes = doc.proof.as_deref().ok_or_eyre("missing proof")?;
        let vk = self.first.proving_key().get_vk();
        let proof = Proof::<vlean_spike::SC>::decode_from_bytes_using_vk(&vk.inner, bytes)?;
        vlean_join::verify_claimed_roots(
            &self.first,
            &self.recursive,
            &proof,
            doc.before.digest(),
            doc.after.digest(),
        )
    }
}
pub fn verify(path: &Path, opt: &Options) -> Result<Verdict> {
    let claim = Document::parse(&mut BufReader::new(fs::File::open(path)?), false)?;
    ensure!(claim.kind == Kind::Claim, "expected claim");
    let initial = opt.initial.as_deref().map(Document::load).transpose()?;
    ensure!(
        opt.initial.is_none() || opt.strict.is_none(),
        "initial and strict publication conflict"
    );
    Verifier::local()?.authenticate(&claim)?;
    let trusted = if let (Some(doc), Some(p)) = (initial, opt.initial.as_ref()) {
        ensure!(
            doc.kind != Kind::Claim && doc.after == claim.before,
            "initial root or kind mismatch"
        );
        LayerChain::new(p, doc, &opt.bases).premises(None)?
    } else {
        ensure!(
            claim.before == Hex::empty(),
            "nonempty initial root requires --initial"
        );
        vec![]
    };
    let allowed = opt
        .allow
        .as_ref()
        .map(|v| v.iter().copied().collect::<HashSet<_>>());
    let mut proven = Vec::new();
    for rec in &claim.records {
        if let Record::Opening {
            address,
            info,
            decl,
            set,
            ..
        } = rec
        {
            let axioms = claim.axioms(*set);
            let set_hash = h::axiom_set(&axioms.iter().map(|x| x.digest()).collect::<Vec<_>>())?;
            check_entry(
                rec,
                decl,
                *address,
                *info,
                h::core(&address.digest(), &info.digest(), &set_hash),
                claim.after,
            )?;
            ensure!(
                allowed
                    .as_ref()
                    .is_none_or(|a| axioms.iter().all(|x| a.contains(x))),
                "axiom outside allowlist"
            );
            proven.push(Premise {
                address: *address,
                info: *info,
                axioms: axioms.to_vec(),
            })
        }
    }
    ensure!(
        opt.addresses
            .iter()
            .all(|a| proven.iter().any(|p| p.address == *a)),
        "requested address missing"
    );
    if let Some((p, export)) = &opt.strict {
        let doc = Document::load(p)?;
        ensure!(
            doc.kind == Kind::Publication
                && claim.before == Hex::empty()
                && doc.before == claim.before
                && doc.after == claim.after
                && doc.proof == claim.proof,
            "strict publication proof or roots mismatch"
        );
        let export = Export::read(BufReader::new(fs::File::open(export)?))?;
        LayerChain::new(p, doc, &opt.bases)
            .premises(Some(&mut crate::export::Resolver::new(&export)))?;
    }
    Ok(Verdict {
        result: "accepted",
        before: claim.before,
        after: claim.after,
        initial: Initial {
            basis: if claim.before == Hex::empty() {
                "empty"
            } else {
                "trusted"
            },
            trusted,
        },
        proven,
    })
}
