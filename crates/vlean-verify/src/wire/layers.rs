use super::*;
use crate::{bundle::Bundle, Export, Verifier};
use openvm_stark_backend::proof::Proof;
use serde::{Deserialize, Serialize};
use std::{io::Read, path::PathBuf};

/// Find the publication or list that ends at `wanted` among `bases` and the siblings of `from`.
/// Only inspect a candidate's header until its kind and root match.
pub fn resolve<T>(
    from: &Path,
    wanted: Hex,
    bases: &[PathBuf],
    warned: &mut HashSet<PathBuf>,
    load: impl Fn(&Path) -> Result<T>,
) -> Result<(PathBuf, T)> {
    let parent = from
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let candidate = |p: &Path| -> Result<Option<T>> {
        #[derive(Deserialize)]
        struct HeaderHint {
            kind: Kind,
            after: Hex,
        }
        let r = BufReader::new(open_input(p)?);
        let header = HeaderHint::deserialize(&mut serde_json::Deserializer::from_reader(r))?;
        if matches!(header,HeaderHint{kind:Kind::Publication|Kind::List,after} if after==wanted) {
            return load(p).map(Some);
        }
        Ok(None)
    };
    let mut invalid = None;
    let mut validated = |p: &Path, explicit: bool| match candidate(p) {
        Ok(doc) => doc,
        Err(e) => {
            if explicit && warned.insert(p.to_owned()) {
                eprintln!("warning: base {p:?}: {e:#}");
            }
            invalid.get_or_insert_with(|| e.wrap_err(format!("candidate {}", p.display())));
            None
        }
    };
    for p in bases {
        if let Some(doc) = validated(p, true) {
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
        if let Some(doc) = validated(&p, false) {
            return Ok((p, doc));
        }
    }
    if let Some(cause) = invalid {
        return Err(cause.wrap_err(format!("unresolved base {wanted}; supply --base FILE")));
    }

    bail!("unresolved base {wanted}; supply --base FILE")
}
struct LayerChain<'a> {
    layers: Vec<(PathBuf, Document)>,
    seen: HashSet<Hex>,
    bases: &'a [PathBuf],
    layout_only: bool,
    output: Option<&'a Path>,
    warned: HashSet<PathBuf>,
}
impl<'a> LayerChain<'a> {
    fn new(path: &Path, doc: Document, bases: &'a [PathBuf]) -> Self {
        Self {
            seen: HashSet::from([doc.after]),
            layers: vec![(path.to_owned(), doc)],
            bases,
            layout_only: false,
            output: None,
            warned: HashSet::new(),
        }
    }
    fn extend(&mut self) -> Result<bool> {
        let (path, d) = self.layers.last().unwrap();
        let Some(id) = d.layout.base else {
            return Ok(false);
        };
        let root = d.layout.nodes[id].hash;
        ensure!(self.seen.insert(root), "cyclic base {root}");
        let layout_only = self.layout_only;
        let resolved = resolve(path, root, self.bases, &mut self.warned, |path| {
            let input = BufReader::new(open_input(path)?);
            let doc = if layout_only {
                Document::read_layout(input)?
            } else {
                Document::read(input)?
            };
            ensure!(
                doc.after == root && doc.kind != Kind::Claim,
                "base root or kind mismatch"
            );
            Ok(doc)
        })?;
        if let Some(output) = self.output {
            distinct_output(output, std::iter::once(resolved.0.as_path()))?;
        }
        self.layers.push(resolved);
        Ok(true)
    }
    /// Visit every occurrence from the deepest base up to the newest layer.
    fn visit_leaves(
        mut self,
        mut visit: impl FnMut(&str, Hex, Hex, &Declaration, &[Hex]) -> Result<()>,
    ) -> Result<()> {
        while self.extend()? {}
        for (path, d) in self.layers.into_iter().rev() {
            for &(idx, ..) in &d.layout.leaves {
                let Record::Leaf {
                    name,
                    address,
                    info,
                    decl,
                    set,
                } = &d.records[idx]
                else {
                    unreachable!()
                };
                visit(name, *address, *info, decl, d.axioms(*set))
                    .wrap_err_with(|| format!("{path:?} line {}", idx + 1))?;
            }
        }
        Ok(())
    }
}
/// Expand all occurrences into an explicit postorder list, preserving implicit list joins.
pub fn expanded_list(path: &Path, bases: &[PathBuf]) -> Result<Document> {
    expanded_list_for_output(path, bases, None)
}
pub fn expanded_list_for_output(
    path: &Path,
    bases: &[PathBuf],
    output: Option<&Path>,
) -> Result<Document> {
    let doc = Document::read_layout(BufReader::new(open_input(path)?))
        .wrap_err_with(|| format!("read {path:?}"))?;
    let mut records = vec![Record::header(Kind::List, Hex::empty(), doc.after)];
    let mut sets = Sets::default();
    let mut chain = LayerChain::new(path, doc, bases);
    chain.layout_only = true;
    chain.output = output;
    while chain.extend()? {}
    for (_, d) in chain.layers.into_iter().rev() {
        let mut children = vec![None; d.layout.nodes.len()];
        for (i, n) in d.layout.nodes.iter().enumerate() {
            if let Some((p, (side, _))) = n.parent {
                children[p].get_or_insert([0; 2])[side as usize] = i;
            }
        }
        let leaves: HashMap<_, _> = d
            .layout
            .leaves
            .iter()
            .map(|(rec, node, _)| (*node, *rec))
            .collect();
        let mut stack = vec![(children.len() - 1, false)];
        while let Some((i, exit)) = stack.pop() {
            if exit {
                records.push(Record::Node {});
            } else if let Some([l, r]) = children[i] {
                stack.extend([(i, true), (r, false), (l, false)]);
            } else if let Some(&idx) = leaves.get(&i) {
                let mut leaf = d.records[idx].clone();
                if let Record::Leaf { set, .. } = &mut leaf {
                    *set = sets.intern(d.axioms(*set), &mut records);
                }
                records.push(leaf);
            } else if Some(i) != d.layout.base {
                records.push(Record::Empty {});
            }
        }
    }
    Document::from_records(records)
}

#[derive(Clone, Debug)]
pub enum Selector {
    Name(String),
    Core(Hex),
    Address(Hex),
}
impl std::fmt::Display for Selector {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Name(n) => write!(f, "{n:?}"),
            Self::Core(h) => write!(f, "core={h}"),
            Self::Address(h) => write!(f, "address={h}"),
        }
    }
}
impl std::str::FromStr for Selector {
    type Err = eyre::Report;
    fn from_str(s: &str) -> Result<Self> {
        Ok(match s.strip_prefix("core=") {
            Some(d) => Self::Core(d.parse()?),
            None => match s.strip_prefix("address=") {
                Some(d) => Self::Address(d.parse()?),
                None => Self::Name(s.into()),
            },
        })
    }
}
/// Give the layouts of a publication or list and of the bases below it to `visit`, from the newest
/// one down, until it finds something. No file that is read may be the `output`.
pub fn search_layers<T>(
    path: &Path,
    bases: &[PathBuf],
    output: &Path,
    mut visit: impl FnMut(&Document) -> Option<T>,
) -> Result<Option<T>> {
    distinct_output(output, std::iter::once(path))?;
    let doc = Document::read_layout(BufReader::new(open_input(path)?))
        .wrap_err_with(|| format!("read {}", path.display()))?;
    let mut chain = LayerChain::new(path, doc, bases);
    chain.layout_only = true;
    chain.output = Some(output);
    loop {
        let found = chain.layers.last().and_then(|(_, layer)| visit(layer));
        if found.is_some() || !chain.extend()? {
            return Ok(found);
        }
    }
}
pub fn open(publication: &Path, selectors: &[Selector], bases: &[PathBuf]) -> Result<Document> {
    open_for_output(publication, selectors, &[], bases, None)
}
/// `names` are names of selected declarations, for those that cannot be told from their labels.
pub fn open_for_output(
    publication: &Path,
    selectors: &[Selector],
    names: &[ExportName],
    bases: &[PathBuf],
    output: Option<&Path>,
) -> Result<Document> {
    let doc = Document::load(publication)?;
    ensure!(doc.kind == Kind::Publication, "expected publication");
    let mut records = vec![Record::header(Kind::Claim, doc.before, doc.after)];
    let mut layers = LayerChain::new(publication, doc, bases);
    layers.output = output;
    let mut sets = Sets::default();
    for selector in selectors {
        let mut i = 0;
        loop {
            let d = &layers.layers[i].1;
            let mut found = None;
            let mut cores = std::collections::BTreeSet::new();
            for &(idx, node, hash) in &d.layout.leaves {
                let Record::Leaf { name, address, .. } = &d.records[idx] else {
                    unreachable!()
                };
                if match selector {
                    Selector::Name(s) => name == s,
                    Selector::Core(c) => *c == hash,
                    Selector::Address(a) => a == address,
                } {
                    cores.insert(hash);
                    found.get_or_insert((idx, node, hash));
                }
            }
            if cores.len() > 1 {
                bail!(
                    "ambiguous selector {selector}, select {}",
                    cores
                        .iter()
                        .map(|h| format!("core={h}"))
                        .collect::<Vec<_>>()
                        .join(" or ")
                );
            }
            if let Some((idx, node, _)) = found {
                let Record::Leaf {
                    name,
                    address,
                    info,
                    decl,
                    set,
                } = &d.records[idx]
                else {
                    unreachable!()
                };
                let digest = declaration_name(decl);
                let given = names.iter().find(|n| n.digest() == digest).cloned();
                let known = given
                    .or_else(|| ExportName::from_display(name, digest))
                    .ok_or_else(|| {
                        eyre::eyre!("cannot open {selector}: its label {name:?} does not tell its name; give the name with --name")
                    })?;
                let name = known.shortest().ok_or_else(|| {
                    eyre::eyre!("cannot open {selector}: a claim has no spelling for the guillemets in {:?}", known.spelling())
                })?;
                let mut path = d.layout.path(node);
                for (_, ancestor) in layers.layers[..i].iter().rev() {
                    path.extend(ancestor.layout.path(ancestor.layout.base.unwrap()))
                }
                let set = sets.intern(d.axioms(*set), &mut records);
                records.push(Record::Opening {
                    name: name.to_owned(),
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
                ensure!(layers.extend()?, "missing selector {selector}")
            }
        }
    }
    records.push(layers.layers[0].1.records.last().unwrap().clone());
    Document::from_records(records)
}
pub enum AxiomPolicy {
    AllowOnly(Vec<Hex>),
    AllowAny,
}

pub struct Options {
    addresses: Vec<Hex>,
    policy: AxiomPolicy,
    pub initial: Option<PathBuf>,
    pub strict: Option<(PathBuf, PathBuf)>,
    pub export: Option<PathBuf>,
    pub bases: Vec<PathBuf>,
    pub allow_unresolved_initial: bool,
}

impl Options {
    pub fn new(addresses: Vec<Hex>, policy: AxiomPolicy) -> Result<Self> {
        ensure!(
            !addresses.is_empty(),
            "at least one requested address is required"
        );
        Ok(Self {
            addresses,
            policy,
            initial: None,
            strict: None,
            export: None,
            bases: Vec::new(),
            allow_unresolved_initial: false,
        })
    }
}

#[derive(Debug)]
pub struct MissingAddress(pub Hex);

impl std::fmt::Display for MissingAddress {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "requested address missing: {}", self.0)
    }
}
impl std::error::Error for MissingAddress {}

#[derive(Debug)]
pub struct DisallowedAxiom {
    pub axiom: Hex,
    pub address: Hex,
    pub info: Hex,
}

impl std::fmt::Display for DisallowedAxiom {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "axiom outside allowlist: {}", self.axiom)
    }
}
impl std::error::Error for DisallowedAxiom {}

#[derive(Serialize)]
pub struct Premise {
    pub address: Hex,
    pub info: Hex,
    pub axioms: Vec<Hex>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub premise: Option<bool>,
}
#[derive(Serialize)]
pub struct Initial {
    pub basis: &'static str,
    pub trusted: Vec<Premise>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unresolved: Option<Vec<UnresolvedInitialEntry>>,
}
#[derive(Debug, Serialize)]
pub struct UnresolvedInitialEntry {
    pub label: String,
    pub address: Hex,
    pub name_digest: Hex,
}

#[derive(Debug)]
pub struct UnresolvedInitial(pub Vec<UnresolvedInitialEntry>);

impl std::fmt::Display for UnresolvedInitial {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "initial export could not resolve:")?;
        for entry in &self.0 {
            write!(
                f,
                "\n  label {:?} {} (name digest {})",
                entry.label, entry.address, entry.name_digest
            )?;
        }
        Ok(())
    }
}
impl std::error::Error for UnresolvedInitial {}

#[derive(Serialize)]
pub struct Verdict {
    pub result: &'static str,
    pub conditional: bool,
    pub before: Hex,
    pub after: Hex,
    pub initial: Initial,
    pub assumed_axioms_missing_self: Vec<Hex>,
    pub proven: Vec<Premise>,
}

impl Verifier {
    /// All keys that this verifier accepts proofs with, for a consumer that pins them.
    pub fn key_bytes(&self) -> Result<Vec<u8>> {
        let bytes = self.keys.to_bytes()?;
        #[cfg(feature = "draft-release")]
        let bytes = {
            use crate::release::{z, z0};
            [&bytes, z0::KEY, z::KEY, z::PINS].concat()
        };
        Ok(bytes)
    }
    pub fn authenticate(&self, doc: &Document) -> Result<()> {
        self.authenticate_roots(doc.before, doc.after, doc.proof_bytes()?)
    }
    pub fn authenticate_roots(&self, before: Hex, after: Hex, bytes: &[u8]) -> Result<()> {
        let vk = self.keys.first();
        let proof = Proof::<vlean_circuit::SC>::decode_from_bytes_using_vk(&vk.inner, bytes)?;
        if let Some(pair) = proof.public_values.get(1).filter(|v| v.len() == 16) {
            for (side, limbs, want) in
                [("before", &pair[..8], before), ("after", &pair[8..], after)]
            {
                let found = Hex::from(<h::Digest>::try_from(limbs).unwrap());
                ensure!(
                    found == want,
                    "{side} root mismatch: declared {want}, proof {found}"
                );
            }
        }
        vlean_join::verify_claimed_roots(&self.keys, &proof, before.digest(), after.digest())
    }
}
#[derive(Default)]
struct InitialEntries {
    trusted: Vec<Premise>,
    missing_self: Vec<Hex>,
    unresolved: Option<Vec<UnresolvedInitialEntry>>,
}

fn initial_entries(chain: LayerChain<'_>, export: Option<&Export>) -> Result<InitialEntries> {
    let mut unresolved = export.map(|_| Vec::new());
    let mut trusted = Vec::new();
    let mut missing_self = Vec::new();
    let mut resolver = export.map(crate::export::Resolver::new);
    chain.visit_leaves(|spelling, address, info, decl, axioms| {
        let name = declaration_name(decl);
        for reserved in h::reserved::reserved_names() {
            if reserved.name == name || reserved.spelling == spelling {
                ensure!(
                    address.digest() == reserved.address,
                    "reserved kernel name at another address: {:?}",
                    reserved.spelling
                );
            }
        }
        if let (Some(resolver), Some(unresolved)) = (&mut resolver, &mut unresolved) {
            let coordinates = (decl[0].0 == h::tag::ADDR_MEMBER).then_some(decl[0].1.as_slice());
            if !resolver.check_initial_interface(spelling, name, address, info, coordinates)? {
                unresolved.push(UnresolvedInitialEntry {
                    label: spelling.into(),
                    address,
                    name_digest: name.into(),
                });
            }
        }
        if decl[0].0 == h::tag::ADDR_AXIOM && axioms.binary_search(&address).is_err() {
            missing_self.push(address);
        }
        trusted.push(Premise {
            address,
            info,
            axioms: axioms.to_vec(),
            premise: None,
        });
        Ok(())
    })?;
    Ok(InitialEntries {
        trusted,
        missing_self,
        unresolved,
    })
}
#[derive(Debug)]
pub struct InitialRequired;
impl std::fmt::Display for InitialRequired {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("nonempty initial root requires --initial; use vlean aggregate with the base proof to produce an unconditional publication")
    }
}
impl std::error::Error for InitialRequired {}

/// Whether the file is a claim of version 3, which [`Bundle`] reads.
pub fn is_bundle(path: &Path) -> Result<bool> {
    let mut start = Vec::new();
    // The header is shorter than this, and other files can have long lines.
    BufReader::new(open_input(path)?.take(256)).read_until(b'\n', &mut start)?;
    Ok(std::str::from_utf8(&start).is_ok_and(Bundle::is_header))
}

fn verify_bundle(path: &Path, opt: &Options) -> Result<Verdict> {
    ensure!(
        opt.initial.is_none() && opt.strict.is_none() && opt.export.is_none(),
        "a claim of version 3 is checked without a publication or an export"
    );
    let bundle = Bundle::load(path)?;
    let statements = Verifier::local()?
        .verify_bundle(&bundle)
        .wrap_err_with(|| format!("verify {}", path.display()))?;
    for requested in &opt.addresses {
        if !statements.iter().any(|s| s.entry.address == *requested) {
            return Err(MissingAddress(*requested).into());
        }
    }
    let proven = statements.iter().map(|statement| {
        let entry = statement.entry;
        let axioms = entry.axioms.addresses();
        if let AxiomPolicy::AllowOnly(allowed) = &opt.policy {
            if let Some(&axiom) = axioms.iter().find(|axiom| !allowed.contains(axiom)) {
                eyre::bail!(DisallowedAxiom {
                    axiom,
                    address: entry.address,
                    info: entry.info
                });
            }
        }
        Ok(Premise {
            address: entry.address,
            info: entry.info,
            axioms,
            premise: None,
        })
    });
    Ok(Verdict {
        result: "accepted",
        conditional: false,
        assumed_axioms_missing_self: vec![],
        before: Hex::empty(),
        after: bundle.claim().roots().after,
        initial: Initial {
            basis: "empty",
            trusted: vec![],
            unresolved: None,
        },
        proven: proven.collect::<Result<_>>()?,
    })
}

pub fn verify(path: &Path, opt: &Options) -> Result<Verdict> {
    if is_bundle(path)? {
        return verify_bundle(path, opt);
    }
    let claim = Document::load(path)?;
    ensure!(claim.kind == Kind::Claim, "expected claim");
    let initial = opt.initial.as_deref().map(Document::load).transpose()?;
    ensure!(
        opt.initial.is_none() || opt.strict.is_none(),
        "initial and strict publication conflict"
    );
    ensure!(
        opt.strict.is_none() || claim.before == Hex::empty(),
        "strict publication requires empty before root {}, found {}",
        Hex::empty(),
        claim.before
    );
    let conditional = claim.before != Hex::empty();
    let InitialEntries {
        trusted,
        missing_self,
        unresolved,
    } = match (initial, opt.initial.as_deref()) {
        (Some(doc), Some(p)) => {
            ensure!(
                doc.kind != Kind::Claim && doc.after == claim.before,
                "initial {p:?} line 1: expected list or publication ending at {}, found {} ending at {}", claim.before, doc.kind, doc.after
            );
            let export = opt.export.as_deref().map(read_export).transpose()?;
            initial_entries(LayerChain::new(p, doc, &opt.bases), export.as_ref())?
        }
        _ => {
            ensure!(!conditional, InitialRequired);
            InitialEntries::default()
        }
    };
    if !opt.allow_unresolved_initial
        && unresolved
            .as_ref()
            .is_some_and(|entries| !entries.is_empty())
    {
        return Err(UnresolvedInitial(unresolved.unwrap()).into());
    }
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
        let export = read_export(export)?;
        let mut resolver = crate::export::Resolver::new(&export);
        LayerChain::new(p, doc, &opt.bases).visit_leaves(|name, address, info, _, _| {
            resolver.check_interface(name, address.digest(), info.digest())
        })?;
    }
    let trusted_cores: HashSet<_> = trusted
        .iter()
        .map(|p| (p.address, p.info, p.axioms.as_slice()))
        .collect();
    for requested in &opt.addresses {
        let mut matching = claim
            .records
            .iter()
            .filter_map(|record| match record {
                Record::Opening {
                    address, info, set, ..
                } if address == requested => {
                    Some(trusted_cores.contains(&(*address, *info, claim.axioms(*set))))
                }
                _ => None,
            })
            .peekable();
        if matching.peek().is_none() {
            return Err(MissingAddress(*requested).into());
        }
        if matching.all(|premise| premise) {
            eyre::bail!("requested address is only a trusted premise: {requested}");
        }
    }
    check_requested_members(
        &claim.records,
        &opt.addresses,
        opt.export
            .as_deref()
            .or_else(|| opt.strict.as_ref().map(|(_, export)| export.as_path())),
    )?;
    Verifier::local()?
        .authenticate(&claim)
        .wrap_err_with(|| format!("{path:?} proof line {}", claim.records.len()))?;
    let allowed = match &opt.policy {
        AxiomPolicy::AllowOnly(allowed) => Some(allowed.iter().copied().collect::<HashSet<_>>()),
        AxiomPolicy::AllowAny => None,
    };
    let mut proven = Vec::new();
    for rec in &claim.records {
        if let Record::Opening {
            address, info, set, ..
        } = rec
        {
            let axioms = claim.axioms(*set);
            if let Some(axiom) = axioms
                .iter()
                .find(|x| allowed.as_ref().is_some_and(|a| !a.contains(*x)))
            {
                eyre::bail!(DisallowedAxiom {
                    axiom: *axiom,
                    address: *address,
                    info: *info
                });
            }
            proven.push(Premise {
                address: *address,
                info: *info,
                axioms: axioms.to_vec(),
                premise: Some(trusted_cores.contains(&(*address, *info, axioms))),
            })
        }
    }
    Ok(Verdict {
        result: "accepted",
        conditional,
        assumed_axioms_missing_self: missing_self,
        before: claim.before,
        after: claim.after,
        initial: Initial {
            basis: if conditional { "trusted" } else { "empty" },
            trusted,
            unresolved,
        },
        proven,
    })
}

fn read_export(path: &Path) -> Result<Export> {
    Export::read(BufReader::new(open_input(path)?))
        .wrap_err_with(|| format!("read {}", path.display()))
}

fn check_requested_members(
    records: &[Record],
    addresses: &[Hex],
    export: Option<&Path>,
) -> Result<()> {
    let members = records.iter().filter_map(|record| match record {
        Record::Opening {
            address,
            info,
            decl,
            ..
        } if decl[0].0 == h::tag::ADDR_MEMBER && addresses.contains(address) => {
            Some((*address, *info, decl[0].1.as_slice()))
        }
        _ => None,
    });
    let mut members = members.peekable();
    if members.peek().is_none() {
        return Ok(());
    }
    let export = export.ok_or_eyre("requested inductive member address requires --export")?;
    let export = read_export(export)?;
    let mut resolver = crate::export::Resolver::new(&export);
    for (address, info, coordinates) in members {
        resolver.check_member_interface(address, info, coordinates)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verification_options_require_a_target() {
        for policy in [AxiomPolicy::AllowAny, AxiomPolicy::AllowOnly(vec![])] {
            let err = Options::new(vec![], policy).err().unwrap();
            assert_eq!(
                err.to_string(),
                "at least one requested address is required"
            );
        }
    }

    #[test]
    fn requested_recursor_info_must_match_export() -> Result<()> {
        let path = Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/lean/InductiveAdmission.ndjson"
        ));
        let export = Export::read(BufReader::new(open_input(path)?))?;
        let mut index = crate::export::DeclarationIndex::new(&export);
        let expected = index.hash(&"Nat.rec".parse()?)?;
        let mut decl = index.opening("Nat.rec", expected.address, expected.info)?;
        let opening = |decl: Declaration, info| Record::Opening {
            name: "Nat.rec".into(),
            address: expected.address,
            info,
            decl,
            set: 0,
            path: vec![],
        };
        check_requested_members(
            &[opening(decl.clone(), expected.info)],
            &[expected.address],
            Some(path),
        )?;
        decl[1].1[5] ^= 1;
        let (_, info) = interface(&decl)?;
        let leaf = h::leaf(&h::core(
            &expected.address.digest(),
            &info.digest(),
            &h::axiom_set(&[])?,
        ));
        let doc = Document::from_records(vec![
            Record::header(Kind::Claim, Hex::empty(), leaf.into()),
            Record::Set {
                id: 0,
                axioms: vec![],
            },
            opening(decl, info),
            Record::proof(b"proof is not needed for the interface check"),
        ])?;
        let claim = std::env::temp_dir().join(format!(
            "vlean-member-interface-{}.vclaim",
            std::process::id()
        ));
        doc.save(&claim)?;
        let mut options = Options::new(vec![expected.address], AxiomPolicy::AllowOnly(vec![]))?;
        options.export = Some(path.into());
        let result = verify(&claim, &options);
        std::fs::remove_file(claim)?;
        let error = result
            .err()
            .expect("the requested member interface must be rejected");
        assert!(error
            .to_string()
            .contains("requested inductive member interface mismatch"));
        Ok(())
    }

    #[test]
    fn report_each_trusted_axiom_missing_self() -> Result<()> {
        let name = h::name_str(&h::name_anon(), "assumed")?;
        let ty = h::expr_sort(&h::level_zero());
        let ai = h::axiom(0, &name, &ty)?;
        let leaf = h::leaf(&h::core(&ai.address, &ai.info, &h::axiom_set(&[])?));
        let entry = Record::Leaf {
            name: "assumed".into(),
            address: ai.address.into(),
            info: ai.info.into(),
            decl: [
                Preimage::new(48, &[0], &[name, ty]),
                Preimage::new(64, &[0], &[ty]),
            ],
            set: 0,
        };
        let doc = Document::from_records(vec![
            Record::header(Kind::List, Hex::empty(), h::node(&leaf, &leaf).into()),
            Record::Set {
                id: 0,
                axioms: vec![],
            },
            entry.clone(),
            entry,
        ])?;
        let entries = initial_entries(LayerChain::new(Path::new("initial"), doc, &[]), None)?;
        assert_eq!(entries.trusted.len(), 2);
        assert_eq!(entries.missing_self, [Hex::from(ai.address); 2]);
        Ok(())
    }
}
