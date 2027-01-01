//! Claims of version 3: theorems with permitted axioms, and the claims that they rest on.
//!
//! A file is a list of nodes, of which the last one is what it claims. A node states theorems and
//! assumes others, and its proof shows the statements from the assumptions. Every assumption is a
//! statement of an earlier node. Neither roots nor paths are in the file: the reader computes the
//! two roots that a proof is checked against.
use crate::{
    release,
    wire::{self, declaration_name, interface, Declaration, Hex, Kind},
    ExportName, Verifier,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use eyre::{bail, ensure, OptionExt, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{HashMap, HashSet},
    fmt,
    path::Path,
};
use vlean_hash as h;

pub const VERSION: u32 = 3;
/// Bytes of a file.
pub const MAX_BYTES: usize = 64 << 20;
pub const MAX_NODES: usize = 256;
/// Statements of one node. The circuit has room for as many.
pub const MAX_STATEMENTS: usize = 64;
/// Assumptions of all nodes of a file.
pub const MAX_ASSUMPTIONS: usize = 1024;

/// Lean's standard axioms in the order of their addresses, which is that of an axiom set.
const STANDARD_AXIOMS: [(&str, [u32; 8]); 3] = [
    (
        "Classical.choice",
        [
            0x060a036f, 0x61da9c9d, 0x1e07c555, 0x315561cf, 0x5d99b2a8, 0x46b8d9f2, 0x670066a3,
            0x46c33bbc,
        ],
    ),
    (
        "Quot.sound",
        [
            0x194c418f, 0x2ddc8880, 0x28cf4061, 0x091a7188, 0x025ab097, 0x36d184bb, 0x490a0b51,
            0x2f7427c8,
        ],
    ),
    (
        "propext",
        [
            0x76f1e97f, 0x01a1cc48, 0x3784e2a9, 0x6c6400c2, 0x7505e108, 0x7211bd60, 0x446b4633,
            0x0b1e9bc4,
        ],
    ),
];

/// A subset of Lean's standard axioms.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct AxiomSet(u8);

impl AxiomSet {
    pub const NONE: Self = Self(0);
    pub const ALL: Self = Self(7);

    /// The set with these bits, one for each standard axiom in the order of their addresses.
    pub fn from_bits(bits: u8) -> Option<Self> {
        (bits <= Self::ALL.0).then_some(Self(bits))
    }

    pub fn bits(self) -> u8 {
        self.0
    }

    pub fn is_subset(self, other: Self) -> bool {
        self.0 & !other.0 == 0
    }

    /// The set of these addresses, which have to be in strictly ascending order.
    pub fn from_addresses(addresses: &[Hex]) -> Result<Self> {
        ensure!(
            addresses.windows(2).all(|pair| pair[0] < pair[1]),
            "axioms are not in strictly ascending order"
        );
        let mut set = Self::NONE;
        for address in addresses {
            let words = h::to_u32s(&address.digest());
            let i = STANDARD_AXIOMS
                .iter()
                .position(|(_, axiom)| *axiom == words);
            set.0 |= 1 << i.ok_or_else(|| eyre::eyre!("{address} is not a standard axiom"))?;
        }
        Ok(set)
    }

    fn members(self) -> impl Iterator<Item = &'static (&'static str, [u32; 8])> {
        let contained = move |(i, _): &(usize, _)| self.0 >> i & 1 == 1;
        STANDARD_AXIOMS
            .iter()
            .enumerate()
            .filter(contained)
            .map(|(_, axiom)| axiom)
    }

    pub fn addresses(self) -> Vec<Hex> {
        self.members()
            .map(|(_, address)| h::from_u32s(*address).into())
            .collect()
    }

    pub fn digest(self) -> h::Digest {
        let addresses: Vec<_> = self.addresses().iter().map(|a| a.digest()).collect();
        h::axiom_set(&addresses).expect("at most three axioms")
    }
}

impl fmt::Display for AxiomSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == Self::NONE {
            return f.write_str("none");
        }
        let names: Vec<_> = self.members().map(|(name, _)| *name).collect();
        f.write_str(&names.join(","))
    }
}

impl std::str::FromStr for AxiomSet {
    type Err = eyre::Report;
    /// Names of standard axioms with commas between them, or `none`.
    fn from_str(s: &str) -> Result<Self> {
        if s == "none" {
            return Ok(Self::NONE);
        }
        let mut set = Self::NONE;
        for name in s.split(',') {
            let i = STANDARD_AXIOMS.iter().position(|(axiom, _)| *axiom == name);
            let bit = 1
                << i.ok_or_else(|| {
                    eyre::eyre!(
                        "expected none or some of {} for the axioms, found {name:?}",
                        Self::ALL
                    )
                })?;
            ensure!(set.0 & bit == 0, "{name} is given twice");
            set.0 |= bit;
        }
        Ok(set)
    }
}

/// A theorem by its hashes, with the axioms that its proof may use.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Entry {
    pub address: Hex,
    pub info: Hex,
    pub axioms: AxiomSet,
}

impl Entry {
    /// Its leaf in a tree.
    pub fn leaf(&self) -> h::Digest {
        let (address, info) = (self.address.digest(), self.info.digest());
        h::leaf(&h::core(&address, &info, &self.axioms.digest()))
    }
}

/// A theorem that a node claims.
#[derive(Clone, Debug)]
pub struct Statement {
    /// Its name in the shortest `ExportName` spelling.
    pub name: String,
    pub decl: Declaration,
    pub entry: Entry,
}

/// The roots that a node's proof connects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Roots {
    pub before: Hex,
    pub after: Hex,
}

impl Roots {
    pub fn new(assumptions: &[Entry], statements: impl IntoIterator<Item = Entry>) -> Self {
        let tree = |entries: Vec<h::Digest>| h::leaf_tree(&entries);
        let before = if assumptions.is_empty() {
            h::empty()
        } else {
            h::node(
                &h::empty(),
                &tree(assumptions.iter().map(Entry::leaf).collect()),
            )
        };
        let after = tree(statements.into_iter().map(|entry| entry.leaf()).collect());
        Self {
            before: before.into(),
            after: after.into(),
        }
    }
}

/// One proof with what it shows. Its fields are what its text says, so nothing can change them.
pub struct Node {
    release: u32,
    assumptions: Vec<Entry>,
    statements: Vec<Statement>,
    codec: String,
    proof: Vec<u8>,
    /// Its lines, from which it is copied into other files.
    text: String,
}

/// The SHA-256 of a node's lines.
pub type Reference = [u8; 32];

#[derive(Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "lowercase", deny_unknown_fields)]
enum Line {
    Header {
        format: String,
        version: u32,
        hash_version: u32,
        kind: Kind,
    },
    Node {
        release: u32,
    },
    Assumption {
        address: Hex,
        info: Hex,
        axioms: Vec<Hex>,
    },
    Statement {
        name: String,
        address: Hex,
        info: Hex,
        decl: Declaration,
        axioms: Vec<Hex>,
    },
    Proof {
        codec: String,
        data: String,
    },
}

impl Line {
    fn header() -> Self {
        Self::Header {
            format: "vlean".into(),
            version: VERSION,
            hash_version: h::HASH_VERSION,
            kind: Kind::Claim,
        }
    }

    fn write(&self) -> String {
        serde_json::to_string(self).expect("a line has string keys only") + "\n"
    }

    /// The line that is written as `text`. Every line has one spelling.
    fn read(text: &str) -> Result<Self> {
        let line: Self = serde_json::from_str(text)?;
        ensure!(
            line.write() == text,
            "the line is not written as vlean writes it"
        );
        Ok(line)
    }
}

impl Node {
    /// A node with a finished proof.
    pub fn new(
        release: u32,
        codec: &str,
        assumptions: &[Entry],
        statements: &[Statement],
        proof: &[u8],
    ) -> Result<Self> {
        let mut lines = vec![Line::Node { release }];
        lines.extend(assumptions.iter().map(|entry| Line::Assumption {
            address: entry.address,
            info: entry.info,
            axioms: entry.axioms.addresses(),
        }));
        lines.extend(statements.iter().map(|s| Line::Statement {
            name: s.name.clone(),
            address: s.entry.address,
            info: s.entry.info,
            decl: s.decl.clone(),
            axioms: s.entry.axioms.addresses(),
        }));
        lines.push(Line::Proof {
            codec: codec.into(),
            data: STANDARD.encode(proof),
        });
        let text: String = lines.iter().map(Line::write).collect();
        Self::read(&mut Lines::new(&text))
    }

    fn read(lines: &mut Lines<'_>) -> Result<Self> {
        let start = lines.at;
        let Some(Line::Node { release }) = lines.next()? else {
            bail!("expected a node");
        };
        let (mut assumptions, mut statements) = (Vec::<Entry>::new(), Vec::new());
        let mut addresses = HashSet::new();
        loop {
            match lines.next()?.ok_or_eyre("the last node has no proof")? {
                Line::Assumption {
                    address,
                    info,
                    axioms,
                } if statements.is_empty() => {
                    ensure!(
                        assumptions.last().is_none_or(|last| last.address < address),
                        "assumptions are not in strictly ascending order of their addresses"
                    );
                    assumptions.push(Entry {
                        address,
                        info,
                        axioms: AxiomSet::from_addresses(&axioms)?,
                    });
                }
                Line::Statement {
                    name,
                    address,
                    info,
                    decl,
                    axioms,
                } => {
                    ensure!(
                        statements.len() < MAX_STATEMENTS,
                        "a node has more than {MAX_STATEMENTS} statements"
                    );
                    ensure!(addresses.insert(address), "{name} is stated twice");
                    ensure!(
                        decl[0].0 == h::tag::ADDR_THM,
                        "{name} is not a theorem, and only theorems can be claimed"
                    );
                    ensure!(
                        interface(&decl)? == (address, info),
                        "declaration preimage mismatch"
                    );
                    let spelled = name.parse::<ExportName>().is_ok_and(|n| {
                        n.shortest() == Some(&name) && n.digest() == declaration_name(&decl)
                    });
                    ensure!(spelled, "{name:?} differs from the declaration's name");
                    let axioms = AxiomSet::from_addresses(&axioms)?;
                    statements.push(Statement {
                        name,
                        decl,
                        entry: Entry {
                            address,
                            info,
                            axioms,
                        },
                    });
                }
                Line::Proof { codec, data } if !statements.is_empty() => {
                    return Ok(Self {
                        release,
                        assumptions,
                        statements,
                        codec,
                        proof: STANDARD.decode(data)?,
                        text: lines.text[start..lines.at].into(),
                    });
                }
                _ => bail!("unexpected record in a node"),
            }
        }
    }

    pub fn reference(&self) -> Reference {
        Sha256::digest(&self.text).into()
    }

    pub fn release(&self) -> u32 {
        self.release
    }

    pub fn assumptions(&self) -> &[Entry] {
        &self.assumptions
    }

    pub fn statements(&self) -> &[Statement] {
        &self.statements
    }

    pub fn entries(&self) -> impl Iterator<Item = Entry> + '_ {
        self.statements.iter().map(|s| s.entry)
    }

    pub fn roots(&self) -> Roots {
        Roots::new(&self.assumptions, self.entries())
    }

    pub fn proof(&self) -> &[u8] {
        &self.proof
    }
}

struct Lines<'a> {
    text: &'a str,
    at: usize,
    number: usize,
}

impl<'a> Lines<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            text,
            at: 0,
            number: 0,
        }
    }

    fn next(&mut self) -> Result<Option<Line>> {
        let rest = &self.text[self.at..];
        if rest.is_empty() {
            return Ok(None);
        }
        self.number += 1;
        let end = rest.find('\n').ok_or_eyre("the last line has no LF")? + 1;
        self.at += end;
        Line::read(&rest[..end]).map(Some)
    }
}

/// A claim of version 3 whose nodes fit together. Its proofs are not checked yet.
pub struct Bundle {
    nodes: Vec<Node>,
}

impl Bundle {
    /// Whether this is the start of a claim that [`Bundle::read`] is for.
    pub fn is_header(line: &str) -> bool {
        line == Line::header().write()
    }

    /// Read a file and check everything but its proofs.
    pub fn read(bytes: &[u8]) -> Result<Self> {
        ensure!(
            bytes.len() <= MAX_BYTES,
            "a claim has at most {MAX_BYTES} bytes"
        );
        let mut lines = Lines::new(std::str::from_utf8(bytes)?);
        let mut nodes = Vec::new();
        let mut read = || -> Result<()> {
            let header = lines.next()?.ok_or_eyre("the file is empty")?;
            ensure!(Self::is_header(&header.write()), "unsupported vlean header");
            while lines.at < lines.text.len() {
                ensure!(
                    nodes.len() < MAX_NODES,
                    "a claim has at most {MAX_NODES} nodes"
                );
                nodes.push(Node::read(&mut lines)?);
            }
            Ok(())
        };
        let result = read();
        result.wrap_err_with(|| format!("line {}", lines.number))?;
        Self::new(nodes)
    }

    /// Check that every assumption is stated before it and that every node is needed.
    pub fn new(nodes: Vec<Node>) -> Result<Self> {
        ensure!(!nodes.is_empty(), "the claim has no node");
        Self::check_size(&nodes, 0, 0)?;
        let mut references = HashSet::new();
        // The first node that states an entry discharges it.
        let mut stated: HashMap<Entry, usize> = HashMap::new();
        let mut used = vec![false; nodes.len()];
        for (i, node) in nodes.iter().enumerate() {
            ensure!(
                references.insert(node.reference()),
                "node {i} is there twice"
            );
            for entry in &node.assumptions {
                let &prover = stated.get(entry).ok_or_else(|| {
                    eyre::eyre!(
                        "node {i} assumes {}, which no earlier node states",
                        entry.address
                    )
                })?;
                used[prover] = true;
            }
            for entry in node.entries() {
                stated.entry(entry).or_insert(i);
            }
        }
        used.pop();
        if let Some(i) = used.iter().position(|used| !used) {
            bail!("no later node rests on node {i}");
        }
        Ok(Self { nodes })
    }

    /// Check that a claim of these nodes is within the limits if `more` nodes with this number of
    /// assumptions follow. The bytes of those are not counted.
    pub fn check_size(nodes: &[Node], more: usize, assumptions: usize) -> Result<()> {
        let assumptions = assumptions
            + nodes
                .iter()
                .map(|node| node.assumptions.len())
                .sum::<usize>();
        ensure!(
            nodes.len() + more <= MAX_NODES && assumptions <= MAX_ASSUMPTIONS,
            "a claim has at most {MAX_NODES} nodes and {MAX_ASSUMPTIONS} assumptions"
        );
        let bytes = nodes.iter().map(|node| node.text.len()).sum::<usize>();
        ensure!(
            Line::header().write().len() + bytes <= MAX_BYTES,
            "a claim has at most {MAX_BYTES} bytes"
        );
        Ok(())
    }

    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    pub fn into_nodes(self) -> Vec<Node> {
        self.nodes
    }

    /// The node that the file is for.
    pub fn claim(&self) -> &Node {
        self.nodes.last().expect("a claim has a node")
    }

    pub fn write(&self) -> String {
        let nodes = self.nodes.iter().map(|node| node.text.as_str());
        std::iter::once(Line::header().write().as_str())
            .chain(nodes)
            .collect()
    }

    pub fn load(path: &Path) -> Result<Self> {
        let read = || -> Result<Self> {
            let file = wire::open_input(path)?;
            ensure!(
                file.metadata()?.len() <= MAX_BYTES as u64,
                "a claim has at most {MAX_BYTES} bytes"
            );
            let mut bytes = Vec::new();
            std::io::Read::read_to_end(
                &mut std::io::Read::take(file, MAX_BYTES as u64 + 1),
                &mut bytes,
            )?;
            Self::read(&bytes)
        };
        read().wrap_err_with(|| format!("read {}", path.display()))
    }
}

/// The nodes that `assumptions` rest on, from `pool`, whose nodes only rest on earlier ones. As in
/// a [`Bundle`], the first node that states an entry discharges it.
pub fn select(pool: Vec<Node>, assumptions: &[Entry]) -> Result<Vec<Node>> {
    let mut first = HashMap::new();
    for (i, node) in pool.iter().enumerate() {
        for entry in node.entries() {
            first.entry(entry).or_insert(i);
        }
    }
    let mut needed = vec![false; pool.len()];
    let mut open: Vec<Entry> = assumptions.to_vec();
    while let Some(entry) = open.pop() {
        let i = *first.get(&entry).ok_or_else(|| {
            eyre::eyre!(
                "no given claim states the assumption {} with the axioms {}",
                entry.address,
                entry.axioms
            )
        })?;
        if !std::mem::replace(&mut needed[i], true) {
            open.extend(&pool[i].assumptions);
        }
    }
    let needed = pool
        .into_iter()
        .zip(needed)
        .filter_map(|(node, needed)| needed.then_some(node));
    Ok(needed.collect())
}

impl Verifier {
    /// Check the proofs of all nodes, and give what the claim states.
    pub fn verify_bundle<'a>(&self, bundle: &'a Bundle) -> Result<&'a [Statement]> {
        for (i, node) in bundle.nodes.iter().enumerate() {
            release::find(node.release)
                .and_then(|release| {
                    ensure!(node.codec == release.codec(), "unknown proof codec");
                    release.verify(self, node)
                })
                .wrap_err_with(|| format!("node {i}"))?;
        }
        Ok(&bundle.claim().statements)
    }
}

#[cfg(test)]
mod tests;
