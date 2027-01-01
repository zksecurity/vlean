//! JSON Lines publications, claims and assumption lists.
mod types;
pub use types::*;
mod layers;
mod unique;
use crate::ExportName;
use base64::{engine::general_purpose::STANDARD, Engine};
use eyre::{bail, ensure, OptionExt, Result, WrapErr};
pub use layers::{
    expanded_list, expanded_list_for_output, is_bundle, open, open_for_output, resolve,
    search_layers, verify, AxiomPolicy, DisallowedAxiom, Initial, InitialRequired, MissingAddress,
    Options, Premise, Selector, UnresolvedInitial, UnresolvedInitialEntry, Verdict,
};
use std::{
    collections::{HashMap, HashSet},
    fs,
    io::{BufRead, BufReader, Seek, SeekFrom, Write},
    path::Path,
};
use vlean_hash as h;
/// Open a regular input, checking its type before opening a possible pipe.
pub fn open_input(path: &Path) -> Result<fs::File> {
    let meta = path
        .metadata()
        .wrap_err_with(|| path.display().to_string())?;
    eyre::ensure!(meta.is_file(), "expected input file {}", path.display());
    fs::File::open(path).wrap_err_with(|| path.display().to_string())
}
#[derive(Debug)]
pub struct OutputConflict(std::path::PathBuf, std::path::PathBuf);
impl std::fmt::Display for OutputConflict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "output {:?} is input {:?}", self.0, self.1)
    }
}
impl std::error::Error for OutputConflict {}
pub fn distinct_output<'a>(out: &Path, paths: impl Iterator<Item = &'a Path>) -> Result<()> {
    use std::os::unix::fs::MetadataExt;
    let meta = match out.metadata() {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e).wrap_err_with(|| out.display().to_string()),
    };
    for path in paths {
        let input = path
            .metadata()
            .wrap_err_with(|| path.display().to_string())?;
        if (meta.dev(), meta.ino()) == (input.dev(), input.ino()) {
            return Err(OutputConflict(out.to_owned(), path.to_owned()).into());
        }
    }
    Ok(())
}
const CODEC: &str = "openvm-stark-v1";

#[derive(Default)]
pub struct Sets(HashMap<Vec<Hex>, usize>);
impl Sets {
    pub fn intern(&mut self, axioms: &[Hex], records: &mut Vec<Record>) -> usize {
        if let Some(&id) = self.0.get(axioms) {
            return id;
        }
        let id = self.0.len();
        self.0.insert(axioms.to_vec(), id);
        records.push(Record::Set {
            id,
            axioms: axioms.to_vec(),
        });
        id
    }
}

struct Node {
    hash: Hex,
    parent: Option<(usize, PathStep)>,
}
#[derive(Default)]
struct Layout {
    nodes: Vec<Node>,
    base: Option<usize>,
    leaves: Vec<(usize, usize, Hex)>,
}
impl Layout {
    fn push(&mut self, hash: Hex) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Node { hash, parent: None });
        id
    }
    fn branch(&mut self, l: usize, r: usize) -> usize {
        let left = self.nodes[l].hash;
        let right = self.nodes[r].hash;
        let id = self.push(h::node(&left.digest(), &right.digest()).into());
        for (child, step) in [(l, (0, right)), (r, (1, left))] {
            self.nodes[child].parent = Some((id, step))
        }
        id
    }
    fn canonical(&mut self, ids: &[usize]) -> usize {
        match ids {
            [] => self.push(Hex::empty()),
            [id] => *id,
            _ => {
                let (l, r) = ids.split_at(h::largest_power_of_two_below(ids.len()));
                let l = self.canonical(l);
                let r = self.canonical(r);
                self.branch(l, r)
            }
        }
    }
    fn path(&self, mut id: usize) -> Vec<PathStep> {
        let mut p = vec![];
        while let Some((parent, step)) = self.nodes[id].parent {
            p.push(step);
            id = parent
        }
        p
    }
}
#[derive(Default)]
struct Base64Check {
    digits: usize,
    pads: usize,
    last: u8,
}
impl Base64Check {
    fn chunk(&mut self, bytes: &[u8]) -> Result<()> {
        for &b in bytes {
            if b == b'=' {
                self.pads += 1;
                ensure!(self.pads <= 2, "invalid base64 padding");
                continue;
            }
            ensure!(self.pads == 0, "base64 after padding");
            self.last = match b {
                b'A'..=b'Z' => b - b'A',
                b'a'..=b'z' => 26 + b - b'a',
                b'0'..=b'9' => 52 + b - b'0',
                b'+' => 62,
                b'/' => 63,
                _ => bail!("invalid base64"),
            };
            self.digits += 1;
        }
        Ok(())
    }
    fn finish(&self) -> Result<()> {
        ensure!(
            (self.digits + self.pads).is_multiple_of(4)
                && match self.pads {
                    0 => true,
                    1 => self.last & 3 == 0,
                    2 => self.last & 15 == 0,
                    _ => false,
                },
            "noncanonical base64"
        );
        Ok(())
    }
}
pub struct Document {
    pub kind: Kind,
    pub before: Hex,
    pub after: Hex,
    records: Vec<Record>,
    sets: Vec<usize>,
    proof: Option<Vec<u8>>,
    layout: Layout,
}
impl Document {
    pub fn proof_bytes(&self) -> Result<&[u8]> {
        self.proof.as_deref().ok_or_eyre("missing proof")
    }
    pub fn records(&self) -> &[Record] {
        &self.records
    }
    pub fn read(mut input: impl BufRead) -> Result<Self> {
        Self::parse(&mut input)
    }
    /// Read the layout, checking proof framing without materializing backend proof bytes.
    pub fn read_layout(mut input: impl BufRead + Seek) -> Result<Self> {
        const PREFIX: &[u8] = br#"{"k":"proof","codec":"openvm-stark-v1","data":""#;
        let mut records = Vec::new();
        let mut line = String::new();
        loop {
            // The writer puts the base64 field last. Stream this common case with
            // bounded memory; ordinary JSON parsing also accepts reordered fields.
            if input.fill_buf()?.starts_with(PREFIX) {
                let pos = input.stream_position()?;
                input.consume(PREFIX.len());
                let mut check = Base64Check::default();
                loop {
                    let buf = input.fill_buf()?;
                    ensure!(!buf.is_empty(), "unterminated proof");
                    let end = buf.iter().position(|&b| matches!(b, b'"' | b'\\'));
                    let n = end.unwrap_or(buf.len());
                    check.chunk(&buf[..n])?;
                    input.consume(n);
                    if end.is_some() {
                        break;
                    }
                }
                let mut tail = [0; 3];
                if input.read_exact(&mut tail).is_ok() && tail == *b"\"}\n" {
                    check.finish()?;
                    records.push(Record::proof(&[]));
                    ensure!(input.fill_buf()?.is_empty(), "data after proof");
                    break;
                }
                // Reordered fields, escapes and whitespace use the ordinary wire grammar.
                input.seek(SeekFrom::Start(pos))?;
            }
            line.clear();
            if input.read_line(&mut line)? == 0 {
                break;
            }
            ensure!(
                line.ends_with('\n') && !line.ends_with("\r\n"),
                "invalid record terminator"
            );
            let mut record = Self::parse_record(&line, records.len() + 1)?;
            if let Record::Proof { data, .. } = &mut record {
                let mut check = Base64Check::default();
                check.chunk(data.as_bytes())?;
                check.finish()?;
                *data = String::new();
                ensure!(input.fill_buf()?.is_empty(), "data after proof");
            }
            records.push(record);
        }
        let doc = Self::from_records(records)?;
        ensure!(
            doc.kind != Kind::Claim,
            "initial must be a publication or list"
        );
        Ok(doc)
    }
    fn parse_record(line: &str, number: usize) -> Result<Record> {
        serde_json::from_str::<unique::UniqueFields>(line)
            .and_then(|_| serde_json::from_str(line))
            .map_err(|error| {
                let detail = error.to_string();
                let reason = detail
                    .rsplit_once(" at line ")
                    .map_or(detail.as_str(), |(message, _)| message);
                eyre::eyre!(
                    "invalid record on line {number}, column {}: {reason}",
                    error.column()
                )
            })
    }
    fn parse(input: &mut impl BufRead) -> Result<Self> {
        let mut records = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            if input.read_line(&mut line)? == 0 {
                break;
            }
            ensure!(
                line.ends_with('\n'),
                "line {}: missing LF",
                records.len() + 1
            );
            ensure!(
                !line.ends_with("\r\n"),
                "line {}: unexpected CR before LF",
                records.len() + 1
            );
            let record = Self::parse_record(&line, records.len() + 1)?;
            if records.is_empty() {
                // Records of another version need not parse.
                check_header(&record)?;
            }
            records.push(record)
        }
        Self::from_records(records)
    }
    pub fn from_records(records: Vec<Record>) -> Result<Self> {
        let header = records.first().ok_or_eyre(UNSUPPORTED_HEADER)?;
        let (kind, before, after) = &check_header(header)?;
        let (mut layout, mut stack) = (Layout::default(), Vec::new());
        let mut proof = None;
        let mut sets = vec![];
        let mut distinct = HashSet::new();
        let mut used = HashSet::new();
        let mut openings = 0;
        let mut hashes = vec![];
        for (idx, rec) in records.iter().enumerate().skip(1) {
            (|| -> Result<()> {
                ensure!(proof.is_none(), "data after proof");
                match rec {
                    Record::Set { id, axioms } => {
                        ensure!(
                            *id == sets.len() && distinct.insert(axioms),
                            "duplicate or out-of-order set"
                        );
                        if let Some(pair) = axioms.windows(2).find(|p| p[0] >= p[1]) {
                            bail!("axiom order: {} must be less than {}", pair[0], pair[1]);
                        }
                        hashes.push(h::axiom_set(
                            &axioms.iter().map(|v| v.digest()).collect::<Vec<_>>(),
                        )?);
                        sets.push(idx)
                    }
                    Record::Opening {
                        address,
                        info,
                        decl,
                        set,
                        ..
                    }
                    | Record::Leaf {
                        address,
                        info,
                        decl,
                        set,
                        ..
                    } => {
                        let is_open = matches!(rec, Record::Opening { .. });
                        ensure!(is_open == (*kind == Kind::Claim), "unexpected entry kind");
                        let set_hash = hashes.get(*set).ok_or_eyre("undefined set")?;
                        used.insert(*set);
                        let core = h::core(&address.digest(), &info.digest(), set_hash);
                        check_entry(rec, decl, *address, *info, core, *after)?;
                        if is_open {
                            openings += 1
                        } else {
                            let id = layout.push(h::leaf(&core).into());
                            layout.leaves.push((idx, id, core.into()));
                            stack.push(id)
                        }
                    }
                    Record::Empty {} if *kind != Kind::Claim => {
                        stack.push(layout.push(Hex::empty()))
                    }
                    Record::Base { root } if *kind != Kind::Claim => {
                        ensure!(
                            *root != Hex::empty() && layout.base.is_none(),
                            "invalid base {root}: expected a single nonempty base"
                        );
                        let id = layout.push(*root);
                        layout.base = Some(id);
                        stack.push(id)
                    }
                    Record::Node {} if *kind != Kind::Claim => {
                        let right = stack.pop().ok_or_eyre("node underflow")?;
                        let left = stack.pop().ok_or_eyre("node underflow")?;
                        stack.push(layout.branch(left, right))
                    }
                    Record::Proof { codec, data } if *kind != Kind::List => {
                        ensure!(codec == CODEC, "unknown proof codec");
                        proof = Some(STANDARD.decode(data)?)
                    }
                    _ => bail!("unexpected record for {kind}"),
                }
                Ok(())
            })()
            .wrap_err_with(|| format!("line {}", idx + 1))?;
        }
        if let Some(id) = (0..sets.len()).find(|id| !used.contains(id)) {
            bail!("unused set {id} on line {}", sets[id] + 1);
        }
        ensure!(
            proof.is_some() == (*kind != Kind::List),
            "end of file after line {}: missing proof",
            records.len()
        );
        match kind {
            Kind::Claim => ensure!(openings > 0, "line 1: expected at least one opening"),
            _ => {
                let root = if *kind == Kind::List {
                    ensure!(
                        *before == Hex::empty(),
                        "line 1: list must start at {}, found {before}",
                        Hex::empty()
                    );
                    layout.canonical(&stack)
                } else {
                    ensure!(
                        stack.len() == 1 && !layout.leaves.is_empty(),
                        "end of layout at line {}: expected one tree with local leaves, found {} stack items and {} local leaves",records.len(),stack.len(),layout.leaves.len()
                    );
                    stack[0]
                };
                if let Some(id) = layout.base {
                    ensure!(
                        matches!(layout.nodes[id].parent, Some((parent,(0,_))) if parent==root),
                        "line {}: base {} must be left child of root",
                        records
                            .iter()
                            .position(|r| matches!(r, Record::Base { .. }))
                            .unwrap()
                            + 1,
                        layout.nodes[id].hash
                    )
                }
                ensure!(
                    layout.nodes[root].hash == *after,
                    "line 1 layout root mismatch: declared {after}, computed {}",
                    layout.nodes[root].hash
                )
            }
        }
        Ok(Self {
            kind: *kind,
            before: *before,
            after: *after,
            records,
            sets,
            layout,
            proof,
        })
    }
    pub fn load(path: &Path) -> Result<Self> {
        Self::read(BufReader::new(open_input(path)?))
            .wrap_err_with(|| format!("read {}", path.display()))
    }
    /// The openings of a claim.
    pub fn openings(&self) -> impl Iterator<Item = Opened<'_>> {
        self.records.iter().filter_map(|record| {
            let Record::Opening {
                address,
                info,
                decl,
                set,
                path,
                ..
            } = record
            else {
                return None;
            };
            let axioms = self.axioms(*set);
            let digests: Vec<_> = axioms.iter().map(|axiom| axiom.digest()).collect();
            let set = h::axiom_set(&digests).expect("validated axiom set");
            Some(Opened {
                address: *address,
                info: *info,
                core: h::core(&address.digest(), &info.digest(), &set).into(),
                decl,
                axioms,
                path,
            })
        })
    }
    /// The layout of a publication or list as a list from the empty tree.
    pub fn into_list(self) -> Result<Self> {
        let mut records = self.records;
        records[0] = Record::header(Kind::List, Hex::empty(), self.after);
        records.retain(|record| !matches!(record, Record::Proof { .. }));
        Self::from_records(records)
    }
    /// The axioms of a set by its position.
    pub fn axioms(&self, id: usize) -> &[Hex] {
        let Record::Set { axioms, .. } = &self.records[self.sets[id]] else {
            unreachable!()
        };
        axioms
    }
    pub fn write(&self, mut out: impl Write) -> Result<()> {
        for r in &self.records {
            serde_json::to_writer(&mut out, r)?;
            out.write_all(b"\n")?;
        }
        out.flush()?;
        Ok(())
    }
    pub fn save(&self, path: &Path) -> Result<()> {
        save(path, |file| self.write(std::io::BufWriter::new(file)))
    }
}

/// Write a file at once, in place of an existing one.
pub fn save(path: &Path, write: impl FnOnce(&fs::File) -> Result<()>) -> Result<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    loop {
        let tmp = path.with_file_name(format!(
            ".vlean-{}-{}.tmp",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        if tmp == path {
            continue;
        }
        let file = match fs::File::create_new(&tmp) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e).wrap_err_with(|| format!("write {}", path.display())),
        };
        let result = write(&file)
            .and_then(|_| Ok(file.sync_all()?))
            .and_then(|_| Ok(fs::rename(&tmp, path)?));
        if result.is_err() {
            let _ = fs::remove_file(tmp);
        }
        return result.wrap_err_with(|| format!("write {}", path.display()));
    }
}
const UNSUPPORTED_HEADER: &str = "line 1: missing or unsupported vlean header";

/// The kind and roots of a file in a format this reader knows.
fn check_header(record: &Record) -> Result<(Kind, Hex, Hex)> {
    let Record::Header {
        format,
        version,
        hash_version: h::HASH_VERSION,
        kind,
        before,
        after,
    } = record
    else {
        bail!(UNSUPPORTED_HEADER)
    };
    ensure!(
        format == "vlean",
        "line 1: expected vlean format, found {format:?}"
    );
    ensure!(
        (*kind, *version) != (Kind::Claim, 1),
        "line 1: this claim does not name its theorems; open it again from its publication"
    );
    ensure!(*version == kind.version(), UNSUPPORTED_HEADER);
    Ok((*kind, *before, *after))
}

fn check_entry(
    rec: &Record,
    decl: &Declaration,
    address: Hex,
    info: Hex,
    core: h::Digest,
    after: Hex,
) -> Result<()> {
    ensure!(
        interface(decl)? == (address, info),
        "declaration preimage mismatch"
    );
    if let Record::Opening { name, path, .. } = rec {
        ensure!(
            name.parse::<ExportName>()
                .is_ok_and(|n| n.shortest() == Some(name) && n.digest() == declaration_name(decl)),
            "opening name {name:?} differs from the declaration's"
        );
        let mut value = h::leaf(&core);
        for &(dir, s) in path {
            value = match dir {
                0 => h::node(&value, &s.digest()),
                1 => h::node(&s.digest(), &value),
                _ => bail!("invalid path direction"),
            }
        }
        ensure!(value == after.digest(), "opening root mismatch");
    }
    Ok(())
}

/// One opened leaf of a claim, with its path from the leaf up.
pub struct Opened<'a> {
    pub address: Hex,
    pub info: Hex,
    pub core: Hex,
    pub decl: &'a Declaration,
    pub axioms: &'a [Hex],
    pub path: &'a [PathStep],
}

#[cfg(test)]
mod tests;
