//! One registry per input. The global IDs are offsets in this file. Matching
//! rows share storage, but each declaration still needs its own successful
//! replay, including the actual premises used by each occurrence.
mod index;
mod normalize;
mod storage;

use super::{members, Recorder};
use eyre::{ensure, OptionExt, Result, WrapErr};
use normalize::Term;
use serde::{Deserialize, Serialize};
use std::path::Path;
use std::sync::mpsc::sync_channel;
use vlean_cert::Certificate;

/// One root per admission unit, including all members of an inductive block.
#[derive(Debug, Serialize, Deserialize)]
pub struct Root {
    pub names: Vec<String>,
    pub rows: u64,
    pos: u64,
}

#[derive(Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stats {
    pub units: u64,
    pub occurrences: u64,
    pub unique_rules: u64,
    pub unique_nodes: u64,
}

#[derive(Serialize, Deserialize)]
struct Directory {
    input_sha256: [u8; 32],
    roots: Vec<Root>,
    stats: Stats,
}

impl Recorder {
    /// Record every addressable unit. Workers can run ahead on small terms,
    /// but must wait for the writer after filling their row allowance.
    /// The writer interns in export order, independent of scheduling.
    pub fn export(&self, path: &Path, workers: usize) -> Result<Stats> {
        let count = self.declarations().len();
        ensure!(
            count > 0 && workers > 0,
            "expected declarations and a positive worker count"
        );
        let workers = workers.min(count);
        let mut writer = storage::Writer::create(path)?;
        let mut dir = Directory {
            input_sha256: self.input_sha256,
            roots: Vec::with_capacity(count),
            stats: Stats::default(),
        };
        std::thread::scope(|scope| -> Result<()> {
            let mut receivers = Vec::new();
            for worker in 0..workers {
                let (send, receive) = sync_channel(64);
                let (ack, resume) = sync_channel(1);
                receivers.push((receive, ack));
                std::thread::Builder::new()
                    .stack_size(128 << 20)
                    .spawn_scoped(scope, move || {
                        let mut r = self.worker();
                        let mut pending = 0;
                        for i in (worker..count).step_by(workers) {
                            let outcome = r.emit(&[i]);
                            pending += outcome.as_ref().map_or(0, |c| c.rules.len());
                            // At most one oversized term and 32k small rows
                            // can be queued per worker. Disconnect cancels both waits.
                            let wait = pending >= 32768 || outcome.is_err();
                            if send.send((outcome, wait)).is_err()
                                || (wait && resume.recv().is_err())
                            {
                                break;
                            }
                            if wait {
                                pending = 0;
                            }
                        }
                    })?;
            }
            let mut encoded = Vec::new();
            let mut shapes = normalize::Shapes::default();
            for i in 0..count {
                let names: Vec<_> = members(&self.declarations()[i])
                    .into_iter()
                    .map(|c| self.name(c))
                    .collect();
                let (receive, ack) = &receivers[i % workers];
                let (outcome, wait) = receive.recv()?;
                let cert =
                    outcome.wrap_err_with(|| format!("recording unit {i} ({})", names[0]))?;
                let rows = cert.rules.len() as u64;
                let term = normalize::encode(i, cert, &mut shapes, |node| {
                    encoded.clear();
                    encoded = postcard::to_extend(node, std::mem::take(&mut encoded))?;
                    let (id, fresh) = writer.intern(&encoded)?;
                    if fresh {
                        dir.stats.unique_nodes += 1;
                        dir.stats.unique_rules += u64::from(node.is_rule());
                    }
                    Ok(id)
                })?;
                let pos = writer.frame(&postcard::to_stdvec(&term)?)?;
                dir.roots.push(Root { names, rows, pos });
                dir.stats.occurrences += rows;
                dir.stats.units += 1;
                if wait {
                    ack.send(())?;
                }
            }
            Ok(())
        })?;
        writer.finish(&dir)?;
        Ok(dir.stats)
    }
}

pub struct Registry {
    directory: Directory,
    reader: storage::Reader,
}

pub struct Derivation {
    pub certificate: Certificate,
    /// Global row ID for each local occurrence in the certificate.
    pub rules: Vec<u64>,
}

impl Derivation {
    /// Resolve actual premise lookups to global IDs by replaying the term.
    /// A rank is a height and can appear on many different conclusions.
    pub fn dependencies(&self) -> Result<Vec<Vec<u64>>> {
        ensure!(
            self.rules.len() == self.certificate.rules.len(),
            "wrong row count"
        );
        let observed = vlean_refcheck::dependencies::observe_piece(&self.certificate)?;
        Ok(observed
            .into_iter()
            .map(|row| {
                row.premises
                    .into_iter()
                    .map(|e| self.rules[e.provider])
                    .collect()
            })
            .collect())
    }
}

impl Registry {
    /// Check the version and checksum. The size limit applies to the encoded directory.
    pub fn open(path: &Path, directory_limit: u64) -> Result<Self> {
        let (reader, directory) = storage::Reader::open(path, directory_limit)?;
        ensure!(
            !directory.roots.is_empty() && directory.stats.units == directory.roots.len() as u64,
            "invalid root directory"
        );
        Ok(Self { reader, directory })
    }
    /// The verified footer digest, covering everything before the digest itself.
    pub fn checksum(&self) -> [u8; 32] {
        self.reader.checksum
    }

    /// The registry's claim about the original NDJSON bytes.
    pub fn input_sha256(&self) -> [u8; 32] {
        self.directory.input_sha256
    }
    pub fn roots(&self) -> &[Root] {
        &self.directory.roots
    }
    pub fn stats(&self) -> &Stats {
        &self.directory.stats
    }

    fn term(&mut self, i: usize, limit: &mut u64) -> Result<Term> {
        let root = self
            .directory
            .roots
            .get(i)
            .ok_or_eyre("unit outside registry")?;
        let term: Term = self.reader.read(root.pos, limit)?;
        ensure!(
            term.rules.len() as u64 == root.rows,
            "wrong registry row count"
        );
        Ok(term)
    }

    /// Find overlaps without decoding the rule bodies or loading the library.
    pub fn rule_ids(&mut self, i: usize, mut byte_limit: u64) -> Result<Vec<u64>> {
        Ok(self.term(i, &mut byte_limit)?.rules)
    }

    /// Stream the prefix of a term containing its rule IDs, repetitions included.
    /// The byte limit covers the entire term frame. Only use these IDs as hints.
    /// This skips the local store layout and does not check the referenced nodes.
    pub fn visit_rule_ids(
        &mut self,
        i: usize,
        byte_limit: u64,
        visit: impl FnMut(u64),
    ) -> Result<()> {
        let root = self
            .directory
            .roots
            .get(i)
            .ok_or_eyre("unit outside registry")?;
        self.reader
            .visit_rules(root.pos, root.rows, byte_limit, visit)
    }

    /// Rebuild one untrusted certificate under a cumulative encoded byte limit.
    /// Replay and check the statement before accepting any derivation.
    pub fn read(&mut self, i: usize, mut byte_limit: u64) -> Result<Derivation> {
        let term = self.term(i, &mut byte_limit)?;
        let certificate = normalize::decode(&term, |id| self.reader.read(id, &mut byte_limit))?;
        Ok(Derivation {
            certificate,
            rules: term.rules,
        })
    }
}

/// Sample normalized rule identities without retaining a registry. Each
/// reference is the fingerprint of its target. These approximate IDs are
/// diagnostics only and must never be used for reconstruction or replay.
pub fn sample_rules(unit: usize, cert: Certificate) -> Result<Vec<u64>> {
    use std::hash::{DefaultHasher, Hasher};
    let mut samples = Vec::new();
    let mut encoded = Vec::new();
    normalize::encode(unit, cert, &mut normalize::Shapes::default(), |node| {
        let mut h = DefaultHasher::new();
        encoded.clear();
        encoded = postcard::to_extend(node, std::mem::take(&mut encoded))?;
        h.write(&encoded);
        let id = h.finish();
        if node.is_rule() && id & 4095 == 0 {
            samples.push(id);
        }
        Ok(id)
    })?;
    Ok(samples)
}
