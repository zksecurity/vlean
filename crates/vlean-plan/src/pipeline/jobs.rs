use super::{boundaries, certificate_path, certificates, publish, publish_file_to};
use crate::{
    pieces,
    select::{choose_layout, LayoutTier},
    tree::Arena,
    Budget, LayoutPolicy, Plan, Words,
};
use bincode::Options;
use eyre::{ensure, OptionExt, Result, WrapErr};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, HashSet},
    fs::{self, File},
    io::{self, BufReader, BufWriter, Read, Write},
    path::{Path, PathBuf},
};
use vlean_cert::{Certificate, Format};
use vlean_hash as h;
use vlean_verify::wire::open_input;

const LIMIT: u64 = 1 << 30;

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub(super) struct Id(pub(super) String);

impl Id {
    pub(super) fn path(&self, run: &Path) -> Result<PathBuf> {
        ensure!(
            self.0.len() == 64
                && self
                    .0
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
            "invalid job file checksum"
        );
        Ok(run.join("jobs").join(&self.0))
    }

    pub(super) fn read<T: DeserializeOwned>(&self, run: &Path) -> Result<T> {
        self.decode(run, |input| Ok(serde_json::from_reader(input)?))
    }

    pub(super) fn openings<T: DeserializeOwned>(&self, run: &Path) -> Result<T> {
        self.decode(run, |input| {
            Ok(bincode::DefaultOptions::new()
                .with_fixint_encoding()
                .with_limit(LIMIT)
                .deserialize_from(input)?)
        })
    }

    pub(super) fn certificate(&self, run: &Path) -> Result<Certificate> {
        self.decode(run, |r| Ok(Certificate::read(r, Format::Bincode, LIMIT)?))
    }

    pub(super) fn cached_certificate(&self, path: &Path) -> Result<Certificate> {
        super::certificates::read_checked(path, |digest, _| {
            digest
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
                == self.0
        })
    }

    fn decode<T>(
        &self,
        run: &Path,
        decode: impl FnOnce(&mut BufReader<HashReader>) -> Result<T>,
    ) -> Result<T> {
        let path = self.path(run)?;
        let mut reader = BufReader::new(HashReader {
            file: open_input(&path)?.take(LIMIT + 1),
            hash: Sha256::new(),
        });
        let result = decode(&mut reader).wrap_err_with(|| format!("read job input {path:?}"))?;
        ensure!(
            io::copy(&mut reader, &mut io::sink())? == 0,
            "trailing job bytes"
        );
        self.checksum(&reader.into_inner())?;
        Ok(result)
    }

    pub(super) fn check(&self, run: &Path) -> Result<()> {
        self.check_file(&self.path(run)?)
    }

    pub(super) fn check_file(&self, path: &Path) -> Result<()> {
        let mut reader = HashReader {
            file: open_input(path)?.take(LIMIT + 1),
            hash: Sha256::new(),
        };
        io::copy(&mut reader, &mut io::sink())?;
        self.checksum(&reader)
    }

    pub(super) fn install_certificate(&self, run: &Path) -> Result<()> {
        let dest = certificate_path(run, &self.0);
        let directory = run.join("certificates");
        if !certificates::cache_directory_exists(&directory)? {
            fs::create_dir_all(&directory)?;
        }
        if self.check_file(&dest).is_err() {
            if fs::hard_link(self.path(run)?, &dest).is_ok() {
                return Ok(());
            }
            publish(&dest, |w| {
                self.decode(run, |r| {
                    io::copy(r, w)?;
                    Ok(())
                })
            })?;
        }
        Ok(())
    }

    fn checksum(&self, reader: &HashReader) -> Result<()> {
        ensure!(reader.file.limit() > 0, "job input exceeds file size limit");
        ensure!(
            format!("{:x}", reader.hash.clone().finalize()) == self.0,
            "job input checksum differs"
        );
        Ok(())
    }
}

struct HashReader {
    file: io::Take<File>,
    hash: Sha256,
}

impl Read for HashReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.file.read(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
}

struct HashWriter(File, Sha256, u64);

impl Write for HashWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() as u64 > LIMIT - self.2 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "job input exceeds file size limit",
            ));
        }
        let n = self.0.write(buf)?;
        self.1.update(&buf[..n]);
        self.2 += n as u64;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.flush()
    }
}

fn save(run: &Path, write: impl FnOnce(&mut BufWriter<HashWriter>) -> Result<()>) -> Result<Id> {
    let path = run.join("jobs/staged");
    publish_file_to(&path, |file| {
        let mut w = BufWriter::new(HashWriter(file, Sha256::new(), 0));
        write(&mut w)?;
        w.flush()?;
        w.get_ref().0.sync_all()?;
        let id = Id(format!("{:x}", w.get_ref().1.clone().finalize()));
        Ok((id.path(run)?, id))
    })
}

pub(crate) fn archive_cut(run: &Path, certificate: &Certificate) -> Result<String> {
    Ok(save(run, |w| Ok(certificate.write(w, Format::Bincode)?))?.0)
}

pub(crate) fn check_cut_archive(run: &Path, archive: &str) -> Result<()> {
    Id(archive.to_owned()).check(run)
}

pub(super) fn json(run: &Path, value: &impl Serialize) -> Result<Id> {
    save(run, |w| Ok(serde_json::to_writer(w, value)?))
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub(super) struct Index {
    pub(super) batches: Vec<Id>,
    pub(super) joins: BTreeMap<usize, Id>,
    inputs: Vec<Id>,
}

impl Index {
    pub(super) fn check(&self, run: &Path) -> Result<()> {
        for id in self.ids() {
            id.check(run)?;
        }
        Ok(())
    }

    fn ids(&self) -> impl Iterator<Item = &Id> {
        self.batches
            .iter()
            .chain(self.joins.values())
            .chain(&self.inputs)
    }

    pub(super) fn prune(&self, run: &Path) -> Result<()> {
        self.prune_with(run, None)
    }

    pub(super) fn prune_with(&self, run: &Path, other: Option<&Self>) -> Result<()> {
        let kept: HashSet<_> = self
            .ids()
            .chain(other.into_iter().flat_map(Self::ids))
            .map(|id| id.0.as_str())
            .collect();
        let dir = run.join("jobs");
        match dir.symlink_metadata() {
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
            meta => ensure!(meta?.is_dir(), "expected a job directory at {dir:?}"),
        }
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let name = entry.file_name();
            if entry.file_type()?.is_file()
                && name.to_str().is_some_and(|s| {
                    (s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) && !kept.contains(s))
                        || s == "staged"
                        || s.starts_with("staged.partial-")
                })
            {
                fs::remove_file(entry.path())?;
            }
        }
        Ok(())
    }
}

#[derive(Serialize, Deserialize)]
pub(super) struct BatchJob {
    pub(super) index: usize,
    pub(super) budget: Budget,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) layout: Option<LayoutPolicy>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) tier: Option<LayoutTier>,
    #[serde(default)]
    pub(super) rows: u64,
    #[serde(default)]
    pub(super) estimate_mib: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) kernel_shape: Option<crate::cut::KernelShape>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(super) extended_recording: bool,
    pub(super) key: String,
    pub(super) indices: Vec<usize>,
    pub(super) initial: Id,
    pub(super) source_exports: Vec<Words>,
    pub(super) imports: Vec<Words>,
    pub(super) export_payloads: Vec<[Words; 3]>,
    pub(super) import_root: Words,
    pub(super) export_root: Words,
    pub(super) before: Words,
    pub(super) after: Words,
    pub(super) link: Id,
    pub(super) piece: Option<PieceJob>,
}

impl BatchJob {
    pub(super) fn check_layout(
        &self,
        budget: Budget,
        layout: Option<LayoutPolicy>,
    ) -> Result<Budget> {
        ensure!(
            self.budget == budget,
            "job budget differs from the run ceiling"
        );
        ensure!(
            self.layout == layout,
            "job layout policy differs from the run binding"
        );
        if let Some(policy) = layout {
            policy.validate(budget)?;
            ensure!(!self.indices.is_empty(), "missing job admission units");
            let shape = self.kernel_shape.ok_or_eyre("missing job trace shape")?;
            ensure!(
                shape.gkr_leaves.is_power_of_two()
                    && self.estimate_mib == Budget::padded_mib(shape.padded_cells),
                "invalid job trace measurement"
            );
            let tier = choose_layout(
                self.indices.len(),
                self.piece.is_some(),
                self.rows,
                shape,
                budget,
                layout,
            )?;
            ensure!(
                self.tier == Some(tier),
                "job tier differs from the measured layout"
            );
            Ok(tier.budget(budget, layout))
        } else {
            ensure!(self.tier.is_none(), "legacy job has a layout tier");
            Ok(budget)
        }
    }

    pub(super) fn effective_budget(&self) -> Result<Budget> {
        self.check_layout(self.budget, self.layout)
    }
}

#[derive(Serialize, Deserialize)]
pub(super) struct PieceJob {
    pub(super) source: Id,
    pub(super) imports: Vec<pieces::Occurrence>,
    pub(super) exports: Vec<pieces::Occurrence>,
}

#[derive(Serialize, Deserialize)]
pub(super) struct LinkData<I, P> {
    pub(super) imports: I,
    pub(super) anchor: Words,
    pub(super) anchor_path: P,
    pub(super) append: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Child {
    pub(super) index: usize,
    pub(super) layer: u8,
    pub(super) after: Words,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) preview_before: Option<Words>,
}

#[derive(Serialize, Deserialize)]
pub(super) struct JoinJob {
    pub(super) index: usize,
    pub(super) layer: u8,
    pub(super) before: Words,
    pub(super) after: Words,
    pub(super) children: Vec<Child>,
    pub(super) prune: Option<Id>,
}

fn prefix_roots(plan: &Plan, arena: &mut Arena, base: usize) -> Result<()> {
    let logical = plan
        .manifest
        .batches
        .iter()
        .map(|batch| arena.batch(batch))
        .collect::<Result<Vec<_>>>()?;
    let append = |arena: &mut Arena, before: usize, added: usize| {
        if arena.nodes[before].digest == h::empty() {
            added
        } else {
            arena.node(before, added)
        }
    };
    let mut previous = Vec::new();
    let mut logical_count = 0;
    let mut root = base;
    let empty_axioms = h::to_u32s(&h::axiom_set(&[])?);
    for (i, batch) in plan.batches.iter().enumerate() {
        let count = plan.logical_index(i);
        if count != logical_count {
            logical_count = count;
            previous.clear();
            let tree = arena.canonical(logical.get(..count).ok_or_eyre("manifest batch count")?);
            root = append(arena, base, tree);
        }
        let before = if previous.is_empty() {
            root
        } else {
            let tree = arena.canonical(&previous);
            append(arena, root, tree)
        };
        ensure!(
            arena.words(before) == batch.before,
            "reconstructed job before root"
        );
        if plan.pieces.contains_key(&i) && plan.logical_index(i + 1) == count {
            ensure!(
                batch.export_payloads.iter().all(|v| v[2] == empty_axioms),
                "judgment axiom convention"
            );
            let leaves = batch
                .export_payloads
                .iter()
                .map(|&[address, info, _]| {
                    arena.leaf(&crate::Entry {
                        name: String::new(),
                        address,
                        info,
                        axioms: vec![],
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            previous.push(arena.canonical(&leaves));
        }
    }
    Ok(())
}

#[derive(Clone)]
pub(crate) struct BatchWriter {
    initial: Id,
    budget: Budget,
    layout: Option<LayoutPolicy>,
    pub(super) index: Index,
    keys: BatchKeys,
}

impl BatchWriter {
    pub(crate) fn new(run: &Path, plan: &Plan) -> Result<Self> {
        let dir = run.join("jobs");
        fs::create_dir_all(&dir)?;
        ensure!(
            !dir.symlink_metadata()?.is_symlink(),
            "job directory is a symbolic link"
        );
        let mut index = Index::default();
        let mut arena = Arena::default();
        arena.before(&plan.manifest)?;
        let mut passed: Vec<_> = arena.entries.keys().map(h::to_u32s).collect();
        passed.sort_unstable();
        let initial = json(run, &passed)?;
        index.inputs.push(initial.clone());
        Ok(Self {
            initial,
            budget: plan.budget,
            layout: plan.layout,
            index,
            keys: Vec::new(),
        })
    }

    pub(super) fn retain_certificates(&self, run: &Path, keep: &mut HashSet<PathBuf>) {
        for (key, source) in &self.keys {
            let path = certificate_path(run, source.as_ref().map_or(key, |source| &source.0));
            if source.is_none() {
                keep.insert(path.with_extension("check"));
            }
            keep.insert(path);
        }
    }

    pub(crate) fn push(
        &mut self,
        run: &Path,
        i: usize,
        batch: &crate::Batch,
        entries: &[crate::Entry],
        piece: Option<&pieces::Materialized>,
    ) -> Result<(&str, Option<bool>)> {
        ensure!(
            i == self.keys.len(),
            "batch jobs must be published in export order"
        );
        batch.check_paths()?;
        let source_exports = entries
            .iter()
            .map(|entry| Ok(h::to_u32s(&entry.core()?)))
            .collect::<Result<_>>()?;
        let mut cut_ready = None;
        let piece = piece
            .map(|piece| -> Result<_> {
                let source = if let Some(archive) = &piece.archive {
                    Id(archive.clone())
                } else {
                    let witness = piece
                        .certificate
                        .as_ref()
                        .ok_or_eyre("missing cut witness")?;
                    Id(archive_cut(run, witness)?)
                };
                let installed = source.install_certificate(run);
                cut_ready = Some(installed.is_ok());
                if let Err(error) = installed {
                    eprintln!("cannot retain cut certificate {i}: {error:#}");
                }
                Ok(PieceJob {
                    source,
                    imports: piece.imports.clone(),
                    exports: piece.exports.clone(),
                })
            })
            .transpose()?;
        let (imports, exports) = boundaries(batch)?;
        let tier = self
            .layout
            .map(|_| {
                choose_layout(
                    batch.indices.len(),
                    piece.is_some(),
                    batch.rows,
                    batch.kernel_shape.ok_or_eyre("missing job trace shape")?,
                    self.budget,
                    self.layout,
                )
            })
            .transpose()?;
        let link = save(run, |w| {
            Ok(bincode::DefaultOptions::new()
                .with_fixint_encoding()
                .serialize_into(
                    w,
                    &LinkData {
                        imports: &batch.imports,
                        anchor: batch.anchor,
                        anchor_path: &batch.anchor_path,
                        append: batch.append,
                    },
                )?)
        })?;
        let job = BatchJob {
            index: i,
            budget: self.budget,
            layout: self.layout,
            tier,
            rows: batch.rows,
            estimate_mib: batch.estimate_mib,
            kernel_shape: batch.kernel_shape,
            extended_recording: batch.extended_recording,
            key: certificates::key(&imports, &exports),
            indices: batch.indices.clone(),
            initial: self.initial.clone(),
            source_exports,
            imports: batch.imports.iter().map(|p| p.core).collect(),
            export_payloads: batch.export_payloads.clone(),
            import_root: h::to_u32s(&imports),
            export_root: h::to_u32s(&exports),
            before: batch.before,
            after: batch.after,
            link,
            piece,
        };
        self.index.batches.push(json(run, &job)?);
        self.index.inputs.push(job.link);
        let source = job.piece.map(|piece| piece.source);
        self.index.inputs.extend(source.iter().cloned());
        self.keys.push((job.key, source));
        Ok((&self.index.batches.last().unwrap().0, cut_ready))
    }
}

type BatchKeys = Vec<(String, Option<Id>)>;

pub(super) fn save_all(
    run: &Path,
    plan: &Plan,
    batches: Option<BatchWriter>,
) -> Result<(Index, BatchKeys)> {
    let mut arena = Arena::default();
    let base = arena.before(&plan.manifest)?;
    ensure!(
        plan.logical_index(plan.batches.len()) == plan.manifest.batches.len(),
        "manifest batch count"
    );
    Arena::default().read(&plan.manifest)?;
    prefix_roots(plan, &mut arena, base)?;
    let mut writer = if let Some(writer) = batches {
        ensure!(
            writer.budget == plan.budget && writer.layout == plan.layout,
            "batch writer policy differs from the plan"
        );
        ensure!(
            writer.keys.len() == plan.batches.len(),
            "missing accepted batch descriptor"
        );
        writer
    } else {
        BatchWriter::new(run, plan)?
    };
    for i in writer.keys.len()..plan.batches.len() {
        writer.push(
            run,
            i,
            &plan.batches[i],
            &plan.manifest.batches[plan.logical_index(i)],
            plan.pieces.get(&i),
        )?;
    }
    let BatchWriter {
        mut index, keys, ..
    } = writer;
    for (i, n) in plan.nodes.iter().enumerate() {
        if let Some(b) = n.batch {
            ensure!(
                n.before == plan.batches[b].before && n.after == plan.batches[b].after,
                "link endpoints"
            );
            continue;
        }
        ensure!(n.children.iter().all(|&j| j < i), "invalid join order");
        ensure!(
            plan.nodes[*n.children.first().ok_or_eyre("join without a child")?].before == n.before,
            "join before root"
        );
        let children = n
            .children
            .iter()
            .map(|&j| {
                let node = &plan.nodes[j];
                Child {
                    index: node.batch.unwrap_or(j),
                    layer: node.layer,
                    after: node.after,
                    preview_before: None,
                }
            })
            .collect();
        let prune = plan
            .prunes
            .get(&i)
            .map(|prune| {
                ensure!(n.children.len() == 1, "prune needs one child");
                prune.check(plan.nodes[n.children[0]].after, n.after)?;
                let id = json(run, prune)?;
                index.inputs.push(id.clone());
                Ok::<_, eyre::Report>(id)
            })
            .transpose()?;
        let job = JoinJob {
            index: i,
            layer: n.layer,
            before: n.before,
            after: n.after,
            children,
            prune,
        };
        index.joins.insert(i, json(run, &job)?);
    }
    File::open(run.join("jobs"))?.sync_all()?;
    Ok((index, keys))
}

/// A completed aligned range can only be used as a child of a larger range.
/// Its incoming lift may depend on the sibling, not on completion order.
#[derive(Default)]
pub(crate) struct JoinFrontier {
    pending: Vec<(usize, Child)>,
    next: usize,
}

#[derive(Serialize, Deserialize)]
pub(super) struct JoinReady {
    pub(super) index: usize,
    pub(super) job: Id,
}

impl JoinFrontier {
    pub(crate) fn push(&mut self, run: &Path, plan: &Plan, start: usize) -> Result<()> {
        let mut segment = Vec::<Child>::new();
        for (i, node) in plan.nodes.iter().enumerate().skip(start) {
            let child = if let Some(batch) = node.batch {
                Child {
                    index: batch,
                    layer: 0,
                    after: node.after,
                    preview_before: Some(node.before),
                }
            } else {
                let prune = plan.prunes.get(&i).map(|p| json(run, p)).transpose()?;
                let children = node
                    .children
                    .iter()
                    .map(|&child| {
                        child
                            .checked_sub(start)
                            .and_then(|i| segment.get(i))
                            .cloned()
                            .ok_or_eyre("early cut join child is not in this segment")
                    })
                    .collect::<Result<_>>()?;
                self.emit(run, node.layer, node.before, node.after, children, prune)?
            };
            segment.push(child);
        }
        let mut end = segment.pop().ok_or_eyre("missing accepted logical end")?;
        let mut size = 1;
        while self.pending.last().is_some_and(|(span, _)| *span == size) {
            let (_, mut left) = self.pending.pop().unwrap();
            while left.layer < end.layer {
                left = self.combine(run, vec![left])?;
            }
            while end.layer < left.layer {
                end = self.combine(run, vec![end])?;
            }
            end = self.combine(run, vec![left, end])?;
            size *= 2;
        }
        self.pending.push((size, end));
        Ok(())
    }

    fn combine(&mut self, run: &Path, children: Vec<Child>) -> Result<Child> {
        let left = &children[0];
        let right = children.last().unwrap();
        self.emit(
            run,
            (left.layer + 1).min(2),
            left.preview_before.unwrap(),
            right.after,
            children,
            None,
        )
    }

    fn emit(
        &mut self,
        run: &Path,
        layer: u8,
        before: Words,
        after: Words,
        children: Vec<Child>,
        prune: Option<Id>,
    ) -> Result<Child> {
        let index = self.next;
        self.next += 1;
        let rearrange = prune.is_some();
        let job = json(
            run,
            &JoinJob {
                index,
                layer,
                before,
                after,
                children,
                prune,
            },
        )?;
        println!(
            "{}",
            serde_json::json!({"event": "plan_join", "index": index, "job": job, "rearrange": rearrange})
        );
        Ok(Child {
            index,
            layer,
            after,
            preview_before: Some(before),
        })
    }
}
