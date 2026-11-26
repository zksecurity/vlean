use super::{note_certificate_check, path, publish, publish_file};
use crate::Plan;
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    fs::{self, File},
    io::{self, BufWriter, Read, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use vlean_cert::{Certificate, Format};
use vlean_hash as h;

pub(super) fn key(imports: &h::Digest, exports: &h::Digest) -> String {
    h::to_u32s(&h::compress(imports, exports))
        .map(|x| format!("{x:08x}"))
        .concat()
}

pub(super) const CERTIFICATE_LIMIT: u64 = 1 << 30;

#[derive(Serialize, Deserialize)]
struct Check {
    key: String,
    digest: [u8; 32],
    rows: u64,
    bytes: u64,
    writing: Duration,
}

fn fingerprint(dest: &Path) -> Result<([u8; 32], u64)> {
    let mut file = File::open(dest)?.take(CERTIFICATE_LIMIT + 1);
    let mut sha = Sha256::new();
    let bytes = io::copy(&mut file, &mut sha)?;
    ensure!(
        bytes <= CERTIFICATE_LIMIT,
        "certificate exceeds file size limit"
    );
    Ok((sha.finalize().into(), bytes))
}

fn open_check(dest: &Path) -> Result<Check> {
    Ok(serde_json::from_reader(
        File::open(dest.with_extension("check"))?.take(1024),
    )?)
}

pub(super) fn matches_check(dest: &Path, max_rows: u64) -> Option<bool> {
    let check = open_check(dest).ok()?;
    Some(
        dest.file_stem()
            .is_some_and(|key| key == check.key.as_str())
            && check.rows <= max_rows
            && fingerprint(dest).is_ok_and(|pair| pair == (check.digest, check.bytes)),
    )
}

pub(crate) struct Candidates {
    dir: PathBuf,
}

impl Candidates {
    pub(crate) fn new(run: &Path) -> Result<Self> {
        let dir = run.join("certificates");
        fs::create_dir_all(&dir)?;
        let candidates = Self { dir };
        candidates.clear()?;
        Ok(candidates)
    }

    pub(crate) fn clear(&self) -> Result<()> {
        prune_directory(&self.dir, &HashSet::new())
    }

    pub(crate) fn chunk(&self, index: usize) -> PathBuf {
        self.dir.join("packing").join(index.to_string())
    }

    pub(crate) fn write(&self, key: &str, cert: &Certificate) -> Result<()> {
        write_candidate(&self.dir, key, cert)
    }

    pub(crate) fn publish(&self, group: &Path, key: &str) -> Result<()> {
        let name = format!("{key}.bin");
        let src = group.join(&name);
        let dest = self.dir.join(name);
        let result = (|| {
            if src.try_exists()? {
                fs::rename(&src, &dest)?;
                remove_file(&dest.with_extension("check"))?;
                let check = src.with_extension("check");
                if check.try_exists()? {
                    fs::rename(check, dest.with_extension("check"))?;
                }
            }
            Ok(())
        })();
        let cleanup = Self::discard(group);
        result.and(cleanup)
    }

    pub(crate) fn discard(dir: &Path) -> Result<()> {
        match fs::remove_dir_all(dir) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
            result => Ok(result?),
        }
    }

    pub(crate) fn discard_packing(&self) -> Result<()> {
        Self::discard(&self.dir.join("packing"))
    }
}

fn remove_file(path: &Path) -> Result<()> {
    match fs::remove_file(path) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        result => Ok(result?),
    }
}

pub(crate) fn write_candidate(group: &Path, key: &str, cert: &Certificate) -> Result<()> {
    write(&group.join(format!("{key}.bin")), cert)
}

struct HashWriter {
    file: File,
    sha: Sha256,
    bytes: u64,
}

impl Write for HashWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let n = self.file.write(buf)?;
        self.sha.update(&buf[..n]);
        self.bytes += n as u64;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}

pub(super) fn write(dest: &Path, cert: &Certificate) -> Result<()> {
    let start = Instant::now();
    let (digest, bytes) = publish_file(dest, |file| {
        let mut w = BufWriter::new(HashWriter {
            file,
            sha: Sha256::new(),
            bytes: 0,
        });
        cert.write(&mut w, Format::Bincode)?;
        w.flush()?;
        let hash = w.get_mut();
        Ok((std::mem::take(&mut hash.sha).finalize().into(), hash.bytes))
    })?;
    note_certificate_check(save_check(dest, cert, start.elapsed(), digest, bytes));
    Ok(())
}

pub(super) fn remember(dest: &Path, cert: &Certificate) -> Result<()> {
    let (digest, bytes) = fingerprint(dest)?;
    save_check(dest, cert, Duration::ZERO, digest, bytes)
}

fn save_check(
    dest: &Path,
    cert: &Certificate,
    writing: Duration,
    digest: [u8; 32],
    bytes: u64,
) -> Result<()> {
    let check = Check {
        key: dest.file_stem().unwrap().to_string_lossy().into_owned(),
        digest,
        rows: cert.rules.len() as u64,
        bytes,
        writing,
    };
    publish(&dest.with_extension("check"), |w| {
        Ok(serde_json::to_writer(w, &check)?)
    })
    .wrap_err_with(|| format!("write certificate checksum for {}", dest.display()))
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct CertificateTimings {
    pub kept: usize,
    pub missing: usize,
    pub bytes: u64,
    pub writing: Duration,
}

pub(crate) fn prune(plan: &Plan, run: &Path) -> Result<CertificateTimings> {
    let dir = run.join("certificates");
    let mut keep = HashSet::new();
    let mut ordinary = HashSet::new();
    for i in 0..plan.batches.len() {
        let dest = path(plan, run, "certificate", i)?;
        if dest.parent() == Some(&dir) {
            if !plan.pieces.contains_key(&i) {
                ordinary.insert(dest.clone());
                keep.insert(dest.with_extension("check"));
            }
            keep.insert(dest);
        }
    }
    let mut timing = CertificateTimings::default();
    for dest in ordinary {
        if let Some(meta) = dest.metadata().ok().filter(fs::Metadata::is_file) {
            timing.kept += 1;
            timing.bytes = timing.bytes.saturating_add(meta.len());
            if let Ok(check) = open_check(&dest) {
                timing.writing = timing.writing.saturating_add(check.writing);
            }
        } else {
            timing.missing += 1;
        }
    }
    prune_directory(&dir, &keep)?;
    Ok(timing)
}

fn prune_directory(dir: &Path, keep: &HashSet<PathBuf>) -> Result<()> {
    let metadata = match dir.symlink_metadata() {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error.into()),
    };
    ensure!(metadata.is_dir(), "certificate cache is not a directory");
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error.into()),
    };
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name();
        if name == "packing" {
            if entry.file_type()?.is_dir() {
                Candidates::discard(&entry.path())?;
            } else {
                fs::remove_file(entry.path())?;
            }
            continue;
        }
        let Some((key, suffix)) = name.to_str().and_then(|s| s.split_once('.')) else {
            continue;
        };
        if key.len() == 64
            && key
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            && (matches!(suffix, "bin" | "check") || suffix.starts_with("partial-"))
            && !keep.contains(&entry.path())
            && !entry.file_type()?.is_dir()
        {
            fs::remove_file(entry.path())?;
        }
    }
    Ok(())
}
