use super::{certificate_path, note_certificate_check, publish, publish_file, StoredPlan};
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    fs::{self, File},
    io::{self, BufWriter, Read, Write},
    os::{fd::AsRawFd, unix::net::UnixDatagram},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use vlean_cert::{Certificate, Format};
use vlean_hash as h;
use vlean_verify::wire;

pub(super) fn key(imports: &h::Digest, exports: &h::Digest) -> String {
    h::to_u32s(&h::compress(imports, exports))
        .map(|x| format!("{x:08x}"))
        .concat()
}

pub(super) const CERTIFICATE_LIMIT: u64 = 1 << 30;

#[derive(Serialize, Deserialize)]
struct Check {
    key: String,
    #[serde(default)]
    binding: Option<[u8; 32]>,
    digest: [u8; 32],
    rows: u64,
    bytes: u64,
    writing: Duration,
}

fn fingerprint(dest: &Path) -> Result<([u8; 32], u64)> {
    let mut file = wire::open_input(dest)?.take(CERTIFICATE_LIMIT + 1);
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
        wire::open_input(&dest.with_extension("check"))?.take(1024),
    )?)
}

pub(super) fn binding(run: &Path) -> Result<Option<[u8; 32]>> {
    let path = run.join("binding.json");
    if !path.try_exists()? {
        return Ok(None);
    }
    let mut sha = Sha256::new();
    io::copy(&mut wire::open_input(&path)?, &mut sha)?;
    Ok(Some(sha.finalize().into()))
}

pub(super) fn matches_check(dest: &Path, max_rows: u64, binding: Option<[u8; 32]>) -> bool {
    open_check(dest).is_ok_and(|check| {
        dest.file_stem()
            .is_some_and(|key| key == check.key.as_str())
            && check.binding == binding
            && check.rows <= max_rows
            && fingerprint(dest).is_ok_and(|pair| pair == (check.digest, check.bytes))
    })
}

pub(crate) struct Candidates {
    dir: PathBuf,
    binding: Option<[u8; 32]>,
    failure: UnixDatagram,
    report: UnixDatagram,
}

impl Candidates {
    pub(crate) fn new(run: &Path) -> Result<Self> {
        let (failure, report) = UnixDatagram::pair()?;
        failure.set_nonblocking(true)?;
        report.set_nonblocking(true)?;
        Ok(Self {
            dir: run.join("certificates"),
            binding: binding(run)?,
            failure,
            report,
        })
    }

    pub(crate) fn writes_enabled(&self) -> bool {
        // Each fork inherits these sockets. Leave the first failure queued
        // until all writers have stopped so every process sees the latch.
        let mut fd = libc::pollfd {
            fd: self.report.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        loop {
            let ready = unsafe { libc::poll(&mut fd, 1, 0) };
            if ready >= 0 || io::Error::last_os_error().kind() != io::ErrorKind::Interrupted {
                return ready == 0;
            }
        }
    }

    pub(crate) fn note_failure(&self, result: Result<()>) {
        if let Err(error) = result {
            if self.writes_enabled() {
                let message = format!("{error:#}");
                let bytes = message.as_bytes();
                let _ = self.failure.send(&bytes[..bytes.len().min(2048)]);
            }
        }
    }

    pub(crate) fn report_failure(&self) {
        let mut message = [0; 2048];
        if let Ok(bytes) = self.report.recv(&mut message) {
            eprintln!(
                "stopped saving planned certificates: {}",
                String::from_utf8_lossy(&message[..bytes])
            );
        }
    }

    pub(crate) fn chunk(&self, index: usize) -> PathBuf {
        self.dir.join("packing").join(index.to_string())
    }

    pub(crate) fn singleton(&self, index: usize) -> PathBuf {
        self.dir
            .join("packing")
            .join("singletons")
            .join(index.to_string())
    }

    pub(crate) fn write(&self, key: &str, cert: &Certificate) {
        self.write_at(&self.dir, key, cert);
    }

    pub(crate) fn write_at(&self, dir: &Path, key: &str, cert: &Certificate) {
        if self.writes_enabled() {
            let dest = dir.join(format!("{key}.bin"));
            let result = (|| {
                let (writing, digest, bytes) = encode(&dest, cert)?;
                save_check(&dest, cert, self.binding, writing, digest, bytes)
            })();
            self.note_failure(result.wrap_err_with(|| format!("save {}", dest.display())));
        }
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
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                ) =>
            {
                Ok(())
            }
            result => Ok(result?),
        }
    }

    pub(crate) fn discard_packing(&self) -> Result<()> {
        if cache_directory_exists(&self.dir)? {
            remove_staging(&self.dir.join("packing"))?;
        }
        Ok(())
    }

    pub(crate) fn discard_unpublished(&self, run: &Path) -> Result<()> {
        // The plan rename can succeed before the manifest publication fails.
        let keep = match super::load(run) {
            Ok(plan) => {
                plan.jobs.prune(run)?;
                retained_paths(&plan, run)?.0
            }
            Err(error)
                if error
                    .downcast_ref::<io::Error>()
                    .is_some_and(|error| error.kind() == io::ErrorKind::NotFound) =>
            {
                super::jobs::Index::default().prune(run)?;
                HashSet::new()
            }
            Err(error) => return Err(error),
        };
        prune_directory(&self.dir, &keep)
    }
}

pub(super) fn remove_file(path: &Path) -> Result<()> {
    match fs::remove_file(path) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        result => Ok(result?),
    }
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

fn encode(dest: &Path, cert: &Certificate) -> Result<(Duration, [u8; 32], u64)> {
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
        hash.file.sync_all()?;
        Ok((std::mem::take(&mut hash.sha).finalize().into(), hash.bytes))
    })?;
    Ok((start.elapsed(), digest, bytes))
}

pub(super) fn write(dest: &Path, cert: &Certificate, binding: Option<[u8; 32]>) -> Result<()> {
    let (writing, digest, bytes) = encode(dest, cert)?;
    note_certificate_check(save_check(dest, cert, binding, writing, digest, bytes));
    Ok(())
}

fn save_check(
    dest: &Path,
    cert: &Certificate,
    binding: Option<[u8; 32]>,
    writing: Duration,
    digest: [u8; 32],
    bytes: u64,
) -> Result<()> {
    let check = Check {
        key: dest.file_stem().unwrap().to_string_lossy().into_owned(),
        binding,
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

fn retained_paths(plan: &StoredPlan, run: &Path) -> Result<(HashSet<PathBuf>, HashSet<PathBuf>)> {
    let mut keep = HashSet::new();
    let mut ordinary = HashSet::new();
    for batch in &plan.batches {
        let dest = certificate_path(run, batch.certificate_key());
        if batch.piece.is_none() {
            ordinary.insert(dest.clone());
            keep.insert(dest.with_extension("check"));
        }
        keep.insert(dest);
    }
    Ok((keep, ordinary))
}

pub(crate) fn prune(plan: &StoredPlan, run: &Path) -> Result<CertificateTimings> {
    let dir = run.join("certificates");
    let (keep, ordinary) = retained_paths(plan, run)?;
    prune_directory(&dir, &keep)?;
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
    Ok(timing)
}

pub(super) fn cache_directory_exists(dir: &Path) -> Result<bool> {
    let metadata = match dir.symlink_metadata() {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(error) => return Err(error.into()),
    };
    ensure!(
        !metadata.is_symlink(),
        "certificate cache {} is a symbolic link",
        dir.display()
    );
    ensure!(metadata.is_dir(), "certificate cache is not a directory");
    Ok(true)
}

fn remove_staging(path: &Path) -> Result<()> {
    match path.symlink_metadata() {
        Ok(metadata) if metadata.is_dir() => Candidates::discard(path),
        Ok(_) => remove_file(path),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error.into()),
    }
}

fn prune_directory(dir: &Path, keep: &HashSet<PathBuf>) -> Result<()> {
    if !cache_directory_exists(dir)? {
        return Ok(());
    }
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error.into()),
    };
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name();
        if name == "packing" {
            remove_staging(&entry.path())?;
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
