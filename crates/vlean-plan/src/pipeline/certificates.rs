use super::speculation::{self, Disk, Lease, Recording};
use super::{certificate_path, note_certificate_check, publish, publish_file, StoredPlan};
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    fs::{self, File},
    io::{self, BufReader, BufWriter, Read, Write},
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

pub(super) fn is_key(key: &str) -> bool {
    key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit())
}

pub(super) const CERTIFICATE_LIMIT: u64 = 4 << 30;

// Limit the JSON payload independently of the 32-byte checksum prefix.
pub(super) const CHECK_LIMIT: u64 = 1024;
pub(super) const RECORDING_RESULT_LIMIT: usize = 64 << 20;
const RECORDING_RESULT_TOO_LARGE: &str = "recording checkpoint exceeds payload size limit";

#[derive(Default)]
struct RecordingPayload {
    bytes: Vec<u8>,
    too_large: bool,
}

impl Write for RecordingPayload {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > RECORDING_RESULT_LIMIT - self.bytes.len() {
            self.too_large = true;
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                RECORDING_RESULT_TOO_LARGE,
            ));
        }
        self.bytes.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Check {
    pub(crate) key: String,
    #[serde(default)]
    pub(super) binding: Option<[u8; 32]>,
    pub(crate) digest: [u8; 32],
    pub(super) rows: u64,
    pub(crate) bytes: u64,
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

pub(super) fn open_check(dest: &Path) -> Result<Check> {
    Ok(serde_json::from_reader(
        wire::open_input(&dest.with_extension("check"))?.take(CHECK_LIMIT),
    )?)
}

struct CheckedReader<R, F> {
    input: R,
    hash: Sha256,
    bytes: u64,
    check: Option<F>,
}

impl<R: Read, F: FnOnce([u8; 32], u64) -> bool> Read for CheckedReader<R, F> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        let n = self.input.read(buf)?;
        self.hash.update(&buf[..n]);
        self.bytes += n as u64;
        // Certificate::read reads to EOF before decoding the bincode. Check
        // that very byte stream without opening a second copy of the file.
        if n == 0
            && self.check.take().is_some_and(|check| {
                !check(std::mem::take(&mut self.hash).finalize().into(), self.bytes)
            })
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "certificate checksum differs",
            ));
        }
        Ok(n)
    }
}

pub(super) fn read_checked(
    dest: &Path,
    check: impl FnOnce([u8; 32], u64) -> bool,
) -> Result<Certificate> {
    decode_checked(wire::open_input(dest)?, check)
}

fn decode_checked(
    input: impl Read,
    check: impl FnOnce([u8; 32], u64) -> bool,
) -> Result<Certificate> {
    Ok(Certificate::read(
        BufReader::new(CheckedReader {
            input,
            hash: Sha256::new(),
            bytes: 0,
            check: Some(check),
        }),
        Format::Bincode,
        CERTIFICATE_LIMIT,
    )?)
}

pub(super) fn read_ordinary(
    dest: &Path,
    max_rows: u64,
    binding: Option<[u8; 32]>,
    expected_rows: Option<u64>,
) -> Result<Certificate> {
    let check = open_check(dest)?;
    ensure!(
        dest.file_stem()
            .is_some_and(|key| key == check.key.as_str())
            && check.binding == binding
            && check.rows <= max_rows
            && expected_rows.is_none_or(|rows| rows == check.rows),
        "certificate sidecar does not match the job"
    );
    let cert = read_checked(dest, |digest, bytes| {
        (digest, bytes) == (check.digest, check.bytes)
    })?;
    ensure!(
        cert.rules.len() as u64 == check.rows,
        "certificate sidecar row count differs"
    );
    Ok(cert)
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

pub(super) fn matches_check(
    dest: &Path,
    max_rows: u64,
    binding: Option<[u8; 32]>,
    expected_rows: Option<u64>,
) -> bool {
    open_check(dest).is_ok_and(|check| {
        dest.file_stem()
            .is_some_and(|key| key == check.key.as_str())
            && check.binding == binding
            && check.rows <= max_rows
            && expected_rows.is_none_or(|rows| rows == check.rows)
            && fingerprint(dest).is_ok_and(|pair| pair == (check.digest, check.bytes))
    })
}

pub(crate) struct Candidates {
    dir: PathBuf,
    binding: Option<[u8; 32]>,
    accepted: std::sync::Mutex<HashSet<PathBuf>>,
    restored: std::sync::Mutex<Vec<(Vec<usize>, u64)>>,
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
            accepted: Default::default(),
            restored: Default::default(),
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

    fn checkpoint_dir(&self) -> PathBuf {
        let version: String = self.binding.map_or_else(
            || "unbound".into(),
            |digest| digest.iter().map(|b| format!("{b:02x}")).collect(),
        );
        self.dir.join("recordings").join(version)
    }

    pub(crate) fn begin_recording(&self) -> Result<()> {
        if !cache_directory_exists(&self.dir)? {
            return Ok(());
        }
        let root = self.dir.join("recordings");
        if cache_directory_exists(&root)? {
            let current = self.checkpoint_dir();
            for entry in fs::read_dir(root)? {
                let entry = entry?.path();
                if self.binding.is_none() || entry != current {
                    remove_staging(&entry)?;
                }
            }
            if cache_directory_exists(&current)? {
                for candidate in fs::read_dir(&current)? {
                    let candidate = candidate?;
                    let path = candidate.path();
                    if candidate.file_type()?.is_dir() && !path.join("result").try_exists()? {
                        Self::discard(&path)?;
                    }
                }
            }
        }
        self.restore_speculation()
    }

    fn run(&self) -> &Path {
        self.dir.parent().unwrap()
    }

    fn restore_speculation(&self) -> Result<()> {
        let current = self.checkpoint_dir();
        let version = Path::new(current.file_name().unwrap());
        let markers = Disk::markers(self.run(), version);
        speculation::visit_dir(markers.parent().unwrap(), |entry| {
            if entry.path() != markers {
                remove_staging(&entry.path())?;
            }
            Ok(())
        })?;
        speculation::visit_dir(&markers, |entry| {
            if entry.path().extension().is_some() {
                return remove_staging(&entry.path());
            }
            let checkpoint = current.join(entry.file_name());
            if let Some(lease) = self.restore_recording(&checkpoint, &entry.path())? {
                self.restored.lock().unwrap().push((lease.units, lease.cap));
            }
            Ok(())
        })
    }

    fn restore_recording(&self, checkpoint: &Path, marker: &Path) -> Result<Option<Lease>> {
        let parsed = (|| -> Result<Lease> {
            let lease: Lease = serde_json::from_reader(File::open(marker)?)?;
            ensure!(
                checkpoint == self.recording(&lease.units, lease.cap),
                "speculative recording key differs"
            );
            Ok(lease)
        })();
        let mut lease = match parsed {
            Ok(lease) => lease,
            Err(error) => {
                eprintln!("ignoring a damaged speculative lease: {error:#}");
                Disk::lock(self.run())?.release(checkpoint)?;
                return Ok(None);
            }
        };
        let restored = (|| -> Result<Option<Recording>> {
            let Some((key, _)) = Self::recording_result::<serde::de::IgnoredAny>(checkpoint)?
            else {
                return Ok(None);
            };
            if let Some(key) = key {
                let path = checkpoint.join(format!("{key}.bin"));
                return Ok(
                    (is_key(&key) && matches_check(&path, u64::MAX, self.binding, None))
                        .then_some(Recording::Certificate(key)),
                );
            }
            if let Recording::Cut(archives) = &lease.recording {
                for archive in archives {
                    super::jobs::check_cut_archive(self.run(), archive)?;
                }
                return Ok(Some(Recording::Cut(archives.clone())));
            }
            // Probes and refusals can have a durable result with no
            // certificate. Drop their reservation and keep their checkpoint.
            Ok(Some(Recording::Pending))
        })();
        let disk = Disk::lock(self.run())?;
        match restored {
            Ok(Some(Recording::Pending)) => {
                disk.release(checkpoint)?;
                Ok(None)
            }
            Ok(Some(recording)) => {
                speculation::visit_dir(checkpoint, |entry| {
                    if entry
                        .path()
                        .extension()
                        .is_some_and(|ext| ext.as_encoded_bytes().starts_with(b"partial-"))
                    {
                        remove_staging(&entry.path())?;
                    }
                    Ok(())
                })?;
                // Crash recovery counts every surviving checked file, even
                // if prior runs left more bytes than new work could reserve.
                lease.recording = recording;
                disk.mark(checkpoint, &lease)?;
                Ok(Some(lease))
            }
            result => {
                if let Err(error) = result {
                    eprintln!("discarding a damaged speculative checkpoint: {error:#}");
                }
                Self::discard(checkpoint)?;
                disk.release(checkpoint)?;
                Ok(None)
            }
        }
    }

    pub(crate) fn take_restored_recordings(&self) -> Vec<(Vec<usize>, u64)> {
        let mut restored = std::mem::take(&mut *self.restored.lock().unwrap());
        restored.sort_unstable();
        restored
    }

    pub(crate) fn reserve_speculation(&self, indices: &[usize], cap: u64) -> bool {
        let result = if self.writes_enabled() {
            Disk::lock(self.run()).and_then(|disk| {
                disk.reserve(
                    &self.recording(indices, cap),
                    &Lease {
                        units: indices.to_vec(),
                        cap,
                        recording: Recording::Pending,
                    },
                )
            })
        } else {
            Ok(false)
        };
        match result {
            Ok(reserved) => reserved,
            Err(error) => {
                eprintln!("cannot reserve speculative recording: {error:#}");
                false
            }
        }
    }

    pub(crate) fn recover_speculation(&self, indices: &[usize], cap: u64) {
        let checkpoint = self.recording(indices, cap);
        let result = (|| {
            let marker = Disk::marker_path(self.run(), &checkpoint);
            if marker.try_exists()? {
                self.restore_recording(&checkpoint, &marker)?;
            }
            Ok(())
        })();
        self.note_failure(result);
    }

    pub(crate) fn retain_recording(
        &self,
        indices: &[usize],
        cap: u64,
        key: String,
        rows: u64,
    ) -> Result<Option<u64>> {
        let dir = self.recording(indices, cap);
        let bin = dir.join(format!("{key}.bin"));
        let disk = Disk::lock(self.run())?;
        let Ok(check) = open_check(&bin) else {
            return Ok(None);
        };
        if check.key != key
            || check.binding != self.binding
            || check.rows != rows
            || check.bytes == 0
            || check.bytes > CERTIFICATE_LIMIT
            || bin.symlink_metadata()?.len() != check.bytes
            || !dir.join("result").try_exists()?
        {
            return Ok(None);
        }
        disk.retain(
            &dir,
            &Lease {
                units: indices.to_vec(),
                cap,
                recording: Recording::Certificate(key),
            },
        )
    }

    pub(crate) fn retain_cut(
        &self,
        indices: &[usize],
        cap: u64,
        archives: Vec<String>,
    ) -> Result<Option<u64>> {
        Disk::lock(self.run())?.retain(
            &self.recording(indices, cap),
            &Lease {
                units: indices.to_vec(),
                cap,
                recording: Recording::Cut(archives),
            },
        )
    }

    pub(crate) fn release_speculation(&self, indices: &[usize], cap: u64) {
        let checkpoint = self.recording(indices, cap);
        let result = (|| -> Result<()> {
            if Disk::marker_path(self.run(), &checkpoint).try_exists()? {
                Disk::lock(self.run())?.release(&checkpoint)?;
            }
            Ok(())
        })();
        if let Err(error) = result {
            eprintln!("cannot release speculative recording: {error:#}");
        }
    }

    pub(crate) fn recording(&self, indices: &[usize], cap: u64) -> PathBuf {
        let mut hash = Sha256::new();
        if indices.len() == 1 {
            // Singleton attempts (bounded probe, then extended) share a key.
            hash.update(b"singleton-recording-v2");
        }
        hash.update(cap.to_le_bytes());
        for &index in indices {
            hash.update((index as u64).to_le_bytes());
        }
        self.checkpoint_dir().join(format!("{:x}", hash.finalize()))
    }

    pub(crate) fn prune_recordings(&self) -> Result<()> {
        let root = self.checkpoint_dir();
        if !cache_directory_exists(&self.dir)? || !cache_directory_exists(&root)? {
            return Ok(());
        }
        let accepted = self.accepted.lock().unwrap();
        for candidate in fs::read_dir(root)? {
            let candidate = candidate?;
            let path = candidate.path();
            let discard = !accepted.contains(&path)
                && candidate.file_type()?.is_dir()
                && (!path.join("result").try_exists()?
                    || fs::read_dir(&path)?.any(|file| {
                        file.is_ok_and(|f| f.path().extension().is_some_and(|ext| ext == "bin"))
                    }));
            if Disk::marker_path(self.run(), &path).try_exists()? {
                let disk = Disk::lock(self.run())?;
                if discard {
                    Self::discard(&path)?;
                }
                disk.release(&path)?;
            } else if discard {
                Self::discard(&path)?;
            }
        }
        Ok(())
    }

    pub(crate) fn read_recording<T: serde::de::DeserializeOwned>(
        &self,
        indices: &[usize],
        cap: u64,
        budget_rows: u64,
    ) -> Result<Option<T>> {
        if !self.writes_enabled() {
            return Ok(None);
        }
        let dir = self.recording(indices, cap);
        let result = (|| -> Result<Option<T>> {
            if !cache_directory_exists(&dir)? {
                return Ok(None);
            }
            let Some((key, result)) = Self::recording_result(&dir)? else {
                return Ok(None);
            };
            if let Some(key) = key {
                ensure!(
                    key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit()),
                    "invalid candidate certificate key"
                );
                if !matches_check(
                    &dir.join(format!("{key}.bin")),
                    budget_rows,
                    self.binding,
                    None,
                ) {
                    return Ok(None);
                }
            }
            Ok(Some(result))
        })();
        if let Err(error) = &result {
            eprintln!("ignoring a damaged recording checkpoint: {error:#}");
            return Ok(None);
        }
        result
    }

    fn recording_result<T: serde::de::DeserializeOwned>(
        dir: &Path,
    ) -> Result<Option<(Option<String>, T)>> {
        let path = dir.join("result");
        if !path.try_exists()? {
            return Ok(None);
        }
        let mut reader = wire::open_input(&path)?;
        let mut checksum = [0; 32];
        reader.read_exact(&mut checksum)?;
        let payload_len = reader
            .metadata()?
            .len()
            .saturating_sub(checksum.len() as u64);
        ensure!(
            payload_len <= RECORDING_RESULT_LIMIT as u64,
            RECORDING_RESULT_TOO_LARGE
        );
        let mut bytes = Vec::with_capacity(payload_len as usize);
        reader
            .take(RECORDING_RESULT_LIMIT as u64 + 1)
            .read_to_end(&mut bytes)?;
        ensure!(
            bytes.len() <= RECORDING_RESULT_LIMIT,
            RECORDING_RESULT_TOO_LARGE
        );
        ensure!(
            <[u8; 32]>::from(Sha256::digest(&bytes)) == checksum,
            "recording checkpoint checksum differs"
        );
        Ok(Some(serde_json::from_slice(&bytes)?))
    }

    fn write_recording_result(
        dir: &Path,
        key: Option<&str>,
        outcome: &impl Serialize,
    ) -> Result<()> {
        let mut payload = RecordingPayload::default();
        let serialized = serde_json::to_writer(&mut payload, &(key, outcome));
        let path = dir.join("result");
        if payload.too_large {
            remove_file(&path)?;
            eprintln!("skipping {}: {RECORDING_RESULT_TOO_LARGE}", path.display());
            return Ok(());
        }
        serialized?;
        let bytes = payload.bytes;
        let checksum = Sha256::digest(&bytes);
        publish(&path, |w| {
            w.write_all(&checksum)?;
            Ok(w.write_all(&bytes)?)
        })
    }

    // A successful refill needs the measured children again on a restart,
    // but their witness bytes are superseded by the union's certificate.
    pub(crate) fn retire_refill_input(&self, indices: &[usize], cap: u64) {
        if !self.writes_enabled() {
            return;
        }
        let dir = self.recording(indices, cap);
        let result = (|| {
            if !cache_directory_exists(&dir)? {
                return Ok(());
            }
            if let Some((Some(key), outcome)) = Self::recording_result::<serde_json::Value>(&dir)? {
                ensure!(
                    key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit()),
                    "invalid candidate certificate key"
                );
                Self::write_recording_result(&dir, None, &outcome)?;
                for ext in ["bin", "check"] {
                    remove_file(&dir.join(format!("{key}.{ext}")))?;
                }
            }
            Ok(())
        })();
        self.note_failure(result);
    }

    pub(crate) fn remember_recording<T: Serialize>(
        &self,
        indices: &[usize],
        cap: u64,
        key: Option<&str>,
        outcome: &T,
    ) {
        if self.writes_enabled() {
            let dir = self.recording(indices, cap);
            let result = (|| {
                if key.is_none() {
                    Self::discard(&dir)?;
                }
                Self::write_recording_result(&dir, key, outcome)
            })();
            self.note_failure(result);
        }
    }

    pub(crate) fn accept_recording(&self, indices: &[usize], cap: u64, key: &str) -> Result<bool> {
        let dir = self.recording(indices, cap);
        if !cache_directory_exists(&self.dir)?
            || !cache_directory_exists(&dir)?
            || !dir.join(format!("{key}.bin")).try_exists()?
            || !dir.join(format!("{key}.check")).try_exists()?
        {
            return Ok(false);
        }
        for ext in ["bin", "check"] {
            let name = format!("{key}.{ext}");
            let source = dir.join(&name);
            let dest = self.dir.join(name);
            let stage = dest.with_extension(format!("{ext}.recording"));
            remove_file(&stage)?;
            if fs::hard_link(&source, &stage).is_ok() {
                if let Err(error) = fs::rename(&stage, &dest) {
                    let _ = remove_file(&stage);
                    return Err(error).wrap_err_with(|| format!("install {}", dest.display()));
                }
            } else {
                publish(&dest, |w| {
                    io::copy(&mut wire::open_input(&source)?, w)?;
                    Ok(())
                })?;
            }
        }
        self.accepted.lock().unwrap().insert(dir);
        self.release_speculation(indices, cap);
        Ok(true)
    }

    pub(crate) fn discard_recording(&self, indices: &[usize], cap: u64) {
        // A disabled, optional cache can point outside the run directory.
        if !self.writes_enabled() {
            return;
        }
        self.note_failure((|| {
            let dir = self.recording(indices, cap);
            if Disk::marker_path(self.run(), &dir).try_exists()? {
                let disk = Disk::lock(self.run())?;
                Self::discard(&dir)?;
                disk.release(&dir)
            } else {
                Self::discard(&dir)
            }
        })());
    }

    pub(crate) fn write_at(&self, dir: &Path, key: &str, cert: &Certificate) -> Result<Check> {
        let dest = dir.join(format!("{key}.bin"));
        cache_directory_exists(dir)?;
        write_checked(&dest, cert, self.binding)
    }

    pub(crate) fn reopen(&self, dir: &Path, staged: &Check) -> Result<Certificate> {
        let cert = read_checked(&dir.join(format!("{}.bin", staged.key)), |digest, bytes| {
            digest == staged.digest && bytes == staged.bytes
        })?;
        ensure!(
            cert.rules.len() as u64 == staged.rows,
            "staged certificate rows differ"
        );
        Ok(cert)
    }

    pub(crate) fn reopen_recording(
        &self,
        indices: &[usize],
        cap: u64,
        key: &str,
        max_rows: u64,
    ) -> Result<Certificate> {
        read_ordinary(
            &self.recording(indices, cap).join(format!("{key}.bin")),
            max_rows,
            self.binding,
            None,
        )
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

    pub(crate) fn discard_unpublished(
        &self,
        run: &Path,
        writer: Option<&super::BatchWriter>,
    ) -> Result<()> {
        let next = writer.map(|w| &w.index);
        // The plan rename can succeed before the manifest publication fails.
        let mut keep = match super::load(run) {
            Ok(plan) => {
                plan.jobs.prune_with(run, next)?;
                retained_paths(&plan, run)?.0
            }
            Err(error)
                if error
                    .downcast_ref::<io::Error>()
                    .is_some_and(|error| error.kind() == io::ErrorKind::NotFound) =>
            {
                super::jobs::Index::default().prune_with(run, next)?;
                HashSet::new()
            }
            Err(error) => return Err(error),
        };
        if let Some(writer) = writer {
            writer.retain_certificates(run, &mut keep);
        }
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
    limit: u64,
    too_large: bool,
}

impl Write for HashWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() as u64 > self.limit - self.bytes {
            self.too_large = true;
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "certificate exceeds file size limit",
            ));
        }
        let n = self.file.write(buf)?;
        self.sha.update(&buf[..n]);
        self.bytes += n as u64;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}

fn encode(dest: &Path, cert: &Certificate, limit: u64) -> Result<(Duration, [u8; 32], u64)> {
    let start = Instant::now();
    let (digest, bytes) = publish_file(dest, |file| {
        let mut w = BufWriter::new(HashWriter {
            file,
            sha: Sha256::new(),
            bytes: 0,
            limit,
            too_large: false,
        });
        let result = (|| -> Result<()> {
            cert.write(&mut w, Format::Bincode)?;
            w.flush()?;
            Ok(())
        })();
        if w.get_ref().too_large {
            return Err(vlean_cert::Error::TooLarge { limit }.into());
        }
        result?;
        let hash = w.get_mut();
        hash.file.sync_all()?;
        Ok((std::mem::take(&mut hash.sha).finalize().into(), hash.bytes))
    })?;
    Ok((start.elapsed(), digest, bytes))
}

pub(super) fn write(dest: &Path, cert: &Certificate, binding: Option<[u8; 32]>) -> Result<()> {
    let (writing, digest, bytes) = encode(dest, cert, CERTIFICATE_LIMIT)?;
    note_certificate_check(save_check(dest, cert, binding, writing, digest, bytes).map(drop));
    Ok(())
}

pub(super) fn write_checked(
    dest: &Path,
    cert: &Certificate,
    binding: Option<[u8; 32]>,
) -> Result<Check> {
    let (writing, digest, bytes) = encode(dest, cert, CERTIFICATE_LIMIT)?;
    save_check(dest, cert, binding, writing, digest, bytes)
}

fn save_check(
    dest: &Path,
    cert: &Certificate,
    binding: Option<[u8; 32]>,
    writing: Duration,
    digest: [u8; 32],
    bytes: u64,
) -> Result<Check> {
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
    .wrap_err_with(|| format!("write certificate checksum for {}", dest.display()))?;
    Ok(check)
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
            && (matches!(
                suffix,
                "bin" | "check" | "bin.recording" | "check.recording"
            ) || suffix.starts_with("partial-"))
            && !keep.contains(&entry.path())
            && !entry.file_type()?.is_dir()
        {
            fs::remove_file(entry.path())?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restart_recounts_complete_speculation_and_discards_damaged_checkpoints() -> Result<()> {
        let run = std::env::temp_dir().join(format!("vlean-spec-restart-{}", std::process::id()));
        let _ = fs::remove_dir_all(&run);
        fs::create_dir(&run)?;
        fs::write(run.join("binding.json"), b"restart fixture")?;
        let cache = Candidates::new(&run)?;
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let cap = 256;
        let cert = crate::select::Source::new(&export)?.emit(&[0], cap)?;
        let key = "a".repeat(64);
        let pending = |i| -> Result<()> {
            Disk::lock(&run)?.mark(
                &cache.recording(&[i], cap),
                &Lease {
                    units: vec![i],
                    cap,
                    recording: Recording::Pending,
                },
            )
        };
        for i in [0, 1] {
            let dir = cache.recording(&[i], cap);
            pending(i)?;
            cache.write_at(&dir, &key, &cert)?;
            cache.remember_recording(&[i], cap, Some(&key), &"checked fixture");
        }
        let valid = cache.recording(&[0], cap);
        let corrupt = cache.recording(&[1], cap);
        fs::write(corrupt.join(format!("{key}.check")), b"corrupt")?;
        let incomplete = cache.recording(&[2], cap);
        pending(2)?;
        fs::create_dir_all(&incomplete)?;
        fs::write(incomplete.join("cert.partial-1-2"), b"interrupted")?;
        pending(3)?;
        cache.remember_recording(&[3], cap, None, &"completed probe");
        drop(cache);

        let cache = Candidates::new(&run)?;
        cache.begin_recording()?;
        let bytes = fs::metadata(valid.join(format!("{key}.bin")))?.len()
            + fs::metadata(valid.join(format!("{key}.check")))?.len()
            + fs::metadata(valid.join("result"))?.len();
        assert_eq!(Disk::lock(&run)?.bytes()?, bytes);
        assert_eq!(cache.take_restored_recordings(), [(vec![0], cap)]);
        assert_eq!(
            cache.read_recording::<String>(&[3], cap, cap)?.as_deref(),
            Some("completed probe")
        );
        assert_eq!(
            cache.read_recording::<String>(&[0], cap, cap)?.as_deref(),
            Some("checked fixture")
        );
        assert!(!corrupt.exists());
        assert!(!incomplete.exists());
        cache.discard_recording(&[0], cap);
        assert_eq!(Disk::lock(&run)?.bytes()?, 0);
        fs::remove_dir_all(run)?;
        Ok(())
    }

    #[test]
    fn stage_enforces_the_reader_cap_and_checks_the_same_bytes_on_reopen() -> Result<()> {
        let run = std::env::temp_dir().join(format!("vlean-stage-limit-{}", std::process::id()));
        fs::create_dir(&run)?;
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let cert = crate::select::Source::new(&export)?.emit(&[0], 256)?;
        let mut bytes = Vec::new();
        cert.write(&mut bytes, Format::Bincode)?;
        let length = bytes.len() as u64;
        let dest = run.join("boundary.bin");
        let (_, digest, size) = encode(&dest, &cert, length)?;
        assert_eq!(size, length);
        assert_eq!(digest, <[u8; 32]>::from(Sha256::digest(&bytes)));
        let error = encode(&dest, &cert, length - 1).unwrap_err();
        assert!(
            matches!(error.downcast_ref::<vlean_cert::Error>(), Some(vlean_cert::Error::TooLarge { limit }) if *limit == length - 1)
        );
        assert_eq!(fs::read(&dest)?, bytes);
        assert_eq!(fs::read_dir(&run)?.count(), 1);

        let cache = Candidates::new(&run)?;
        let staged = cache.write_at(&run, "boundary", &cert)?;
        assert_eq!((staged.digest, staged.bytes), (digest, length));
        assert_eq!(cache.reopen(&run, &staged)?.rules.len(), cert.rules.len());
        assert!(matches_check(&dest, 256, None, Some(staged.rows)));
        assert!(!matches_check(&dest, 256, None, Some(staged.rows + 1)));
        fs::write(&dest, b"wrong certificate")?;
        assert!(cache.reopen(&run, &staged).is_err());
        assert!(!matches_check(&dest, 256, None, Some(staged.rows)));
        fs::remove_dir_all(&run)?;
        Ok(())
    }

    #[test]
    fn a_full_disk_is_distinct_from_the_certificate_limit() -> Result<()> {
        let mut w = HashWriter {
            file: File::options().write(true).open("/dev/full")?,
            sha: Sha256::new(),
            bytes: 0,
            limit: 1,
            too_large: false,
        };
        assert_eq!(
            w.write(&[0]).unwrap_err().kind(),
            io::ErrorKind::StorageFull
        );
        assert!(!w.too_large);
        assert_eq!(w.bytes, 0);
        assert_eq!(
            w.write(&[0, 0]).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert!(w.too_large);
        Ok(())
    }

    #[test]
    fn large_recording_result_replays_and_detects_corruption() -> Result<()> {
        let run = std::env::temp_dir().join(format!("vlean-large-recorder-{}", std::process::id()));
        let _ = fs::remove_dir_all(&run);
        fs::create_dir(&run)?;
        let outcome = "x".repeat(18 << 20);
        Candidates::write_recording_result(&run, Some("key"), &outcome)?;
        assert_eq!(
            Candidates::recording_result::<String>(&run)?,
            Some((Some("key".into()), outcome))
        );

        let path = run.join("result");
        // Even trailing whitespace that would be accepted as JSON must be hashed.
        fs::OpenOptions::new()
            .append(true)
            .open(&path)?
            .write_all(b" ")?;
        let error = Candidates::recording_result::<String>(&run).unwrap_err();
        assert!(format!("{error:#}").contains("recording checkpoint checksum differs"));

        fs::OpenOptions::new()
            .write(true)
            .open(&path)?
            .set_len(RECORDING_RESULT_LIMIT as u64 + 33)?;
        let error = Candidates::recording_result::<String>(&run).unwrap_err();
        assert!(format!("{error:#}").contains(RECORDING_RESULT_TOO_LARGE));
        fs::remove_dir_all(&run)?;
        Ok(())
    }

    #[test]
    fn oversized_checkpoint_drops_the_previous_result() -> Result<()> {
        let run = std::env::temp_dir().join(format!("vlean-checkpoint-cap-{}", std::process::id()));
        let _ = fs::remove_dir_all(&run);
        fs::create_dir(&run)?;
        let overhead = serde_json::to_vec(&(None::<&str>, ""))?.len();
        let mut outcome = "x".repeat(RECORDING_RESULT_LIMIT - overhead);
        Candidates::write_recording_result(&run, None, &outcome)?;
        assert_eq!(
            fs::metadata(run.join("result"))?.len(),
            RECORDING_RESULT_LIMIT as u64 + 32
        );
        let expected = outcome.len();
        outcome.push('x');
        Candidates::write_recording_result(&run, None, &outcome)?;
        assert!(!run.join("result").try_exists()?);
        outcome.truncate(expected);
        Candidates::write_recording_result(&run, None, &outcome)?;
        drop(outcome);
        let (_, recovered) = Candidates::recording_result::<String>(&run)?.unwrap();
        assert_eq!(recovered.len(), expected);
        fs::remove_dir_all(&run)?;
        Ok(())
    }

    #[test]
    fn legacy_singleton_row_refusal_does_not_resume() -> Result<()> {
        let run =
            std::env::temp_dir().join(format!("vlean-legacy-recorder-{}", std::process::id()));
        let _ = fs::remove_dir_all(&run);
        fs::create_dir(&run)?;
        let cache = Candidates::new(&run)?;
        let cap = 1_048_576u64;
        let index = 48690u64;
        let mut legacy_key = Sha256::new();
        legacy_key.update(cap.to_le_bytes());
        legacy_key.update(index.to_le_bytes());
        let legacy = cache
            .checkpoint_dir()
            .join(format!("{:x}", legacy_key.finalize()));
        fs::create_dir_all(&legacy)?;
        Candidates::write_recording_result(&legacy, None, &"legacy recording limit refusal")?;
        assert!(cache
            .read_recording::<String>(&[index as usize], cap, cap)?
            .is_none());
        fs::remove_dir_all(&run)?;
        Ok(())
    }

    #[test]
    fn a_corrupted_certificate_fails_the_check_before_decoding() -> Result<()> {
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let cert = crate::select::Source::new(&export)?.emit(&[0], 256)?;
        let mut bytes = Vec::new();
        cert.write(&mut bytes, Format::Bincode)?;
        let digest: [u8; 32] = Sha256::digest(&bytes).into();
        let size = bytes.len() as u64;
        let check = |actual, length| (actual, length) == (digest, size);
        assert_eq!(
            decode_checked(bytes.as_slice(), check)?.rules.len(),
            cert.rules.len()
        );
        bytes[0] ^= 0xff;
        let error = decode_checked(bytes.as_slice(), check).err().unwrap();
        assert!(format!("{error:#}").contains("certificate checksum differs"));
        Ok(())
    }
}
