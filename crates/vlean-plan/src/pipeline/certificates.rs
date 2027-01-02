use super::{certificate_path, publish, publish_file, StoredPlan};
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    fs::{self, File},
    io::{self, BufReader, BufWriter, Read, Write},
    path::{Path, PathBuf},
};
use vlean_cert::{Certificate, Format};
use vlean_hash as h;
use vlean_verify::wire;

pub(super) fn key(imports: &h::Digest, exports: &h::Digest) -> String {
    h::to_u32s(&h::compress(imports, exports))
        .map(|x| format!("{x:08x}"))
        .concat()
}

/// The largest certificate file that the prover reads or saves.
pub(super) const CERTIFICATE_LIMIT: u64 = 4 << 30;

#[derive(Serialize, Deserialize)]
struct Check {
    key: String,
    #[serde(default)]
    binding: Option<[u8; 32]>,
    digest: [u8; 32],
    rows: u64,
    bytes: u64,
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
) -> Result<Certificate> {
    let check = open_check(dest)?;
    ensure!(
        dest.file_stem()
            .is_some_and(|key| key == check.key.as_str())
            && check.binding == binding
            && check.rows <= max_rows,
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

pub(super) fn matches_check(dest: &Path, max_rows: u64, binding: Option<[u8; 32]>) -> bool {
    open_check(dest).is_ok_and(|check| {
        dest.file_stem()
            .is_some_and(|key| key == check.key.as_str())
            && check.binding == binding
            && check.rows <= max_rows
            && fingerprint(dest).is_ok_and(|pair| pair == (check.digest, check.bytes))
    })
}

/// Saves the certificates of accepted recordings. The first failed write stops further saving, and
/// a proof that needs a missing certificate records it again.
pub(crate) struct CertificateCache {
    dir: PathBuf,
    binding: Option<[u8; 32]>,
    failure: std::sync::Mutex<Option<String>>,
}

/// The certificate of a recording that no batch has accepted yet, in `<key>.recording`.
/// `CertificateCache::accept` renames it to `<key>.bin`. Dropping it removes the file, so a rejected
/// recording leaves nothing behind. A killed planner can, and the next one removes it.
pub(crate) struct StagedCertificate {
    file: PathBuf,
    check: Check,
}

impl StagedCertificate {
    pub(crate) fn read(&self) -> Result<Certificate> {
        read_checked(&self.file, |digest, bytes| {
            (digest, bytes) == (self.check.digest, self.check.bytes)
        })
    }
}

impl Drop for StagedCertificate {
    fn drop(&mut self) {
        // The file is already gone if the certificate was accepted.
        let _ = fs::remove_file(&self.file);
    }
}

impl CertificateCache {
    pub(crate) fn new(run: &Path) -> Result<Self> {
        Ok(Self {
            dir: run.join("certificates"),
            binding: binding(run)?,
            failure: Default::default(),
        })
    }

    fn note_failure(&self, error: eyre::Report) {
        self.failure
            .lock()
            .unwrap()
            .get_or_insert_with(|| format!("{error:#}"));
    }

    pub(crate) fn report_failure(&self) {
        if let Some(error) = self.failure.lock().unwrap().take() {
            eprintln!("stopped saving planned certificates: {error}");
        }
    }

    pub(crate) fn stage(&self, key: &str, cert: &Certificate) -> Option<StagedCertificate> {
        if self.failure.lock().unwrap().is_some() {
            return None;
        }
        let file = self.dir.join(format!("{key}.recording"));
        let staged = cache_directory_exists(&self.dir)
            .and_then(|_| encode(&file, cert, self.binding))
            .wrap_err_with(|| format!("save {}", file.display()));
        match staged {
            Ok(check) => Some(StagedCertificate { file, check }),
            Err(error) => {
                self.note_failure(error);
                None
            }
        }
    }

    /// Publish the certificate of an accepted batch.
    pub(crate) fn accept(&self, staged: StagedCertificate) {
        let dest = staged.file.with_extension("bin");
        let result = cache_directory_exists(&self.dir)
            .and_then(|_| Ok(fs::rename(&staged.file, &dest)?))
            .and_then(|()| {
                save_check(&dest, &staged.check).inspect_err(|_| {
                    // K cannot use the file, unless an earlier plan saved the same certificate.
                    if !matches_check(&dest, staged.check.rows, self.binding) {
                        let _ = remove_file(&dest);
                        let _ = remove_file(&dest.with_extension("check"));
                    }
                })
            })
            .wrap_err_with(|| format!("save {}", dest.display()));
        if let Err(error) = result {
            self.note_failure(error);
        }
    }
}

/// Remove the job files and certificates that neither the plan on disk nor `writer` uses.
pub(crate) fn prune_unpublished(run: &Path, writer: Option<&super::BatchWriter>) -> Result<()> {
    let next = writer.map(|w| &w.index);
    // The plan rename can succeed before the manifest publication fails.
    let mut keep = match super::load(run) {
        Ok(plan) => {
            plan.jobs.prune_with(run, next)?;
            retained_paths(&plan, run)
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
    prune_directory(&run.join("certificates"), &keep)
}

pub(super) fn remove_file(path: &Path) -> Result<()> {
    match fs::remove_file(path) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        result => Ok(result?),
    }
}

/// Hashes a job file or certificate while writing it.
pub(super) struct HashWriter {
    pub(super) file: File,
    pub(super) sha: Sha256,
    bytes: u64,
}

impl HashWriter {
    pub(super) fn new(file: File) -> Self {
        Self {
            file,
            sha: Sha256::new(),
            bytes: 0,
        }
    }
}

impl Write for HashWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() as u64 > CERTIFICATE_LIMIT - self.bytes {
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

/// Save a certificate at a path that starts with its key.
fn encode(dest: &Path, cert: &Certificate, binding: Option<[u8; 32]>) -> Result<Check> {
    let (digest, bytes) = publish_file(dest, |file| {
        let mut w = BufWriter::new(HashWriter::new(file));
        cert.write(&mut w, Format::Bincode)?;
        w.flush()?;
        let hash = w.get_mut();
        hash.file.sync_all()?;
        Ok((std::mem::take(&mut hash.sha).finalize().into(), hash.bytes))
    })?;
    Ok(Check {
        key: dest.file_stem().unwrap().to_string_lossy().into_owned(),
        binding,
        digest,
        rows: cert.rules.len() as u64,
        bytes,
    })
}

pub(super) fn write(dest: &Path, cert: &Certificate, binding: Option<[u8; 32]>) -> Result<()> {
    let check = encode(dest, cert, binding)?;
    if let Err(error) = save_check(dest, &check) {
        eprintln!("cannot save certificate checksum: {error:#}");
    }
    Ok(())
}

fn save_check(dest: &Path, check: &Check) -> Result<()> {
    publish(&dest.with_extension("check"), |w| {
        Ok(serde_json::to_writer(w, check)?)
    })
    .wrap_err_with(|| format!("write certificate checksum for {}", dest.display()))
}

fn retained_paths(plan: &StoredPlan, run: &Path) -> HashSet<PathBuf> {
    let mut keep = HashSet::new();
    for batch in &plan.batches {
        let dest = certificate_path(run, batch.certificate_key());
        if batch.piece.is_none() {
            keep.insert(dest.with_extension("check"));
        }
        keep.insert(dest);
    }
    keep
}

/// Remove the certificates that `plan` does not use.
pub(crate) fn prune(plan: &StoredPlan, run: &Path) -> Result<()> {
    prune_directory(&run.join("certificates"), &retained_paths(plan, run))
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
        // Earlier versions kept unaccepted recordings in these directories.
        if (name == "packing" || name == "recordings") && entry.file_type()?.is_dir() {
            fs::remove_dir_all(entry.path())?;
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
                "bin" | "check" | "recording" | "bin.recording" | "check.recording"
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
    fn only_an_accepted_certificate_keeps_its_file() -> Result<()> {
        let run = std::env::temp_dir().join(format!("vlean-staged-{}", std::process::id()));
        fs::create_dir(&run)?;
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let cert = crate::select::Source::recorded(&export)?.assemble(&[0], Some(256))?;
        let files = || -> Result<Vec<String>> {
            let mut names = fs::read_dir(run.join("certificates"))?
                .map(|entry| Ok(entry?.file_name().into_string().unwrap()))
                .collect::<Result<Vec<_>>>()?;
            names.sort();
            Ok(names)
        };
        let cache = CertificateCache::new(&run)?;
        let staged = cache.stage("refused", &cert).expect("staged certificate");
        assert_eq!(staged.read()?.rules.len(), cert.rules.len());
        assert_eq!(files()?, ["refused.recording"]);
        drop(staged);
        assert!(files()?.is_empty());
        cache.accept(cache.stage("accepted", &cert).expect("staged certificate"));
        assert_eq!(files()?, ["accepted.bin", "accepted.check"]);
        let dest = run.join("certificates/accepted.bin");
        assert!(matches_check(&dest, 256, None) && !matches_check(&dest, 256, Some([0; 32])));

        // A damaged file is not read back, and a failed write stops further saving.
        let staged = cache.stage("damaged", &cert).expect("staged certificate");
        fs::write(&staged.file, b"damaged")?;
        assert!(staged.read().is_err());
        fs::remove_file(&staged.file)?;
        cache.accept(staged);
        assert!(cache.stage("later", &cert).is_none());
        assert_eq!(files()?, ["accepted.bin", "accepted.check"]);
        fs::remove_dir_all(&run)?;
        Ok(())
    }

    #[test]
    fn a_certificate_over_the_read_limit_is_not_published() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("vlean-oversized-{}", std::process::id()));
        fs::create_dir(&dir)?;
        let save = |name: &str, tail: &[u8]| {
            publish_file(&dir.join(name), |file| {
                let mut w = HashWriter::new(file);
                w.bytes = CERTIFICATE_LIMIT - 3;
                Ok(w.write_all(tail)?)
            })
        };
        save("largest", b"abc")?;
        let error = save("oversized", b"abcd").unwrap_err();
        assert!(format!("{error:#}").contains("certificate exceeds file size limit"));
        let files = fs::read_dir(&dir)?
            .map(|entry| Ok(entry?.file_name()))
            .collect::<Result<Vec<_>>>()?;
        assert_eq!(files, ["largest"]);
        fs::remove_dir_all(&dir)?;
        Ok(())
    }

    #[test]
    fn a_corrupted_certificate_fails_the_check_before_decoding() -> Result<()> {
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let cert = crate::select::Source::recorded(&export)?.assemble(&[0], Some(256))?;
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
