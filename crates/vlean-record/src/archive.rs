//! A directory of ordinary vlean-cert binaries. Only the manifest gives
//! them order. Checksums detect corruption, they do not prove a derivation.
use super::{Job, Recorder};
use eyre::{ensure, OptionExt, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use vlean_cert::{Certificate, Format};

const VERSION: u32 = 1;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Batch {
    pub indices: Vec<usize>,
    pub rows: usize,
    pub bytes: u64,
    pub sha256: [u8; 32],
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    version: u32,
    input_sha256: [u8; 32],
    batches: Vec<Batch>,
}

pub struct Archive {
    path: PathBuf,
    manifest: Manifest,
}

pub(super) struct Hashed<T> {
    pub inner: T,
    pub hash: Sha256,
}

impl<R: Read> Read for Hashed<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
}
impl<W: Write> Write for Hashed<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let n = self.inner.write(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

impl Recorder {
    /// Write to a new directory. A failed export has no manifest and cannot
    /// be opened as an archive. Files are named by position, never by input text.
    pub fn export(
        &self,
        jobs: &[Job],
        workers: usize,
        max_rows: Option<usize>,
        path: &Path,
    ) -> Result<Archive> {
        fs::create_dir(path)?;
        let results = self.record(jobs, workers, max_rows, |i, cert| {
            let mut out = BufWriter::new(Hashed {
                inner: File::create_new(path.join(format!("{i}.bin")))?,
                hash: Sha256::default(),
            });
            cert.write(&mut out, Format::Bincode)?;
            out.flush()?;
            let file = out.into_inner().map_err(|e| e.into_error())?;
            Ok(Batch {
                indices: jobs[i].indices.clone(),
                rows: cert.rules.len(),
                bytes: file.inner.metadata()?.len(),
                sha256: file.hash.finalize().into(),
            })
        })?;
        let manifest = Manifest {
            version: VERSION,
            input_sha256: self.input_sha256,
            batches: results.into_iter().map(|r| r.output).collect(),
        };
        let tmp = path.join("manifest.tmp");
        let mut file = BufWriter::new(File::create_new(&tmp)?);
        serde_json::to_writer(&mut file, &manifest)?;
        file.flush()?;
        fs::rename(tmp, path.join("manifest.json"))?;
        Ok(Archive {
            path: path.into(),
            manifest,
        })
    }
}

impl Archive {
    pub fn open(path: &Path) -> Result<Self> {
        let manifest: Manifest =
            serde_json::from_reader(BufReader::new(File::open(path.join("manifest.json"))?))?;
        ensure!(manifest.version == VERSION, "unsupported recording format");
        ensure!(!manifest.batches.is_empty(), "empty recording");
        Ok(Self {
            path: path.into(),
            manifest,
        })
    }

    pub fn batches(&self) -> &[Batch] {
        &self.manifest.batches
    }
    pub fn input_sha256(&self) -> [u8; 32] {
        self.manifest.input_sha256
    }

    /// Check transport integrity and decode a single untrusted certificate.
    /// The caller sets its own byte limit independently of the manifest.
    pub fn read(&self, i: usize, limit: u64) -> Result<Certificate> {
        let batch = self
            .batches()
            .get(i)
            .ok_or_eyre("batch outside recording")?;
        ensure!(batch.bytes <= limit, "recording batch exceeds byte limit");
        let file = File::open(self.path.join(format!("{i}.bin")))?;
        ensure!(
            file.metadata()?.len() == batch.bytes,
            "incorrect certificate length"
        );
        let mut reader = Hashed {
            inner: BufReader::new(file),
            hash: Sha256::default(),
        };
        let cert = Certificate::read(&mut reader, Format::Bincode, batch.bytes)?;
        ensure!(
            <[u8; 32]>::from(reader.hash.finalize()) == batch.sha256,
            "incorrect certificate checksum"
        );
        ensure!(
            cert.boundary.is_none() && cert.rules.len() == batch.rows,
            "unexpected certificate shape"
        );
        Ok(cert)
    }
}
