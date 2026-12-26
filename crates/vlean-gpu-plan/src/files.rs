//! Artifacts named by the SHA-256 of their contents.
use bincode::Options;
use eyre::{ensure, Result, WrapErr};
use serde::{de::DeserializeOwned, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::VecDeque,
    fs::{self, File},
    io::{self, BufWriter, Read, Write},
    path::{Path, PathBuf},
    thread::{self, JoinHandle},
};
use vlean_cert::{Certificate, Format};
use vlean_verify::wire::open_input;

/// A bound on what a reader allocates for one artifact.
const LIMIT: u64 = 16 << 30;

pub fn hex(digest: impl AsRef<[u8]>) -> String {
    digest.as_ref().iter().map(|b| format!("{b:02x}")).collect()
}

/// Checked before any artifact name becomes a path.
pub fn check_name(name: &str) -> Result<()> {
    ensure!(
        name.len() == 64
            && name
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        "invalid artifact checksum {name:?}"
    );
    Ok(())
}

struct Hashing<T> {
    inner: T,
    hash: Sha256,
}

impl<T> Hashing<T> {
    fn new(inner: T) -> Self {
        Self {
            inner,
            hash: Sha256::new(),
        }
    }
}

impl<T: Read> Read for Hashing<T> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
}

impl<T: Write> Write for Hashing<T> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let n = self.inner.write(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

/// One batch can produce a certificate and a boundary. If the disk falls behind, wait for
/// the oldest flush instead of accumulating open files and threads across the whole export.
const MAX_FLUSHES: usize = 2;

#[derive(Default)]
pub struct Unsynced(VecDeque<JoinHandle<io::Result<()>>>);

impl Unsynced {
    fn push(&mut self, file: File) -> Result<()> {
        if self.0.len() == MAX_FLUSHES {
            self.wait_oldest()?;
        }
        self.0
            .push_back(thread::Builder::new().spawn(move || file.sync_all())?);
        Ok(())
    }

    fn wait_oldest(&mut self) -> Result<()> {
        self.0
            .pop_front()
            .expect("pending flush")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            .wrap_err("sync a plan file")
    }

    /// Wait until every file is durable.
    pub fn finish(mut self) -> Result<()> {
        while !self.0.is_empty() {
            self.wait_oldest()?;
        }
        Ok(())
    }
}

impl Drop for Unsynced {
    fn drop(&mut self) {
        // On a planning or sync error, finish outstanding I/O before the directory is
        // handed back for recovery. Keep the original error.
        for sync in self.0.drain(..) {
            let _ = sync.join();
        }
    }
}

fn write_hashed<W: Write>(
    inner: W,
    write: impl FnOnce(&mut dyn Write) -> Result<()>,
) -> Result<(W, String)> {
    let mut out = BufWriter::with_capacity(1 << 20, Hashing::new(inner));
    write(&mut out)?;
    let out = out.into_inner().map_err(|e| e.into_error())?;
    Ok((out.inner, hex(out.hash.finalize())))
}

/// Write `dir/<checksum>` and return the checksum.
fn store(
    dir: &Path,
    unsynced: &mut Unsynced,
    write: impl FnOnce(&mut dyn Write) -> Result<()>,
) -> Result<String> {
    let staged = dir.join("staged");
    let (file, name) = write_hashed(File::create(&staged)?, write)?;
    fs::rename(staged, dir.join(&name))?;
    unsynced.push(file)?;
    Ok(name)
}

fn load<T>(path: PathBuf, name: &str, read: impl FnOnce(&mut dyn Read) -> Result<T>) -> Result<T> {
    check_name(name)?;
    let context = || format!("read {}", path.display());
    let mut input = Hashing::new(open_input(&path).wrap_err_with(context)?);
    let value = read(&mut input).wrap_err_with(context)?;
    io::copy(&mut input, &mut io::sink())?;
    ensure!(
        hex(input.hash.finalize()) == name,
        "checksum mismatch in {}",
        path.display()
    );
    Ok(value)
}

pub fn store_certificate(
    dir: &Path,
    certificate: &Certificate,
    unsynced: &mut Unsynced,
) -> Result<String> {
    store(&dir.join("certificates"), unsynced, |w| {
        Ok(certificate.write(w, Format::Bincode)?)
    })
}

/// The name that [`store_certificate`] would give, without a file.
pub fn certificate_name(certificate: &Certificate) -> Result<String> {
    let write = |w: &mut dyn Write| Ok(certificate.write(w, Format::Bincode)?);
    Ok(write_hashed(io::sink(), write)?.1)
}

pub fn load_certificate(dir: &Path, name: &str) -> Result<Certificate> {
    load(dir.join("certificates").join(name), name, |r| {
        Ok(Certificate::read(r, Format::Bincode, LIMIT)?)
    })
}

fn options() -> impl Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(LIMIT)
}

pub fn store_boundary(
    dir: &Path,
    value: &impl Serialize,
    unsynced: &mut Unsynced,
) -> Result<String> {
    store(&dir.join("boundaries"), unsynced, |w| {
        Ok(options().serialize_into(w, value)?)
    })
}

pub fn load_boundary<T: DeserializeOwned>(dir: &Path, name: &str) -> Result<T> {
    load(dir.join("boundaries").join(name), name, |r| {
        Ok(options().deserialize_from(io::BufReader::new(r))?)
    })
}

/// Write a JSON file with a fixed name and return its checksum.
pub fn store_json(path: &Path, value: &impl Serialize) -> Result<String> {
    let bytes = serde_json::to_vec(value)?;
    let mut file = File::create_new(path)?;
    file.write_all(&bytes)?;
    file.sync_all()?;
    Ok(hex(Sha256::digest(bytes)))
}

pub fn load_json<T: DeserializeOwned>(path: &Path, checksum: &str) -> Result<T> {
    load(path.to_owned(), checksum, |r| {
        let mut bytes = Vec::new();
        r.read_to_end(&mut bytes)?;
        Ok(serde_json::from_slice(&bytes)?)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_flush_error_stops_the_writer_and_drains_pending_work() {
        let (sent, received) = std::sync::mpsc::channel();
        let mut pending = Unsynced::default();
        pending
            .0
            .push_back(thread::spawn(|| Err(io::Error::other("disk error"))));
        pending.0.push_back(thread::spawn(move || {
            sent.send(()).unwrap();
            Ok(())
        }));
        let error = pending.push(File::open(".").unwrap()).unwrap_err();
        assert_eq!(error.root_cause().to_string(), "disk error");
        assert_eq!(pending.0.len(), 1);
        drop(pending);
        received.try_recv().unwrap();
    }
}
