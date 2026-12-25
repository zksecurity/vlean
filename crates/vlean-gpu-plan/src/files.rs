//! Artifacts named by the SHA-256 of their contents.
use bincode::Options;
use eyre::{ensure, Result, WrapErr};
use serde::{de::DeserializeOwned, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io::{self, BufWriter, Read, Write},
    path::{Path, PathBuf},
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

/// Write `dir/<checksum>` and return the checksum.
fn store(dir: &Path, write: impl FnOnce(&mut dyn Write) -> Result<()>) -> Result<String> {
    let staged = dir.join("staged");
    let mut out = BufWriter::with_capacity(1 << 20, Hashing::new(File::create(&staged)?));
    write(&mut out)?;
    let out = out.into_inner().map_err(|e| e.into_error())?;
    out.inner.sync_all()?;
    let name = hex(out.hash.finalize());
    fs::rename(staged, dir.join(&name))?;
    Ok(name)
}

fn load<T>(path: PathBuf, name: &str, read: impl FnOnce(&mut dyn Read) -> Result<T>) -> Result<T> {
    check_name(name)?;
    let context = || format!("read {}", path.display());
    let mut input = Hashing::new(open_input(&path)?);
    let value = read(&mut input).wrap_err_with(context)?;
    io::copy(&mut input, &mut io::sink())?;
    ensure!(
        hex(input.hash.finalize()) == name,
        "checksum mismatch in {}",
        path.display()
    );
    Ok(value)
}

pub fn store_certificate(dir: &Path, certificate: &Certificate) -> Result<String> {
    store(&dir.join("certificates"), |w| {
        Ok(certificate.write(w, Format::Bincode)?)
    })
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

pub fn store_boundary(dir: &Path, value: &impl Serialize) -> Result<String> {
    store(&dir.join("boundaries"), |w| {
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
