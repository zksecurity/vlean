//! Private search scratch, never a candidate checkpoint or a published archive.
use super::{Cost, Piece};
use eyre::{ensure, Result, WrapErr};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, BufReader, BufWriter, Read, Seek, SeekFrom, Write},
    os::{fd::AsRawFd, unix::fs::OpenOptionsExt},
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
};
use vlean_cert::{Certificate, Format};
use vlean_refcheck::CheckedBatch;

struct HashIo<T>(T, Sha256);
impl<T: Read> Read for HashIo<T> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.0.read(buf)?;
        self.1.update(&buf[..n]);
        Ok(n)
    }
}
impl<T: Write> Write for HashIo<T> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let n = self.0.write(buf)?;
        self.1.update(&buf[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.0.flush()
    }
}

struct Frame {
    len: u64,
    digest: [u8; 32],
    checked: CheckedBatch,
    cost: Cost,
}

pub(crate) struct PieceSpool {
    file: File,
    pieces: Vec<Frame>,
}

impl PieceSpool {
    pub(crate) fn new(dir: &Path) -> Result<Self> {
        let options = || {
            let mut options = OpenOptions::new();
            options.read(true).write(true).mode(0o600);
            options
        };
        let file = match options().custom_flags(libc::O_TMPFILE).open(dir) {
            Ok(file) => file,
            Err(_) => {
                // Some backing filesystems do not support O_TMPFILE. Unlink
                // before writing any data. A kill in between can leave only
                // an empty file, never piece data or a checkpoint.
                static NONCE: AtomicU64 = AtomicU64::new(0);
                let jobs = dir.join("jobs");
                match fs::create_dir(&jobs) {
                    Ok(()) => {}
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(error) => {
                        return Err(error).wrap_err("create cut scratch staging directory")
                    }
                }
                ensure!(
                    jobs.symlink_metadata()?.is_dir(),
                    "expected a job directory at {jobs:?}"
                );
                let path = jobs.join(format!(
                    "staged.partial-cut-{}-{}",
                    std::process::id(),
                    NONCE.fetch_add(1, Ordering::Relaxed),
                ));
                let file = options()
                    .create_new(true)
                    .open(&path)
                    .wrap_err("open cut scratch")?;
                fs::remove_file(path).wrap_err("unlink cut scratch")?;
                file
            }
        };
        Ok(Self {
            file,
            pieces: vec![],
        })
    }

    pub(crate) fn push(&mut self, piece: Piece) -> Result<()> {
        let Piece {
            certificate,
            checked,
            cost,
        } = piece;
        let start = self.file.stream_position()?;
        let digest = {
            let mut writer = HashIo(
                BufWriter::with_capacity(1 << 20, &mut self.file),
                Sha256::new(),
            );
            certificate
                .write(&mut writer, Format::Bincode)
                .wrap_err("write cut scratch")?;
            writer.flush()?;
            std::mem::take(&mut writer.1).finalize().into()
        };
        drop(certificate);
        let len = self.file.stream_position()? - start;
        self.pieces.push(Frame {
            len,
            digest,
            checked,
            cost,
        });
        // Release dirty scratch cache before building the next candidate.
        self.file.sync_data().wrap_err("sync cut scratch")?;
        if let (Ok(start), Ok(len)) = (libc::off_t::try_from(start), libc::off_t::try_from(len)) {
            unsafe {
                libc::posix_fadvise(self.file.as_raw_fd(), start, len, libc::POSIX_FADV_DONTNEED)
            };
        }
        Ok(())
    }

    pub(crate) fn uncache(&self) {
        unsafe { libc::posix_fadvise(self.file.as_raw_fd(), 0, 0, libc::POSIX_FADV_DONTNEED) };
    }

    pub(crate) fn load(&mut self) -> Result<Vec<Piece>> {
        self.file.seek(SeekFrom::Start(0))?;
        let mut reader = BufReader::new(&mut self.file);
        self.pieces
            .iter()
            .map(|frame| {
                let mut input = HashIo((&mut reader).take(frame.len), Sha256::new());
                let certificate = Certificate::read(&mut input, Format::Bincode, frame.len)
                    .wrap_err("read cut scratch")?;
                let HashIo(bytes, hash) = input;
                ensure!(
                    bytes.limit() == 0 && <[u8; 32]>::from(hash.finalize()) == frame.digest,
                    "cut scratch piece checksum differs"
                );
                Ok(Piece {
                    certificate,
                    checked: frame.checked.clone(),
                    cost: frame.cost.clone(),
                })
            })
            .collect()
    }
}

#[cfg(test)]
pub(super) struct Scratch(std::path::PathBuf);

#[cfg(test)]
impl Scratch {
    pub(super) fn new() -> Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/tmp");
        fs::create_dir_all(&root)?;
        let path = root.join(format!(
            "cut-spool-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }

    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}

#[cfg(test)]
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scratch_rejects_corrupted_frame_bytes_that_still_decode() -> Result<()> {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let certificate = crate::select::Source::new(&path)?.emit(&[0], 256)?;
        let mut changed = certificate.clone();
        changed.exports[0] ^= 1;
        let checked = vlean_refcheck::check(&certificate)?;
        let scratch = Scratch::new()?;
        let mut spool = PieceSpool::new(scratch.path())?;
        spool.push(Piece {
            certificate,
            checked,
            cost: Cost::default(),
        })?;
        spool.load()?;
        let mut replacement = vec![];
        changed.write(&mut replacement, Format::Bincode)?;
        let len = replacement.len() as u64;
        assert_eq!(len, spool.pieces[0].len);
        Certificate::read(replacement.as_slice(), Format::Bincode, len)?;
        spool.file.seek(SeekFrom::Start(0))?;
        spool.file.write_all(&replacement)?;
        let error = spool.load().err().expect("changed bytes must fail");
        assert!(format!("{error:#}").contains("cut scratch piece checksum differs"));
        Ok(())
    }
}
