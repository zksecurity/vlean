//! Private search scratch, never a candidate checkpoint or a published archive.
use super::{Cost, Piece};
use eyre::{Result, WrapErr};
use std::{
    fs::{self, File, OpenOptions},
    io::{BufReader, BufWriter, Read, Seek, SeekFrom, Write},
    os::{fd::AsRawFd, unix::fs::OpenOptionsExt},
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
};
use vlean_cert::{Certificate, Format};
use vlean_refcheck::CheckedBatch;

pub(crate) struct PieceSpool {
    file: File,
    pieces: Vec<(u64, CheckedBatch, Cost)>,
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
                let path = dir.join(format!(
                    ".cut-spool-{}-{}",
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
        let mut writer = BufWriter::with_capacity(1 << 20, &mut self.file);
        certificate
            .write(&mut writer, Format::Bincode)
            .wrap_err("write cut scratch")?;
        writer.flush()?;
        drop(writer);
        drop(certificate);
        let len = self.file.stream_position()? - start;
        self.pieces.push((len, checked, cost));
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
            .cloned()
            .map(|(len, checked, cost)| {
                let certificate = Certificate::read((&mut reader).take(len), Format::Bincode, len)
                    .wrap_err("read cut scratch")?;
                Ok(Piece {
                    certificate,
                    checked,
                    cost,
                })
            })
            .collect()
    }
}
