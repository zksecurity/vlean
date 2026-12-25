//! File offsets serve as registry-wide IDs. Nodes and term roots are framed
//! by their length. The footer locates the directory and seals the stream.
use super::{index::Index, Directory};
use eyre::{ensure, Result};
use rustc_hash::FxHasher;
use serde::de::DeserializeOwned;
use sha2::{Digest, Sha256};
use std::fs::{File, OpenOptions};
use std::hash::Hasher;
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::unix::fs::FileExt;
use std::path::Path;

const MAGIC: &[u8; 8] = b"VLEANRG1";
const FOOTER: u64 = 8 + 32;

// Exact copies of frequently reused short frames avoid random disk reads
// back into the older part of a library. A miss always uses the full index.
#[derive(Clone)]
struct Cached {
    pos: u64,
    length: u8,
    bytes: [u8; 55],
}

pub(super) struct Writer {
    cache: Vec<Cached>,
    index: Index,
    out: BufWriter<File>,
    input: File,
    pos: u64,
    checksum: Sha256,
    scratch: Vec<u8>,
}

impl Writer {
    pub fn create(path: &Path) -> Result<Self> {
        let file = OpenOptions::new().create_new(true).write(true).open(path)?;
        let dir = match path.parent() {
            Some(dir) if !dir.as_os_str().is_empty() => dir,
            _ => Path::new("."),
        };
        let mut writer = Self {
            cache: Vec::new(),
            index: Index::new(dir)?,
            out: BufWriter::with_capacity(1 << 26, file),
            input: File::open(path)?,
            pos: 0,
            checksum: Sha256::new(),
            scratch: Vec::new(),
        };
        writer.write(MAGIC)?;
        Ok(writer)
    }

    fn write(&mut self, bytes: &[u8]) -> Result<()> {
        self.out.write_all(bytes)?;
        self.checksum.update(bytes);
        self.pos += bytes.len() as u64;
        Ok(())
    }

    pub fn frame(&mut self, data: &[u8]) -> Result<u64> {
        let start = self.pos;
        self.write(&u32::try_from(data.len())?.to_le_bytes())?;
        self.write(data)?;
        Ok(start)
    }

    pub fn intern(&mut self, data: &[u8]) -> Result<(u64, bool)> {
        let mut h = FxHasher::default();
        h.write(data);
        self.probe(h.finish(), data)
    }

    fn probe(&mut self, mut hash: u64, data: &[u8]) -> Result<(u64, bool)> {
        const SLOTS: usize = 1 << 18;
        let slot = (hash as usize) & (SLOTS - 1);
        if let Some(hit) = self.cache.get(slot) {
            if hit.pos != 0 && hit.bytes[..hit.length as usize] == *data {
                return Ok((hit.pos, false));
            }
        }
        while let Some(start) = self.index.get(hash) {
            let buffered = self.pos - self.out.buffer().len() as u64;
            let equal = if start >= buffered {
                let i = (start - buffered) as usize;
                let b = &self.out.buffer()[i..];
                b[..4] == (data.len() as u32).to_le_bytes() && &b[4..4 + data.len()] == data
            } else {
                // A frame can straddle the buffer boundary.
                if start + 4 + data.len() as u64 > buffered {
                    self.out.flush()?;
                }
                // Read the length and bytes with one pread on a match.
                // A shorter frame at the end of the file cannot match.
                let n = 4 + data.len();
                if start + n as u64 > self.pos {
                    false
                } else {
                    self.scratch.resize(n, 0);
                    self.input.read_exact_at(&mut self.scratch, start)?;
                    self.scratch[..4] == (data.len() as u32).to_le_bytes()
                        && self.scratch[4..] == *data
                }
            };
            if equal {
                // Populate only on reuse of flushed data. New nodes and
                // short-range repeats already live in the write buffer.
                if start < buffered && data.len() <= 55 {
                    if self.cache.is_empty() {
                        self.cache.resize(
                            SLOTS,
                            Cached {
                                pos: 0,
                                length: 0,
                                bytes: [0; 55],
                            },
                        );
                    }
                    let hit = &mut self.cache[slot];
                    hit.pos = start;
                    hit.length = data.len() as u8;
                    hit.bytes[..data.len()].copy_from_slice(data);
                }
                return Ok((start, false));
            }
            hash = hash.wrapping_add(1);
        }
        let pos = self.frame(data)?;
        self.index.insert(hash, pos)?;
        Ok((pos, true))
    }

    pub fn finish(mut self, directory: &Directory) -> Result<()> {
        let pos = self.frame(&postcard::to_stdvec(directory)?)?;
        self.write(&pos.to_le_bytes())?;
        self.out.write_all(&self.checksum.finalize())?;
        self.out.flush()?;
        Ok(())
    }
}

pub(super) struct Reader {
    input: BufReader<File>,
    pos: u64,
    end: u64,
    buf: Vec<u8>,
}

impl Reader {
    pub fn open(path: &Path, limit: u64) -> Result<(Self, Directory)> {
        let mut input = BufReader::with_capacity(1 << 16, File::open(path)?);
        let len = input.get_ref().metadata()?.len();
        ensure!(len >= 8 + FOOTER, "incomplete registry");
        let mut magic = [0; 8];
        input.read_exact(&mut magic)?;
        ensure!(&magic == MAGIC, "unknown registry format");
        let mut checksum = Sha256::new();
        checksum.update(magic);
        let end = len - FOOTER;
        std::io::copy(&mut input.by_ref().take(end - 8), &mut checksum)?;
        let mut offset = [0; 8];
        input.read_exact(&mut offset)?;
        checksum.update(offset);
        let mut expected = [0; 32];
        input.read_exact(&mut expected)?;
        ensure!(
            <[u8; 32]>::from(checksum.finalize()) == expected,
            "incorrect registry checksum"
        );
        // Shared rows are scattered throughout the file. Keep short reads
        // small and avoid a stream_position syscall on every reference.
        let mut reader = Reader {
            input: BufReader::with_capacity(1024, input.into_inner()),
            pos: len,
            end,
            buf: Vec::new(),
        };
        let pos = u64::from_le_bytes(offset);
        let mut remaining = limit;
        let dir = reader.read(pos, &mut remaining)?;
        ensure!(reader.pos == end, "invalid directory length");
        reader.end = pos;
        Ok((reader, dir))
    }

    pub fn read<T: DeserializeOwned>(&mut self, pos: u64, remaining: &mut u64) -> Result<T> {
        ensure!(
            pos >= 8 && pos <= self.end.saturating_sub(4),
            "invalid registry offset"
        );
        let delta = pos as i128 - self.pos as i128;
        if delta != 0 {
            self.input.seek_relative(delta.try_into()?)?;
        }
        self.pos = pos;
        let mut len = [0; 4];
        self.input.read_exact(&mut len)?;
        self.pos += 4;
        let len = u64::from(u32::from_le_bytes(len));
        ensure!(len <= self.end - pos - 4, "invalid registry frame length");
        ensure!(len + 4 <= *remaining, "registry read exceeds byte limit");
        *remaining -= len + 4;
        self.buf.resize(len as usize, 0);
        self.input.read_exact(&mut self.buf)?;
        self.pos += len;
        let (obj, rest) = postcard::take_from_bytes(&self.buf)?;
        ensure!(rest.is_empty(), "trailing bytes in registry frame");
        Ok(obj)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn collisions_compare_bytes_before_and_after_spill() -> Result<()> {
        let path = std::env::temp_dir().join(format!("vlean-spill-{}", std::process::id()));
        let mut w = Writer::create(&path)?;
        w.index = Index::with_file_bits(&std::env::temp_dir(), 9)?;
        let (a, _) = w.probe(5, b"hello")?;
        let (b, _) = w.probe(5, b"world")?;
        assert_ne!(a, b);
        assert_eq!(w.probe(5, b"hello")?, (a, false));
        for i in 0..100_000u32 {
            assert!(w.intern(&i.to_le_bytes())?.1);
        }
        assert_eq!(w.index.file_backed(), 256);
        w.out.flush()?;
        assert_eq!(w.probe(5, b"world")?, (b, false));
        assert_eq!(w.probe(5, b"world")?, (b, false));
        assert_eq!(w.probe(5, b"hello")?, (a, false));
        assert!(w.probe(5, b"another")?.1);
        assert!(w.probe(5, b"hel")?.1);
        assert!(w.probe(5, &[0; 300])?.1);
        for i in 0..100_000u32 {
            assert!(!w.intern(&i.to_le_bytes())?.1);
        }
        drop(w);
        std::fs::remove_file(path)?;
        Ok(())
    }
}
