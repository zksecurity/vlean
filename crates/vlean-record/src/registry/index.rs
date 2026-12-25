//! Scratch index only. Equality always compares the complete encoded bytes
//! in the scratch file, even on a hash hit.
//!
//! Hashes are split over independent open-addressing tables, so growth copies
//! a small part of the index at a time. A table orders its slots by the high
//! bits of the mixed hash, which makes that copy sequential in both tables.
//! Small tables are anonymous memory. Large ones are mapped from unnamed
//! files, so the kernel can write them back and reclaim their pages.
use eyre::{ensure, eyre, Result, WrapErr};
use memmap2::{Advice, MmapMut};
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

// The interner does not use these yet.
#[allow(dead_code)]
mod exact;
#[allow(dead_code)]
mod slots;
#[allow(unused_imports)]
pub(super) use exact::{Exact, ExactWorker, Usage};

const SHARD_BITS: u32 = 8;
/// Mixed hash and file offset, both native-endian. Offset zero marks a free
/// slot, since no frame starts there.
const SLOT: usize = 16;
const INITIAL_BITS: u32 = 8;
/// Tables from this size (2 MiB) are file-backed. The others take at most
/// 256 MiB together.
const FILE_BITS: u32 = 17;

pub(super) struct Index {
    shards: Vec<Table>,
    dir: PathBuf,
    file_bits: u32,
}

impl Index {
    /// Large tables use unnamed files in `dir`.
    pub fn new(dir: &Path) -> Result<Self> {
        Self::with_file_bits(dir, FILE_BITS)
    }

    pub(super) fn with_file_bits(dir: &Path, file_bits: u32) -> Result<Self> {
        Ok(Self {
            shards: (0..1 << SHARD_BITS)
                .map(|_| Table::new(INITIAL_BITS, None))
                .collect::<Result<_>>()?,
            dir: dir.to_owned(),
            file_bits,
        })
    }

    pub fn get(&self, hash: u64) -> Option<u64> {
        let key = mix(hash);
        let table = &self.shards[shard(key)];
        let (_, pos) = table.slot(table.find(key));
        (pos != 0).then_some(pos)
    }

    /// Replaces the offset if the hash is already present.
    pub fn insert(&mut self, hash: u64, pos: u64) -> Result<()> {
        ensure!(pos != 0, "offset zero is reserved");
        let key = mix(hash);
        let table = &mut self.shards[shard(key)];
        let mut i = table.find(key);
        if table.slot(i).1 == 0 {
            if (table.len + 1) * 4 > table.capacity() * 3 {
                let bits = table.bits + 1;
                let dir = (bits >= self.file_bits).then_some(self.dir.as_path());
                *table = table.grown(bits, dir)?;
                i = table.find(key);
            }
            table.len += 1;
        }
        table.set(i, key, pos);
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn file_backed(&self) -> usize {
        self.shards
            .iter()
            .filter(|t| t.bits >= self.file_bits)
            .count()
    }
}

/// The SplitMix64 finalizer. It is a bijection, so distinct hashes keep
/// distinct keys, and it scatters the consecutive hashes of collision probes.
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

fn varint(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn parse(bytes: &mut &[u8]) -> Result<u64> {
    let mut value = 0;
    for shift in (0..64).step_by(7) {
        let (&byte, rest) = bytes
            .split_first()
            .ok_or_else(|| eyre!("truncated index key"))?;
        *bytes = rest;
        value |= u64::from(byte & 0x7f) << shift;
        if byte < 0x80 {
            return Ok(value);
        }
    }
    Err(eyre!("invalid integer in the index"))
}

fn shard(key: u64) -> usize {
    (key >> (64 - SHARD_BITS)) as usize
}

/// Linear probing at a load of at most 3/4, so every search meets a free slot.
struct Table {
    map: MmapMut,
    bits: u32,
    len: usize,
}

impl Table {
    fn new(bits: u32, dir: Option<&Path>) -> Result<Self> {
        let bytes = 1usize
            .checked_shl(bits)
            .and_then(|slots| slots.checked_mul(SLOT))
            .ok_or_else(|| eyre!("registry index is too large"))?;
        let map = match dir {
            None => MmapMut::map_anon(bytes).wrap_err("cannot allocate the registry index")?,
            Some(dir) => map_scratch(dir, bytes).wrap_err_with(|| {
                format!(
                    "cannot reserve {bytes} bytes for the registry index in {}",
                    dir.display()
                )
            })?,
        };
        Ok(Self { map, bits, len: 0 })
    }

    fn capacity(&self) -> usize {
        1 << self.bits
    }

    fn slot(&self, i: usize) -> (u64, u64) {
        let slot = &self.map[i * SLOT..(i + 1) * SLOT];
        let (key, pos) = slot.split_at(8);
        (
            u64::from_ne_bytes(key.try_into().unwrap()),
            u64::from_ne_bytes(pos.try_into().unwrap()),
        )
    }

    fn set(&mut self, i: usize, key: u64, pos: u64) {
        let slot = &mut self.map[i * SLOT..(i + 1) * SLOT];
        slot[..8].copy_from_slice(&key.to_ne_bytes());
        slot[8..].copy_from_slice(&pos.to_ne_bytes());
    }

    /// The slot holding the key, or the free slot where it belongs.
    fn find(&self, key: u64) -> usize {
        let mut i = ((key << SHARD_BITS) >> (64 - self.bits)) as usize;
        loop {
            let (found, pos) = self.slot(i);
            if pos == 0 || found == key {
                return i;
            }
            i = (i + 1) & (self.capacity() - 1);
        }
    }

    /// A larger copy. The original stays valid if this fails.
    fn grown(&self, bits: u32, dir: Option<&Path>) -> Result<Self> {
        let mut table = Self::new(bits, dir)?;
        // Advice only affects readahead, so a refusal is harmless.
        let _ = self.map.advise(Advice::Sequential);
        for i in 0..self.capacity() {
            let (key, pos) = self.slot(i);
            if pos != 0 {
                table.set(table.find(key), key, pos);
            }
        }
        table.len = self.len;
        let _ = table.map.advise(Advice::Random);
        Ok(table)
    }
}

/// Maps a zeroed file that has no name. The mapping alone keeps it alive, and
/// the kernel frees its space on unmap or exit.
pub(super) fn map_scratch(dir: &Path, bytes: usize) -> Result<MmapMut> {
    let mut file = unnamed_file(dir)?;
    reserve(&mut file, bytes)?;
    // SAFETY: the file was created exclusively with owner-only permissions
    // and unlinked at once, and our only handle closes on return, so nothing
    // else modifies or truncates it while it is mapped. Its full length is
    // allocated, so a store does not fault for lack of space.
    Ok(unsafe { MmapMut::map_mut(&file)? })
}

pub(super) fn unnamed_file(dir: &Path) -> Result<File> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!(".vlean-index-{}-{id}", std::process::id()));
        match OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
        {
            Ok(file) => {
                std::fs::remove_file(&path)?;
                return Ok(file);
            }
            // Left by a process that died before unlinking it.
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e.into()),
        }
    }
}

/// Allocates the whole empty file. A sparse file would turn a full disk into
/// a SIGBUS on a later store instead of an error here.
fn reserve(file: &mut File, bytes: usize) -> Result<()> {
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::AsRawFd;
        let len = bytes.try_into()?;
        loop {
            // SAFETY: the descriptor is open for the duration of the call,
            // which accesses no memory of this process.
            if unsafe { libc::fallocate(file.as_raw_fd(), 0, 0, len) } == 0 {
                return Ok(());
            }
            let e = std::io::Error::last_os_error();
            match e.raw_os_error() {
                Some(libc::EINTR) => {}
                Some(libc::EOPNOTSUPP | libc::ENOSYS) => break,
                _ => return Err(e.into()),
            }
        }
    }
    write_zeros(file, bytes)
}

/// Give back the space of a part that is not needed any more. This is only an
/// optimization, so a refusal is harmless.
pub(super) fn release(file: &File, start: u64, end: u64) {
    #[cfg(target_os = "linux")]
    if let (Ok(start), Ok(len)) = (start.try_into(), (end - start).try_into()) {
        use std::os::fd::AsRawFd;
        let mode = libc::FALLOC_FL_PUNCH_HOLE | libc::FALLOC_FL_KEEP_SIZE;
        // SAFETY: the descriptor is open for the duration of the call, which
        // accesses no memory of this process.
        unsafe { libc::fallocate(file.as_raw_fd(), mode, start, len) };
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (file, start, end);
}

fn write_zeros(file: &mut File, mut bytes: usize) -> Result<()> {
    let zeros = vec![0; bytes.min(1 << 20)];
    while bytes > 0 {
        let n = bytes.min(zeros.len());
        file.write_all(&zeros[..n])?;
        bytes -= n;
    }
    // Some filesystems only report a full disk once the data is allocated.
    file.sync_data()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_hash::FxHashMap;

    fn check(index: &Index, map: &FxHashMap<u64, u64>) {
        for (&hash, &pos) in map {
            assert_eq!(index.get(hash), Some(pos));
        }
        assert_eq!(index.shards.iter().map(|t| t.len).sum::<usize>(), map.len());
    }

    #[test]
    fn matches_a_map_across_growth_and_spill() -> Result<()> {
        let mut index = Index::with_file_bits(&std::env::temp_dir(), INITIAL_BITS + 2)?;
        let mut map = FxHashMap::default();
        let mut random = 1u64;
        for i in 1..=200_000u64 {
            // Runs of consecutive hashes as made by collision probes, high
            // bits only, and scattered values.
            random = mix(random.wrapping_add(0x9e3779b97f4a7c15));
            let hash = match i % 3 {
                0 => i / 3,
                1 => i << 40,
                _ => random,
            };
            assert_eq!(index.get(hash), map.get(&hash).copied());
            index.insert(hash, i)?;
            map.insert(hash, i);
            if i == 20_000 {
                assert_eq!(index.file_backed(), 0);
                check(&index, &map);
            }
        }
        assert_eq!(index.file_backed(), 1 << SHARD_BITS);
        check(&index, &map);
        for hash in [0, u64::MAX, 12_345_678] {
            assert_eq!(index.get(hash), map.get(&hash).copied());
            index.insert(hash, u64::MAX)?;
            assert_eq!(index.get(hash), Some(u64::MAX));
        }
        assert!(index.insert(7, 0).is_err());
        Ok(())
    }

    #[test]
    fn clustered_keys_wrap_and_survive_growth() -> Result<()> {
        // All keys start at the last slot of the table at every size.
        let mut table = Table::new(INITIAL_BITS, None)?;
        let keys: Vec<u64> = (0..150).map(|i| (u64::MAX >> SHARD_BITS) - i).collect();
        for (i, &key) in keys.iter().enumerate() {
            let at = table.find(key);
            assert_eq!(at, (table.capacity() - 1 + i) % table.capacity());
            table.set(at, key, i as u64 + 1);
            table.len += 1;
        }
        let table = table.grown(INITIAL_BITS + 1, Some(&std::env::temp_dir()))?;
        for (i, &key) in keys.iter().enumerate() {
            assert_eq!(table.slot(table.find(key)), (key, i as u64 + 1));
        }
        assert_eq!(table.slot(table.find(keys[149] - 1)).1, 0);
        Ok(())
    }

    #[test]
    fn failed_growth_is_an_error_and_keeps_the_entries() -> Result<()> {
        let missing = std::env::temp_dir().join("vlean-index-missing/directory");
        let mut index = Index::with_file_bits(&missing, INITIAL_BITS + 1)?;
        let mut map = FxHashMap::default();
        let failed = (1..=100_000).find(|&i| {
            let failed = index.insert(i, i).is_err();
            if !failed {
                map.insert(i, i);
            }
            failed
        });
        assert_eq!(index.get(failed.expect("growth must fail")), None);
        check(&index, &map);
        Ok(())
    }

    #[test]
    fn reserved_files_are_zeroed_and_allocated() -> Result<()> {
        use std::os::unix::fs::MetadataExt;
        let bytes = (1 << 20) + 4096;
        for reserve in [reserve, write_zeros] {
            let mut file = unnamed_file(&std::env::temp_dir())?;
            reserve(&mut file, bytes)?;
            let meta = file.metadata()?;
            assert_eq!((meta.len(), meta.nlink()), (bytes as u64, 0));
            // SAFETY: the file is unnamed and private to this test.
            let map = unsafe { MmapMut::map_mut(&file)? };
            assert!(map.iter().all(|&b| b == 0));
        }
        Ok(())
    }
}
