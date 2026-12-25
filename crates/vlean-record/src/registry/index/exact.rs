//! Exact keys with one value each, shared by all recording threads.
//!
//! Keys are split over partitions by hash, each with its own lock. A partition
//! appends keys to a tail in RAM. A full tail becomes a block of an unnamed
//! file, written once and then read through a mapping. The kernel keeps the
//! blocks that are in use and can drop the others without a write. Reading a
//! block can wait for the disk, so it happens outside the lock.
use super::{
    parse,
    slots::{Memory, Slots},
    varint,
};
use eyre::{ensure, eyre, Result, WrapErr};
use memmap2::{MmapOptions, MmapRaw};
use rustc_hash::FxHasher;
use std::{
    fs::File,
    hash::Hasher,
    os::unix::fs::FileExt,
    path::Path,
    sync::{Mutex, MutexGuard},
};

const PARTITION_BITS: u32 = 12;
const PARTITIONS: usize = 1 << PARTITION_BITS;
const BLOCK: usize = 1 << 16;
/// The file is mapped in parts of this size, which is also the most that one
/// partition can address.
const EXTENT: u64 = 1 << 32;
/// The integers around a key take at most ten bytes each.
const FRAME: usize = 20;

pub struct Exact {
    partitions: Vec<Mutex<Partition>>,
    memory: Memory,
    spill: Spill,
}

/// Sizes in bytes, except `keys`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Usage {
    pub keys: u64,
    /// Slots in RAM and in files.
    pub slots: u64,
    pub slots_in_ram: u64,
    /// Keys not written to the file yet, always in RAM.
    pub tails: u64,
    /// Written keys, in the page cache as far as it has room.
    pub spilled: u64,
}

impl Exact {
    /// Files are unnamed files in `dir`. Slots take up to `ram` bytes of RAM
    /// before new tables are mapped from files too. Beyond that budget are the
    /// tails, 256 MiB plus any keys longer than a block, and 2 MiB per worker.
    pub fn new(dir: &Path, ram: u64) -> Result<Self> {
        Ok(Self {
            partitions: (0..PARTITIONS)
                .map(|i| {
                    Mutex::new(Partition {
                        slots: Slots::new(i, PARTITIONS),
                        blocks: Vec::new(),
                        tail: Vec::new(),
                    })
                })
                .collect(),
            memory: Memory::new(dir, ram),
            spill: Spill::new(dir)?,
        })
    }

    pub fn worker(&self) -> ExactWorker<'_> {
        ExactWorker {
            exact: self,
            recent: Vec::new(),
        }
    }

    /// Partitions are read one after another, so with active workers the sum
    /// is approximate.
    pub fn usage(&self) -> Result<Usage> {
        let mut usage = Usage {
            slots_in_ram: self.memory.used(),
            ..Usage::default()
        };
        for partition in &self.partitions {
            let partition = lock(partition)?;
            usage.keys += partition.slots.len() as u64;
            usage.slots += partition.slots.bytes();
            usage.tails += partition.tail.capacity() as u64;
            usage.spilled += (partition.blocks.len() * BLOCK) as u64;
        }
        Ok(usage)
    }

    fn intern(
        &self,
        hash: u64,
        key: &[u8],
        new: impl FnOnce() -> Result<u64>,
    ) -> Result<(u64, bool)> {
        let partition = &self.partitions[(hash >> (64 - PARTITION_BITS)) as usize];
        let hash = hash as u32;
        // Written frames with this hash and another key. An offset keeps its
        // meaning, so they stay excluded after the lock was released.
        let mut others = Vec::new();
        loop {
            let mut guard = lock(partition)?;
            let (at, block) = match guard.find(hash, key, &others)? {
                Found::Value(value) => return Ok((value, false)),
                Found::Written(at, block) => (at, block),
                Found::Nothing => {
                    let value = guard.insert(hash, key, new, &self.memory, &self.spill)?;
                    return Ok((value, true));
                }
            };
            drop(guard);
            // SAFETY: see `Block`. `self` keeps the `Spill`.
            let bytes = unsafe { std::slice::from_raw_parts(block.start, block.len) };
            if let Some(value) = value(&bytes[at as usize % BLOCK..], key)? {
                return Ok((value, false));
            }
            others.push(at);
        }
    }
}

fn lock<T>(mutex: &Mutex<T>) -> Result<MutexGuard<'_, T>> {
    mutex
        .lock()
        .map_err(|_| eyre!("another registry worker panicked"))
}

/// Copies of short keys that this thread used recently. They avoid the lock
/// and the block for the most frequent keys.
#[derive(Clone)]
struct Recent {
    value: u64,
    /// Zero if there is no key.
    len: u8,
    key: [u8; 55],
}

/// One thread's access to the keys.
pub struct ExactWorker<'a> {
    exact: &'a Exact,
    /// Empty until the first key.
    recent: Vec<Recent>,
}

impl ExactWorker<'_> {
    /// The value of a key, and whether it is new. For a new key this calls
    /// `new` once, under a lock, so it must not use the map. If threads race
    /// for a key, only one of them calls it. An error from it adds nothing.
    pub fn intern(&mut self, key: &[u8], new: impl FnOnce() -> Result<u64>) -> Result<(u64, bool)> {
        let mut h = FxHasher::default();
        h.write(key);
        self.intern_hashed(super::mix(h.finish()), key, new)
    }

    /// The same under a given hash, which tests use to force collisions.
    pub(super) fn intern_hashed(
        &mut self,
        hash: u64,
        key: &[u8],
        new: impl FnOnce() -> Result<u64>,
    ) -> Result<(u64, bool)> {
        const RECENT: usize = 1 << 15;
        ensure!(!key.is_empty(), "empty registry key");
        if self.recent.is_empty() {
            let empty = Recent {
                value: 0,
                len: 0,
                key: [0; 55],
            };
            self.recent.resize(RECENT, empty);
        }
        let recent = &mut self.recent[hash as usize % RECENT];
        if recent.key[..recent.len as usize] == *key {
            return Ok((recent.value, false));
        }
        let found = self.exact.intern(hash, key, new)?;
        if let Some(copy) = recent.key.get_mut(..key.len()) {
            copy.copy_from_slice(key);
            recent.len = key.len() as u8;
            recent.value = found.0;
        }
        Ok(found)
    }
}

/// Offsets count from the first block through the tail.
struct Partition {
    slots: Slots,
    blocks: Vec<Block>,
    tail: Vec<u8>,
}

/// From the start of a block to the end of the write that it was part of.
#[derive(Clone, Copy)]
struct Block {
    start: *const u8,
    len: usize,
}

// SAFETY: a block points to written bytes of a mapping that are never written
// again. The mapping stays in place until the `Spill` is dropped, wherever that
// is moved.
unsafe impl Send for Block {}
unsafe impl Sync for Block {}

enum Found {
    Value(u64),
    /// A frame with the same hash at this offset, to compare without the lock.
    Written(u32, Block),
    Nothing,
}

/// The value of a frame if it has exactly this key. A frame is the length of
/// the key, the key and the value.
fn value(mut frame: &[u8], key: &[u8]) -> Result<Option<u64>> {
    if parse(&mut frame)? != key.len() as u64 {
        return Ok(None);
    }
    frame
        .strip_prefix(key)
        .map(|mut rest| parse(&mut rest))
        .transpose()
}

impl Partition {
    /// Compares frames of the tail, but leaves written ones to the caller.
    /// `Nothing` means that all frames with this hash have other keys.
    fn find(&self, hash: u32, key: &[u8], others: &[u32]) -> Result<Found> {
        let written = self.blocks.len() * BLOCK;
        let mut found = Ok(Found::Nothing);
        self.slots.find(hash, |at| {
            let offset = at as usize;
            if offset < written {
                if others.contains(&at) {
                    return false;
                }
                found = Ok(Found::Written(at, self.blocks[offset / BLOCK]));
                return true;
            }
            match value(&self.tail[offset - written..], key) {
                Ok(None) => false,
                Ok(Some(value)) => {
                    found = Ok(Found::Value(value));
                    true
                }
                Err(e) => {
                    found = Err(e);
                    true
                }
            }
        });
        found
    }

    /// Add a key that is not present. All that can fail comes before `new`.
    fn insert(
        &mut self,
        hash: u32,
        key: &[u8],
        new: impl FnOnce() -> Result<u64>,
        memory: &Memory,
        spill: &Spill,
    ) -> Result<u64> {
        self.slots.reserve(memory)?;
        // A key longer than a block has a write of its own.
        if !self.tail.is_empty() && self.tail.len() + key.len() + FRAME > BLOCK {
            self.flush(spill)?;
        }
        let at = (self.blocks.len() * BLOCK + self.tail.len()) as u64;
        ensure!(
            at + ((key.len() + FRAME) as u64) < EXTENT - BLOCK as u64,
            "registry index partition is full"
        );
        let value = new()?;
        varint(&mut self.tail, key.len() as u64);
        self.tail.extend_from_slice(key);
        varint(&mut self.tail, value);
        self.slots.insert(hash, at as u32);
        Ok(value)
    }

    /// Move the tail to the file, padded to whole blocks. It stays valid if
    /// this fails.
    fn flush(&mut self, spill: &Spill) -> Result<()> {
        self.tail.resize(self.tail.len().next_multiple_of(BLOCK), 0);
        let start = spill.write(&self.tail)?;
        for at in (0..self.tail.len()).step_by(BLOCK) {
            self.blocks.push(Block {
                start: start.wrapping_add(at),
                len: self.tail.len() - at,
            });
        }
        self.tail.clear();
        self.tail.shrink_to(BLOCK);
        Ok(())
    }
}

/// An append-only file and its mappings.
struct Spill {
    file: File,
    space: Mutex<Space>,
}

#[derive(Default)]
struct Space {
    /// The first free offset.
    end: u64,
    extents: Vec<MmapRaw>,
}

impl Spill {
    fn new(dir: &Path) -> Result<Self> {
        Ok(Self {
            file: super::unnamed_file(dir)?,
            space: Mutex::default(),
        })
    }

    /// Write bytes to a new place and return where they are mapped. Other
    /// threads can write at the same time.
    fn write(&self, bytes: &[u8]) -> Result<*const u8> {
        let (at, start) = self.allocate(bytes.len() as u64)?;
        // Unlike a store to a mapping, this reports a full disk as an error.
        self.file
            .write_all_at(bytes, at)
            .wrap_err("cannot write the registry index")?;
        Ok(start)
    }

    /// A range within one extent. A rest that is too short stays a hole.
    fn allocate(&self, len: u64) -> Result<(u64, *const u8)> {
        ensure!(len <= EXTENT, "registry key is too long");
        let mut space = lock(&self.space)?;
        let mut at = space.end;
        if at % EXTENT + len > EXTENT {
            at = at.next_multiple_of(EXTENT);
        }
        let extent = (at / EXTENT) as usize;
        if extent == space.extents.len() {
            // The file is sparse, so this takes no space on disk.
            let start = extent as u64 * EXTENT;
            self.file.set_len(start + EXTENT)?;
            let map = MmapOptions::new()
                .offset(start)
                .len(EXTENT as usize)
                .map_raw_read_only(&self.file)
                .wrap_err("cannot map the registry index")?;
            space.extents.push(map);
        }
        space.end = at + len;
        let start = space.extents[extent].as_ptr();
        Ok((at, start.wrapping_add((at % EXTENT) as usize)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        sync::atomic::{AtomicU64, Ordering},
        thread,
    };

    fn exact(ram: u64) -> Result<Exact> {
        Exact::new(&std::env::temp_dir(), ram)
    }

    #[test]
    fn equal_hashes_compare_whole_keys_in_tails_and_blocks() -> Result<()> {
        let all = exact(u64::MAX)?;
        let key = |i: u32| {
            // Common prefixes, and lengths on both sides of a block.
            let mut key = vec![7; [0, 5, 300, 20_000, BLOCK - 1, BLOCK * 2 + 9][i as usize % 6]];
            key.extend(i.to_le_bytes());
            key
        };
        let id = |i: u32| u64::MAX - u64::from(i);
        for i in 0..120 {
            assert_eq!(
                all.worker().intern_hashed(9, &key(i), || Ok(id(i)))?,
                (id(i), true)
            );
            // A new worker has no recent keys.
            let mut worker = all.worker();
            for _ in 0..2 {
                for j in 0..=i {
                    let found = worker.intern_hashed(9, &key(j), || panic!("not new"))?;
                    assert_eq!(found, (id(j), false));
                }
            }
        }
        let usage = all.usage()?;
        assert_eq!(usage.keys, 120);
        assert!(usage.spilled > 100 * BLOCK as u64);
        // A prefix of a key and a key under another hash are different.
        let mut worker = all.worker();
        assert!(worker.intern_hashed(9, &key(1)[..8], || Ok(1))?.1);
        assert!(worker.intern_hashed(8, &key(2), || Ok(1))?.1);
        assert!(worker.intern(&[], || Ok(1)).is_err());
        Ok(())
    }

    #[test]
    fn racing_threads_agree_on_one_value() -> Result<()> {
        const THREADS: u64 = 8;
        const KEYS: u64 = 400_000;
        const RAM: u64 = 4 << 20;
        let key = |i: u64| [&i.to_le_bytes()[..], &[1; 400][..i as usize % 400]].concat();
        // Too little for all slots, so both kinds of tables occur.
        let all = exact(RAM)?;
        let next = AtomicU64::new(0);
        let run = |t: u64| -> Result<(Vec<u64>, u64)> {
            let mut worker = all.worker();
            let mut values = vec![0; KEYS as usize];
            let mut new = 0;
            // Neighbours start close together and meet on many keys. Half of
            // the threads go through the keys in another order.
            for n in 0..KEYS {
                let i = (n * [1, 7919][t as usize % 2] + t) % KEYS;
                // Every eighth key shares its whole hash with 31 others. Only
                // 64 partitions are in use, so that they fill many blocks.
                let hash = super::super::mix(if i.is_multiple_of(8) { i / 256 } else { i }) >> 6;
                let make = || Ok(next.fetch_add(1, Ordering::Relaxed));
                let found = worker.intern_hashed(hash, &key(i), make)?;
                values[i as usize] = found.0;
                new += u64::from(found.1);
            }
            Ok((values, new))
        };
        let results = thread::scope(|scope| {
            let workers: Vec<_> = (0..THREADS).map(|t| scope.spawn(move || run(t))).collect();
            workers
                .into_iter()
                .map(|w| w.join().unwrap())
                .collect::<Result<Vec<_>>>()
        })?;
        assert!(results.iter().all(|r| r.0 == results[0].0));
        assert_eq!(results.iter().map(|r| r.1).sum::<u64>(), KEYS);
        // Exactly one call for each key, so the values are a permutation.
        assert_eq!(next.into_inner(), KEYS);
        let mut values = results[0].0.clone();
        values.sort_unstable();
        assert!(values.into_iter().eq(0..KEYS));
        let usage = all.usage()?;
        assert_eq!(usage.keys, KEYS);
        assert!(usage.slots_in_ram <= RAM && usage.slots_in_ram < usage.slots);
        assert!(usage.tails <= 64 * BLOCK as u64 && usage.spilled > 64 << 20);
        Ok(())
    }

    #[test]
    fn a_failed_value_adds_nothing() -> Result<()> {
        let all = exact(u64::MAX)?;
        assert_eq!(all.usage()?, Usage::default());
        let mut worker = all.worker();
        assert!(worker.intern(b"key", || Err(eyre!("no value"))).is_err());
        assert_eq!(all.usage()?.keys, 0);
        assert_eq!(worker.intern(b"key", || Ok(4))?, (4, true));
        assert_eq!(worker.intern(b"key", || Ok(5))?, (4, false));
        let usage = all.usage()?;
        assert_eq!((usage.keys, usage.spilled), (1, 0));
        assert!((4096..8192).contains(&usage.slots));
        assert!(usage.tails < 64);
        Ok(())
    }

    #[test]
    #[ignore = "a measurement, run it alone with --nocapture"]
    fn throughput() -> Result<()> {
        let env = |name, default| std::env::var(name).map_or(default, |v| v.parse().unwrap());
        let (threads, keys) = (env("THREADS", 8u64), env("KEYS", 40_000_000u64));
        let all = exact(u64::MAX)?;
        for pass in ["new", "hit"] {
            let start = std::time::Instant::now();
            thread::scope(|scope| {
                for t in 0..threads {
                    let mut worker = all.worker();
                    scope.spawn(move || {
                        let mut key = [3; 25];
                        for i in (t..keys).step_by(threads as usize) {
                            // Hits come in another order.
                            let i = if pass == "hit" { i * 7919 % keys } else { i };
                            key[..8].copy_from_slice(&i.to_le_bytes());
                            worker.intern(&key, || Ok(i)).unwrap();
                        }
                    });
                }
            });
            let rate = keys as f64 / start.elapsed().as_secs_f64() / 1e6;
            println!("{pass}: {rate:.1} M keys/s, {:?}", all.usage()?);
        }
        Ok(())
    }
}
