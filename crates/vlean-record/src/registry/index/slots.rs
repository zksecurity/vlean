//! An open-addressing table from hashes to 32-bit values, eight bytes a slot.
//! Many values can share a hash, so the caller compares the keys.
//!
//! Slots are ordered by hash up to displacement. The stored hash is enough to
//! grow, which copies sequentially and never reads a key.
use eyre::{ensure, Result, WrapErr};
use memmap2::{MmapMut, MmapOptions};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const SLOT: usize = 8;
/// One page. The first table has at least this capacity and less than twice.
const INITIAL: usize = 512;
/// Tables from this size (4 MiB) ask for huge pages and grow by a quarter, which
/// keeps their load above 0.64. The others double, since faulting in small pages
/// costs more than the space that this can waste.
const LARGE: usize = 1 << 19;

/// A small resident table uses the allocator so that concurrent partitions
/// do not each create, resize and tear down thousands of separate mappings.
enum Storage {
    Small(Vec<u8>),
    Mapped(MmapMut),
}

impl std::ops::Deref for Storage {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Small(bytes) => bytes,
            Self::Mapped(map) => map,
        }
    }
}

impl std::ops::DerefMut for Storage {
    fn deref_mut(&mut self) -> &mut [u8] {
        match self {
            Self::Small(bytes) => bytes,
            Self::Mapped(map) => map,
        }
    }
}

/// Where tables live. Those that do not fit in `ram` bytes together are mapped
/// from unnamed files in `dir`, so the kernel can write them back.
pub struct Memory {
    dir: PathBuf,
    ram: u64,
    used: AtomicU64,
}

impl Memory {
    pub fn new(dir: &Path, ram: u64) -> Self {
        Self {
            dir: dir.to_owned(),
            ram,
            used: AtomicU64::new(0),
        }
    }

    pub fn used(&self) -> u64 {
        self.used.load(Ordering::Relaxed)
    }

    /// A zeroed table, and whether it counts as used.
    fn map(&self, bytes: usize) -> Result<(Storage, bool)> {
        let size = bytes as u64;
        if self.used.fetch_add(size, Ordering::Relaxed) + size <= self.ram {
            if bytes < LARGE * SLOT {
                // Keep allocation fallible. If the allocator cannot serve
                // this size, try the same anonymous mapping as a large table.
                let mut table = Vec::new();
                if table.try_reserve_exact(bytes).is_ok() {
                    table.extend(std::iter::repeat_n(0, bytes));
                    return Ok((Storage::Small(table), true));
                }
            }
            let mut options = MmapOptions::new();
            options.len(bytes);
            if bytes < LARGE * SLOT {
                // One call is cheaper than a fault for each page.
                options.populate();
            }
            match options.map_anon() {
                Ok(map) => {
                    // A refusal is harmless.
                    #[cfg(target_os = "linux")]
                    if bytes >= LARGE * SLOT {
                        let _ = map.advise(memmap2::Advice::HugePage);
                    }
                    return Ok((Storage::Mapped(map), true));
                }
                Err(e) => {
                    self.free(bytes);
                    return Err(e).wrap_err("cannot allocate the registry index");
                }
            }
        }
        self.free(bytes);
        let map = super::map_scratch(&self.dir, bytes).wrap_err_with(|| {
            format!(
                "cannot reserve {bytes} bytes for the registry index in {}",
                self.dir.display()
            )
        })?;
        Ok((Storage::Mapped(map), false))
    }

    fn free(&self, bytes: usize) {
        self.used.fetch_sub(bytes as u64, Ordering::Relaxed);
    }
}

/// Linear probing at a load of at most 4/5. An empty table has no mapping.
pub struct Slots {
    first: usize,
    map: Option<Storage>,
    in_ram: bool,
    len: usize,
}

impl Slots {
    /// Table `i` of `count` that fill at the same rate. Their capacities differ
    /// so that they do not all grow at the same time and block every thread.
    pub fn new(i: usize, count: usize) -> Self {
        Self {
            first: INITIAL + INITIAL * i / count,
            map: None,
            in_ram: false,
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn capacity(&self) -> usize {
        self.map.as_ref().map_or(0, |map| map.len() / SLOT)
    }

    pub fn bytes(&self) -> u64 {
        (self.capacity() * SLOT) as u64
    }

    /// The value with this hash that `is_key` accepts.
    pub fn find(&self, hash: u32, mut is_key: impl FnMut(u32) -> bool) -> Option<u32> {
        let map = self.map.as_ref()?;
        let capacity = self.capacity();
        let mut i = home(hash, capacity);
        loop {
            let slot = read(map, i);
            if slot == 0 {
                return None;
            }
            // Zero marks a free slot, so the value is stored plus one.
            let value = slot as u32 - 1;
            if (slot >> 32) as u32 == hash && is_key(value) {
                return Some(value);
            }
            i = next(i, capacity);
        }
    }

    /// Make room for one more value. The table is unchanged if this fails.
    pub fn reserve(&mut self, memory: &Memory) -> Result<()> {
        let old = self.capacity();
        if (self.len + 1) * 5 <= old * 4 {
            return Ok(());
        }
        let capacity = match old {
            0 => self.first,
            _ if old < LARGE => old * 2,
            _ => old + old / 4,
        };
        ensure!(capacity as u64 <= 1 << 32, "registry index is too large");
        let (mut map, in_ram) = memory.map(capacity * SLOT)?;
        if let Some(old_map) = &self.map {
            for i in 0..old {
                let slot = read(old_map, i);
                if slot != 0 {
                    place(&mut map, slot);
                }
            }
        }
        self.release(memory);
        self.map = Some(map);
        self.in_ram = in_ram;
        Ok(())
    }

    /// Add a value after `reserve`, without looking for an equal one.
    pub fn insert(&mut self, hash: u32, value: u32) {
        assert!((self.len + 1) * 5 <= self.capacity() * 4 && value < u32::MAX);
        let map = self.map.as_mut().expect("reserved above");
        place(map, u64::from(hash) << 32 | u64::from(value + 1));
        self.len += 1;
    }

    fn release(&mut self, memory: &Memory) {
        if let Some(map) = self.map.take() {
            if self.in_ram {
                memory.free(map.len());
            }
        }
    }
}

fn home(hash: u32, capacity: usize) -> usize {
    ((u64::from(hash) * capacity as u64) >> 32) as usize
}

fn next(i: usize, capacity: usize) -> usize {
    if i + 1 == capacity {
        0
    } else {
        i + 1
    }
}

fn read(map: &[u8], i: usize) -> u64 {
    u64::from_ne_bytes(map[i * SLOT..(i + 1) * SLOT].try_into().unwrap())
}

fn place(map: &mut [u8], slot: u64) {
    let capacity = map.len() / SLOT;
    let mut i = home((slot >> 32) as u32, capacity);
    while read(map, i) != 0 {
        i = next(i, capacity);
    }
    map[i * SLOT..(i + 1) * SLOT].copy_from_slice(&slot.to_ne_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resident_tables_and_spills_start_empty_and_share_the_budget() -> Result<()> {
        let bytes = INITIAL * SLOT;
        let memory = Memory::new(&std::env::temp_dir(), bytes as u64);
        let mut a = Slots::new(0, 1);
        let mut b = Slots::new(0, 1);
        a.reserve(&memory)?;
        assert!(matches!(a.map, Some(Storage::Small(_))));
        assert_eq!(memory.used(), bytes as u64);
        a.insert(77, 123);

        // A live table holds the entire budget. Another must use the file.
        b.reserve(&memory)?;
        assert!(matches!(b.map, Some(Storage::Mapped(_))));
        assert!(!b.in_ram);
        assert!(b.map.as_ref().unwrap().iter().all(|&byte| byte == 0));
        b.release(&memory);
        assert_eq!(memory.used(), bytes as u64);

        // A replacement may reuse a dirty buffer after a table is freed.
        a.release(&memory);
        assert_eq!(memory.used(), 0);
        b.reserve(&memory)?;
        assert!(matches!(b.map, Some(Storage::Small(_))));
        assert!(b.map.as_ref().unwrap().iter().all(|&byte| byte == 0));
        Ok(())
    }

    #[test]
    fn equal_and_wrapping_hashes_survive_growth_and_spill() -> Result<()> {
        // The budget holds the first tables only.
        let memory = Memory::new(&std::env::temp_dir(), 20 << 10);
        let mut slots = Slots::new(0, 1);
        let hash = |i: u32| match i % 4 {
            0 => u32::MAX,
            1 => u32::MAX - i,
            2 => 0,
            _ => i.wrapping_mul(0x9e37_79b9),
        };
        for i in 0..3000 {
            assert_eq!(slots.find(hash(i), |v| v == i), None);
            slots.reserve(&memory)?;
            slots.insert(hash(i), i);
        }
        assert!(!slots.in_ram && memory.used() == 0);
        for i in 0..3000 {
            assert_eq!(slots.find(hash(i), |v| v == i), Some(i));
            let mut candidates = 0;
            slots.find(hash(i), |v| {
                assert_eq!(hash(v), hash(i));
                candidates += 1;
                false
            });
            assert!(candidates > 0);
        }
        Ok(())
    }

    #[test]
    fn large_tables_grow_by_a_quarter() -> Result<()> {
        let memory = Memory::new(&std::env::temp_dir(), u64::MAX);
        let mut slots = Slots::new(0, 1);
        let hash = |i: u32| i.wrapping_mul(0x9e37_79b9);
        for i in 0..1_000_000 {
            slots.reserve(&memory)?;
            slots.insert(hash(i), i);
            assert!(i < 450_000 || slots.len() * 100 >= slots.capacity() * 63);
        }
        assert_eq!(memory.used(), slots.bytes());
        assert!(matches!(slots.map, Some(Storage::Mapped(_))));
        assert!(slots.in_ram);
        for i in 0..1_000_000 {
            assert_eq!(slots.find(hash(i), |v| v == i), Some(i));
        }
        Ok(())
    }

    #[test]
    fn failed_growth_keeps_the_values() -> Result<()> {
        let missing = std::env::temp_dir().join("vlean-index-missing/directory");
        let memory = Memory::new(&missing, 4096);
        let mut slots = Slots::new(0, 1);
        let mut count = 0;
        while slots.reserve(&memory).is_ok() {
            slots.insert(count, count);
            count += 1;
        }
        assert_eq!((count, memory.used()), (409, 4096));
        assert!((0..count).all(|i| slots.find(i, |v| v == i) == Some(i)));
        Ok(())
    }
}
