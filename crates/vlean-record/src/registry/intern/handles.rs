//! What is known about each temporary handle: first the earliest place that
//! uses it, and after numbering its final ID.
use super::super::scratch::map_scratch;
use eyre::{ensure, OptionExt, Result, WrapErr};
use memmap2::{MmapMut, MmapRaw};
use std::{
    ops::Range,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicU64, Ordering},
        OnceLock,
    },
};

const CHUNK_BITS: u32 = 20;
const CHUNK: usize = 1 << CHUNK_BITS;
const CHUNKS: usize = 1 << 16;
/// Handles that a thread reserves at a time for one kind of record, so that
/// neighbours in a unit get neighbouring handles.
const BLOCK: u64 = 1 << 8;
/// Set once the slot holds a final ID.
const FINAL: u64 = 1 << 63;

/// One pool for records of all kinds. A slot is zero, or decreases with the
/// position of the earliest use, or is `FINAL` and an ID.
pub struct Handles {
    next: AtomicU64,
    /// Mapped on first use. The first chunk is anonymous and the others are
    /// files, so the kernel can write them back and reclaim their pages.
    chunks: Box<[OnceLock<MmapRaw>]>,
    dir: PathBuf,
}

impl Handles {
    pub fn new(dir: &Path) -> Self {
        Self {
            next: AtomicU64::new(0),
            chunks: (0..CHUNKS).map(|_| OnceLock::new()).collect(),
            dir: dir.to_owned(),
        }
    }

    /// Consecutive unused handles from a thread's reserve.
    pub fn allocate(&self, reserve: &mut Range<u64>, count: u64) -> Result<u64> {
        if reserve.end - reserve.start < count {
            let size = count.max(BLOCK);
            let start = self.next.fetch_add(size, Ordering::Relaxed);
            ensure!(
                start + size <= (CHUNKS * CHUNK) as u64,
                "too many records for one graph"
            );
            *reserve = start..start + size;
        }
        reserve.start += count;
        Ok(reserve.start - count)
    }

    fn slot(&self, handle: u64) -> Result<&AtomicU64> {
        let at = (handle >> CHUNK_BITS) as usize;
        let chunk = self.chunks.get(at).ok_or_eyre("invalid record handle")?;
        let map = match chunk.get() {
            Some(map) => map,
            None => {
                let bytes = CHUNK * size_of::<AtomicU64>();
                let map = match at {
                    0 => MmapMut::map_anon(bytes)?,
                    _ => map_scratch(&self.dir, bytes)
                        .wrap_err("cannot map the numbers of new records")?,
                };
                // Another thread can be first, and then this map is dropped.
                chunk.get_or_init(|| map.into())
            }
        };
        // SAFETY: the map is page-aligned, starts out as zeros and has `CHUNK`
        // slots. It lives as long as `self`, and all accesses are atomic.
        Ok(unsafe {
            &*map
                .as_ptr()
                .cast::<AtomicU64>()
                .add(handle as usize % CHUNK)
        })
    }

    /// Whether this is the earliest use so far. Most uses are not, and leave
    /// the page clean.
    pub fn claim(&self, handle: u64, position: u64) -> Result<bool> {
        let slot = self.slot(handle)?;
        let value = owner(position);
        Ok(
            slot.load(Ordering::Relaxed) < value
                && slot.fetch_max(value, Ordering::Relaxed) < value,
        )
    }

    /// Whether the earliest use is at this position. False once the handle has
    /// an ID.
    pub fn owned(&self, handle: u64, position: u64) -> Result<bool> {
        Ok(self.slot(handle)?.load(Ordering::Relaxed) == owner(position))
    }

    pub fn number(&self, handle: u64, id: u64) -> Result<()> {
        self.slot(handle)?.store(FINAL | id, Ordering::Relaxed);
        Ok(())
    }

    pub fn id(&self, handle: u64) -> Result<u64> {
        let value = self.slot(handle)?.load(Ordering::Relaxed);
        ensure!(value & FINAL != 0, "a record was never numbered");
        Ok(value & !FINAL)
    }
}

/// Positive, below `FINAL`, and larger for earlier positions.
fn owner(position: u64) -> u64 {
    debug_assert!(position < FINAL - 1);
    FINAL - 1 - position
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_earliest_claim_wins_in_every_chunk() -> Result<()> {
        let handles = Handles::new(&std::env::temp_dir());
        let mut reserve = 0..0;
        let first = handles.allocate(&mut reserve, 3)?;
        assert_eq!(handles.allocate(&mut reserve, 1)?, first + 3);
        let large = handles.allocate(&mut reserve, CHUNK as u64 + 5)?;
        assert!(large >= BLOCK);
        for handle in [first, large, large + CHUNK as u64] {
            assert!(handles.claim(handle, 9)?);
            assert!(!handles.claim(handle, 9)?);
            assert!(!handles.claim(handle, 10)?);
            assert!(handles.claim(handle, 0)?);
            assert!(handles.owned(handle, 0)? && !handles.owned(handle, 9)?);
            assert!(handles.id(handle).is_err());
            handles.number(handle, 0)?;
            assert!(!handles.owned(handle, 0)?);
            assert_eq!(handles.id(handle)?, 0);
        }
        assert!(handles.id(1 << 40).is_err());
        Ok(())
    }
}
