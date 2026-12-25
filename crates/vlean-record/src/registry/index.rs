//! The exact index of the recording threads, and the scratch files that it
//! shares with the interner. Scratch files have no names, so they disappear
//! when the writer exits.
use eyre::{eyre, Result};
use memmap2::MmapMut;
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

mod exact;
mod slots;
pub(super) use exact::{Exact, ExactWorker};

/// The SplitMix64 finalizer. It is a bijection, so distinct hashes keep
/// distinct keys, and its high bits depend on all bits of the hash.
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
