//! Reuse of kernel proofs from an earlier work directory, sealed or not.
use eyre::{bail, ensure, Result, WrapErr};
use serde_json::json;
use std::{
    fs::{self, File, OpenOptions},
    io::{self, ErrorKind, Read},
    os::unix::fs::OpenOptionsExt,
    path::Path,
};

/// The limit of the worker's proof reader.
const MAX: u64 = 64 << 20;

/// Copy the proof with the file name of `dest` from `previous/kernel`, if there is one.
/// Nothing here checks the proof: the caller must verify `dest` before using it.
/// The caller holds the run lock of the directory of `dest`. An existing `dest` is kept.
pub fn import(previous: &Path, dest: &Path) -> Result<()> {
    import_bounded(previous, dest, MAX)
}

fn import_bounded(previous: &Path, dest: &Path, max: u64) -> Result<()> {
    ensure!(
        previous.is_dir(),
        "previous work directory {previous:?} is not a directory"
    );
    let (Some(parent), Some(name)) = (dest.parent(), dest.file_name()) else {
        bail!("invalid proof path {dest:?}");
    };
    if exists(dest)? {
        return Ok(());
    }
    let dir = previous.join("kernel");
    match dir.symlink_metadata() {
        Ok(meta) => ensure!(meta.is_dir(), "invalid proof directory {dir:?}"),
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e).wrap_err_with(|| format!("inspect {dir:?}")),
    }
    let source = dir.join(name);
    // Check the type on the open file, so that a replaced path cannot change it.
    // O_NONBLOCK keeps a pipe from blocking the open.
    let file = match OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(&source)
    {
        Ok(file) => file,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e).wrap_err_with(|| format!("open previous proof {source:?}")),
    };
    ensure!(
        file.metadata()?.is_file(),
        "expected regular file at {source:?}"
    );

    // publish() uses the same temporary name, so it also removes a leftover of this copy.
    let tmp = dest.with_extension("partial");
    if exists(&tmp)? {
        fs::remove_file(&tmp)?;
    }
    let copied = copy(file, &tmp, max).and_then(|fits| {
        if fits {
            // Unlike a rename, a link never replaces an existing file.
            match fs::hard_link(&tmp, dest) {
                Err(e) if e.kind() != ErrorKind::AlreadyExists => return Err(e),
                _ => {}
            }
        }
        Ok(fits)
    });
    let removed = match fs::remove_file(&tmp) {
        Err(e) if e.kind() != ErrorKind::NotFound => Err(e),
        _ => Ok(()),
    };
    let fits = copied.wrap_err_with(|| format!("import previous proof {source:?}"))?;
    removed?;
    if !fits {
        println!(
            "{}",
            json!({"event": "import_skipped", "source": source, "reason": "oversized proof"})
        );
        return Ok(());
    }
    File::open(parent)?.sync_all()?;
    Ok(())
}

/// Unlike `Path::try_exists`, also true for a dangling symlink.
fn exists(path: &Path) -> io::Result<bool> {
    match path.symlink_metadata() {
        Ok(_) => Ok(true),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}

/// False if the input is longer than `max`, even if it grew after it was opened.
fn copy(input: File, output: &Path, max: u64) -> io::Result<bool> {
    if input.metadata()?.len() > max {
        return Ok(false);
    }
    let mut output = File::create_new(output)?;
    if io::copy(&mut input.take(max + 1), &mut output)? > max {
        return Ok(false);
    }
    output.sync_all()?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{os::unix::fs::symlink, path::PathBuf};

    struct Dirs(PathBuf);
    impl Dirs {
        fn new(name: &str) -> Self {
            let root =
                std::env::temp_dir().join(format!("vlean-reuse-{name}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&root);
            for dir in ["old/kernel", "new/kernel"] {
                fs::create_dir_all(root.join(dir)).unwrap();
            }
            Self(root)
        }
        fn old(&self) -> PathBuf {
            self.0.join("old")
        }
        fn source(&self) -> PathBuf {
            self.0.join("old/kernel/ab.proof")
        }
        fn dest(&self) -> PathBuf {
            self.0.join("new/kernel/ab.proof")
        }
        fn new_files(&self) -> usize {
            fs::read_dir(self.0.join("new/kernel")).unwrap().count()
        }
    }
    impl Drop for Dirs {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn copies_without_sharing_the_source() {
        let d = Dirs::new("copy");
        fs::write(d.source(), b"proof").unwrap();
        // A leftover of an interrupted copy, here a dangling symlink, is not written through.
        symlink(d.0.join("outside"), d.dest().with_extension("partial")).unwrap();
        import(&d.old(), &d.dest()).unwrap();
        assert_eq!(fs::read(d.dest()).unwrap(), b"proof");
        assert_eq!(d.new_files(), 1);
        assert!(!d.0.join("outside").exists());
        fs::write(d.dest(), b"changed").unwrap();
        assert_eq!(fs::read(d.source()).unwrap(), b"proof");
    }

    #[test]
    fn missing_proof_is_ok_but_missing_directory_is_not() {
        let d = Dirs::new("missing");
        import(&d.old(), &d.dest()).unwrap();
        fs::remove_dir(d.0.join("old/kernel")).unwrap();
        import(&d.old(), &d.dest()).unwrap();
        assert!(import(&d.0.join("typo"), &d.dest()).is_err());
        assert_eq!(d.new_files(), 0);
    }

    #[test]
    fn keeps_an_existing_destination() {
        let d = Dirs::new("keep");
        fs::write(d.source(), b"old").unwrap();
        fs::write(d.dest(), b"new").unwrap();
        import(&d.old(), &d.dest()).unwrap();
        assert_eq!(fs::read(d.dest()).unwrap(), b"new");
        fs::remove_file(d.dest()).unwrap();
        symlink(d.0.join("outside"), d.dest()).unwrap();
        import(&d.old(), &d.dest()).unwrap();
        assert!(d.dest().is_symlink() && !d.0.join("outside").exists());
    }

    #[test]
    fn rejects_sources_that_are_not_regular_files() {
        let d = Dirs::new("type");
        fs::write(d.0.join("target"), b"proof").unwrap();
        symlink(d.0.join("target"), d.source()).unwrap();
        assert!(import(&d.old(), &d.dest()).is_err());
        fs::remove_file(d.source()).unwrap();
        fs::create_dir(d.source()).unwrap();
        assert!(import(&d.old(), &d.dest()).is_err());
        fs::remove_dir(d.source()).unwrap();
        let made = std::process::Command::new("mkfifo")
            .arg(d.source())
            .status();
        assert!(made.unwrap().success());
        assert!(import(&d.old(), &d.dest()).is_err());
        // The same for the directory, even when it holds a regular proof.
        fs::remove_file(d.source()).unwrap();
        fs::write(d.source(), b"proof").unwrap();
        fs::rename(d.0.join("old/kernel"), d.0.join("moved")).unwrap();
        symlink(d.0.join("moved"), d.0.join("old/kernel")).unwrap();
        assert!(import(&d.old(), &d.dest()).is_err());
        assert_eq!(d.new_files(), 0);
    }

    #[test]
    fn skips_an_oversized_proof() {
        let d = Dirs::new("size");
        fs::write(d.source(), b"12345").unwrap();
        import_bounded(&d.old(), &d.dest(), 4).unwrap();
        assert_eq!(d.new_files(), 0);
        import_bounded(&d.old(), &d.dest(), 5).unwrap();
        assert_eq!(fs::read(d.dest()).unwrap(), b"12345");
    }
}
