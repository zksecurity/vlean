use std::{
    fs, io,
    path::{Path, PathBuf},
};

/// Each test removes its directory after all checks pass. Failed runs remain inspectable.
pub fn scratch() -> io::Result<PathBuf> {
    let parent = Path::new(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(parent)?;
    for sequence in 0.. {
        let dir = parent.join(format!("vlean-{}-{sequence}", std::process::id()));
        match fs::create_dir(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    unreachable!()
}
