use std::{
    fs,
    io::{self, BufRead},
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

/// Send a signal to vlean once `ready` accepts a line on its stderr. Returns the whole stderr.
#[allow(dead_code)]
pub fn interrupt(
    command: &mut Command,
    signal: i32,
    ready: impl Fn(&str) -> bool,
) -> eyre::Result<String> {
    let mut child = command
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()?;
    let (mut log, mut sent) = (String::new(), false);
    for line in io::BufReader::new(child.stderr.take().unwrap()).lines() {
        let line = line?;
        if !sent && ready(&line) {
            let kill = Command::new("kill")
                .args([format!("-{signal}"), child.id().to_string()])
                .status()?;
            eyre::ensure!(kill.success(), "signal vlean");
            sent = true;
        }
        log.push_str(&line);
        log.push('\n');
    }
    let status = child.wait()?;
    eyre::ensure!(
        status.signal() == Some(signal),
        "expected signal {signal}, found {status}: {log}"
    );
    Ok(log)
}

/// The jobs that vlean reported on its stderr. Each has an outcome ("Started", "Finished", "Reused"
/// or "Failed") and a name such as "plan" or "kernel 3".
#[allow(dead_code)]
pub fn jobs(stderr: &str) -> Vec<(&str, &str)> {
    stderr
        .lines()
        .filter_map(|line| {
            let (outcome, rest) = line.split_once(' ')?;
            match outcome {
                "Started" => Some((outcome, rest)),
                "Finished" | "Reused" | "Failed" => Some((outcome, rest.rsplit_once(" in ")?.0)),
                _ => None,
            }
        })
        .collect()
}

/// Each test removes its directory after all checks pass. Failed runs remain inspectable.
pub fn in_scratch(test: impl FnOnce(PathBuf) -> eyre::Result<()>) -> eyre::Result<()> {
    let parent = Path::new(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(parent)?;
    for sequence in 0.. {
        let dir = parent.join(format!("vlean-{}-{sequence}", std::process::id()));
        match fs::create_dir(&dir) {
            Ok(()) => {
                test(dir.clone())?;
                fs::remove_dir_all(&dir)?;
                return Ok(());
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e.into()),
        }
    }
    unreachable!()
}
