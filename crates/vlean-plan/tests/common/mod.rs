use eyre::Result;
use std::{
    io::{self, Read},
    os::unix::process::CommandExt,
    process::{Child, Command, Output, Stdio},
    time::{Duration, Instant},
};

pub fn planner_output(command: &mut Command, deadline: Duration) -> Result<Output> {
    let child = command
        .process_group(0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    finish_planner(child, deadline)
}

fn finish_planner(mut child: Child, deadline: Duration) -> Result<Output> {
    let mut stdout = child.stdout.take().expect("piped planner stdout");
    let mut stderr = child.stderr.take().expect("piped planner stderr");
    std::thread::scope(|scope| {
        let read = |pipe: &mut dyn Read| -> io::Result<Vec<u8>> {
            let mut bytes = Vec::new();
            pipe.read_to_end(&mut bytes)?;
            Ok(bytes)
        };
        let out = scope.spawn(move || read(&mut stdout));
        let err = scope.spawn(move || read(&mut stderr));
        let start = Instant::now();
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => {
                    // Descendants must not keep capture pipes open if the
                    // planner has exited unexpectedly.
                    unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
                    break Ok(status);
                }
                Ok(None) if start.elapsed() < deadline => {
                    std::thread::sleep(Duration::from_millis(10));
                }
                result => {
                    unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
                    let _ = child.wait();
                    break result.and_then(|_| {
                        Err(io::Error::new(
                            io::ErrorKind::TimedOut,
                            format!(
                                "planner exceeded the {} second test deadline",
                                deadline.as_secs()
                            ),
                        ))
                    });
                }
            }
        };
        let stdout = out.join().expect("planner stdout reader")?;
        let stderr = err.join().expect("planner stderr reader")?;
        let status = status.map_err(|error| {
            eyre::eyre!(
                "planner {}: {error}. Stderr: {}",
                child.id(),
                String::from_utf8_lossy(&stderr)
            )
        })?;
        Ok(Output {
            status,
            stdout,
            stderr,
        })
    })
}

pub fn ordinary_certificates(
    run: &std::path::Path,
    plan: &vlean_plan::Plan,
) -> Result<Vec<(usize, std::path::PathBuf)>> {
    use vlean_hash as h;

    plan.batches
        .iter()
        .enumerate()
        .filter(|(i, _)| !plan.pieces.contains_key(i))
        .map(|(i, b)| {
            let imports = b
                .imports
                .iter()
                .map(|item| h::from_u32s(item.core))
                .collect::<Vec<_>>();
            let exports = b
                .export_payloads
                .iter()
                .map(|&[address, info, axioms]| {
                    h::core(
                        &h::from_u32s(address),
                        &h::from_u32s(info),
                        &h::from_u32s(axioms),
                    )
                })
                .collect::<Vec<_>>();
            let key = h::to_u32s(&h::compress(
                &h::import_fold(&imports)?,
                &h::export_tree(&exports),
            ))
            .map(|x| format!("{x:08x}"))
            .concat();
            Ok((i, run.join("certificates").join(format!("{key}.bin"))))
        })
        .collect()
}
