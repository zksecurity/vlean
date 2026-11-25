//! Lake integration shared by commands that interpret a project module.
use eyre::{ensure, Result, WrapErr};
use std::{
    io::{stderr, BufReader},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
use vlean_verify::{Export, ExportName};

#[derive(Debug)]
pub struct StartupError;
impl std::fmt::Display for StartupError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("could not start")
    }
}
impl std::error::Error for StartupError {}

/// Build one module and read the closure of all requested declarations in a single export.
pub fn export_module(project: &Path, module: &ExportName, names: &[ExportName]) -> Result<Export> {
    ensure!(!names.is_empty(), "no names requested");
    if !project.join("lake-manifest.json").is_file() {
        return Err(eyre::eyre!(
            "missing {:?}; build the project once",
            project.join("lake-manifest.json")
        ))
        .wrap_err(StartupError);
    }
    let lake = || {
        let mut cmd = Command::new("lake");
        cmd.current_dir(project).stderr(Stdio::inherit());
        cmd
    };
    let prefix = lake()
        .args(["env", "lean", "--print-prefix"])
        .output()
        .map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                eyre::eyre!("lake was not found on PATH")
            } else {
                eyre::eyre!("start lake env: {e}")
            }
        })
        .wrap_err(StartupError)?;
    if !prefix.status.success() {
        return Err(eyre::eyre!(
            "lake env could not locate project toolchain in {project:?}"
        ))
        .wrap_err(StartupError);
    }
    let toolchain = PathBuf::from(
        std::str::from_utf8(&prefix.stdout)
            .wrap_err(StartupError)?
            .trim_end(),
    );
    let exporter = toolchain.join("bin/leanexport");
    eprintln!("Lean toolchain {toolchain:?}, exporter {exporter:?}");
    // Check the selected executable before starting Lake, which otherwise reports
    // a missing bundled tool in exactly the same way as a failed export.
    use std::os::unix::fs::PermissionsExt;
    let meta = exporter
        .metadata()
        .wrap_err_with(|| format!("locate {}", exporter.display()))
        .wrap_err(StartupError)?;
    if !meta.is_file() || meta.permissions().mode() & 0o111 == 0 {
        return Err(eyre::eyre!("{} is not executable", exporter.display())).wrap_err(StartupError);
    }
    let build = lake()
        .arg("build")
        .arg(format!("+{}", module.spelling()))
        .stdout(stderr())
        .status()
        .wrap_err("start lake build")
        .wrap_err(StartupError)?;
    ensure!(build.success(), "lake build failed ({build})");

    let mut child = lake()
        .arg("env")
        .arg(exporter)
        .arg(module.spelling())
        .arg("--")
        .args(names.iter().map(ExportName::spelling))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .wrap_err("start lake env leanexport")
        .wrap_err(StartupError)?;
    let stdout = child.stdout.take().unwrap();
    let (export, output) = std::thread::scope(|scope| -> Result<_> {
        let parse = scope.spawn(move || {
            let mut reader = BufReader::new(stdout);
            let parsed = Export::read(&mut reader);
            // Let the exporter finish normally even if parsing stopped at an invalid row.
            if parsed.is_err() {
                std::io::copy(&mut reader, &mut std::io::sink())?;
            }
            parsed
        });
        let output = child.wait_with_output()?;
        Ok((
            parse
                .join()
                .map_err(|_| eyre::eyre!("export parser failed"))?,
            output,
        ))
    })?;
    let status = output.status;
    if !status.success() || export.is_err() {
        std::io::Write::write_all(&mut stderr(), &output.stderr)?;
    }
    ensure!(
        status.success(),
        "leanexport failed ({status}) for {:?}",
        names.iter().map(ExportName::spelling).collect::<Vec<_>>()
    );
    let data = export.wrap_err_with(|| format!("read export of module {:?}", module.input()))?;
    for name in names {
        ensure!(
            data.contains_declaration(name),
            "declaration {:?} is missing from the export of module {:?}",
            name.input(),
            module.input()
        );
    }
    std::io::Write::write_all(&mut stderr(), &output.stderr)?;
    Ok(data)
}

pub mod comparator;
