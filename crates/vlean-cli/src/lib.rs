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
        .spawn()
        .wrap_err("start lake env leanexport")
        .wrap_err(StartupError)?;
    let export = Export::read(BufReader::new(child.stdout.take().unwrap()));
    let status = child.wait()?;
    if let Ok(data) = &export {
        for name in names {
            ensure!(
                data.contains_declaration(name),
                "declaration {:?} is missing from the export of module {:?}",
                name.spelling(),
                module.spelling()
            );
        }
    }
    if status.success() {
        return export;
    }
    eyre::bail!(
        "leanexport failed ({status}) for {:?}",
        names.iter().map(ExportName::spelling).collect::<Vec<_>>()
    )
}

pub mod comparator;
