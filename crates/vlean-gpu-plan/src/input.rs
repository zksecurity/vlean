//! The export and registry arguments of the planner, the publisher and the streaming worker.
use crate::{planner::switch, Budget};
use eyre::{ensure, Result, WrapErr};
use std::{
    ffi::OsString,
    fs::File,
    io::Take,
    path::{Path, PathBuf},
};
use vlean_dag::export_reader;
use vlean_verify::wire::open_input;

/// Read a plain export, or the one embedded in a complete recording.
pub(crate) fn open_export(path: &Path) -> Result<Take<File>> {
    Ok(export_reader(open_input(path)?)?.0)
}

/// The file to read the export from. Without `export` the registry must embed it. This only looks
/// at the header. The reader of the registry checks the embedded bytes against the graphs.
pub fn resolve_export(registry: &Path, export: Option<PathBuf>) -> Result<PathBuf> {
    if let Some(export) = export {
        return Ok(export);
    }
    let context = || format!("read the export in {}", registry.display());
    let (_, embedded) =
        export_reader(open_input(registry).wrap_err_with(context)?).wrap_err_with(context)?;
    ensure!(embedded, "{} is not a recording", registry.display());
    Ok(registry.to_owned())
}

/// The arguments after `--stream`.
#[derive(Debug, PartialEq)]
pub struct StreamArgs<'a> {
    pub registry: PathBuf,
    export: Option<PathBuf>,
    pub budget: Budget,
    /// What follows the positional arguments.
    pub options: &'a [OsString],
}

impl<'a> StreamArgs<'a> {
    /// `REGISTRY [EXPORT] DEVICE_MIB HOST_MIB`, up to the first option. `None` for another number
    /// of arguments.
    pub fn parse(args: &'a [OsString]) -> Result<Option<Self>> {
        let count = args
            .iter()
            .position(|arg| arg.as_encoded_bytes().starts_with(b"--"))
            .unwrap_or(args.len());
        let (inputs, options) = args.split_at(count);
        let (registry, export, device, host) = match inputs {
            [registry, device, host] => (registry, None, device, host),
            [registry, export, device, host] => (registry, Some(export.into()), device, host),
            _ => return Ok(None),
        };
        let budget = Budget {
            device_mib: device
                .to_string_lossy()
                .parse()
                .wrap_err("invalid device budget")?,
            host_mib: host
                .to_string_lossy()
                .parse()
                .wrap_err("invalid host budget")?,
        };
        budget.validate()?;
        Ok(Some(Self {
            registry: registry.into(),
            export,
            budget,
            options,
        }))
    }

    /// Resolve the export after checking whether `VLEAN_GPU_FOLLOW` requires a separate file.
    pub fn export(&self) -> Result<PathBuf> {
        self.resolve(switch("VLEAN_GPU_FOLLOW")?)
    }

    fn resolve(&self, follow: bool) -> Result<PathBuf> {
        ensure!(
            !follow || self.export.is_some(),
            "VLEAN_GPU_FOLLOW=1 needs a registry without an embedded export, followed by the EXPORT"
        );
        resolve_export(&self.registry, self.export.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(text: &str) -> Vec<OsString> {
        text.split_whitespace().map(Into::into).collect()
    }

    #[test]
    fn stream_arguments_have_one_or_two_inputs() -> Result<()> {
        for options in [
            "",
            "--publish out",
            "--no-certificates --reuse old --publish out",
        ] {
            // A number can also be a file name.
            for (inputs, export) in [
                ("a.vreg", None),
                ("a.vreg a.ndjson", Some("a.ndjson")),
                ("a.vreg 29696", Some("29696")),
            ] {
                let all = args(&format!("{inputs} 29696 46080 {options}"));
                let parsed = StreamArgs::parse(&all)?.unwrap();
                assert_eq!(
                    parsed,
                    StreamArgs {
                        registry: "a.vreg".into(),
                        export: export.map(Into::into),
                        budget: Budget {
                            device_mib: 29_696,
                            host_mib: 46_080
                        },
                        options: &args(options),
                    }
                );
            }
        }
        for bad in [
            "",
            "a.vreg 29696",
            "a.vreg --publish out",
            "a.vreg a.ndjson 29696 46080 1",
        ] {
            assert!(StreamArgs::parse(&args(bad))?.is_none(), "{bad}");
        }
        for (bad, reason) in [
            ("a.vreg a.ndjson 46080", "invalid device budget"),
            ("a.vreg 29696 x", "invalid host budget"),
        ] {
            let error = StreamArgs::parse(&args(bad)).unwrap_err();
            assert_eq!(error.to_string(), reason);
        }
        Ok(())
    }

    #[test]
    fn only_a_separate_export_can_be_followed() -> Result<()> {
        let pair = args("missing.vreg a.ndjson 29696 46080");
        let pair = StreamArgs::parse(&pair)?.unwrap();
        // The recorder may not have created the registry yet.
        for follow in [false, true] {
            assert_eq!(pair.resolve(follow)?, Path::new("a.ndjson"));
        }
        let single = args("missing.vreg 29696 46080");
        let single = StreamArgs::parse(&single)?.unwrap();
        let error = |follow| format!("{:#}", single.resolve(follow).unwrap_err());
        assert!(error(true).contains("VLEAN_GPU_FOLLOW=1"));
        assert!(error(false).contains("missing.vreg"));
        Ok(())
    }
}
