//! Plan a recorded export for the GPU prover, and publish its final proof.
use eyre::{eyre, Result, WrapErr};
use std::{
    collections::BTreeMap,
    ffi::OsString,
    path::{Path, PathBuf},
    process::ExitCode,
};
use vlean_gpu_plan::{plan, prepare, publish, Budget, STACK};

const USAGE: &str = "usage:
  vlean-gpu-plan prepare EXPORT.ndjson FROM.vlean DIR [BASE.vlean]...
  vlean-gpu-plan plan --registry G.vreg --export E.ndjson --output DIR [--device-mib N] [--host-mib N]
  vlean-gpu-plan publish --plan DIR --export E.ndjson --output OUT.vlean

prepare  write to a new directory what proves the rest of the export on top of FROM: the export, the
         whole initial tree and the units to record. The BASE files hold the layers below FROM
plan     cut the registry into the largest batches that fit the budgets and write a new directory
         (defaults: --device-mib 29696, --host-mib 57344)
publish  verify the final proof in DIR and write the publication";

struct Flags(BTreeMap<String, OsString>);

impl Flags {
    fn parse(args: impl Iterator<Item = OsString>, known: &[&str]) -> Option<Self> {
        let mut flags = BTreeMap::new();
        let mut args = args;
        while let Some(flag) = args.next() {
            let name = flag.to_str()?.strip_prefix("--")?.to_owned();
            if !known.contains(&name.as_str()) || flags.insert(name, args.next()?).is_some() {
                return None;
            }
        }
        Some(Self(flags))
    }
    fn path(&self, name: &str) -> Option<&Path> {
        self.0.get(name).map(Path::new)
    }
    fn mib(&self, name: &str, default: u64) -> Option<u64> {
        self.0
            .get(name)
            .map_or(Some(default), |value| value.to_str()?.parse().ok())
    }
}

type Command = Box<dyn FnOnce() -> Result<()> + Send>;

fn parse(mut args: impl Iterator<Item = OsString>) -> Option<Command> {
    match args.next()?.to_str()? {
        "prepare" => {
            let [export, initial, dir] = [args.next()?, args.next()?, args.next()?];
            let bases: Vec<_> = args.map(PathBuf::from).collect();
            Some(Box::new(move || {
                prepare(export.as_ref(), initial.as_ref(), &bases, dir.as_ref())
            }))
        }
        "plan" => {
            let known = ["registry", "export", "output", "device-mib", "host-mib"];
            let flags = Flags::parse(args, &known)?;
            let budget = Budget {
                device_mib: flags.mib("device-mib", 29_696)?,
                host_mib: flags.mib("host-mib", 57_344)?,
            };
            let [registry, export, output] =
                ["registry", "export", "output"].map(|name| flags.path(name).map(Path::to_owned));
            let (registry, export, output) = (registry?, export?, output?);
            Some(Box::new(move || {
                plan(&registry, &export, &output, budget).map(drop)
            }))
        }
        "publish" => {
            let flags = Flags::parse(args, &["plan", "export", "output"])?;
            let [dir, export, output] =
                ["plan", "export", "output"].map(|name| flags.path(name).map(Path::to_owned));
            let (dir, export, output) = (dir?, export?, output?);
            Some(Box::new(move || publish(&dir, &export, &output)))
        }
        _ => None,
    }
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1).peekable();
    if args
        .peek()
        .is_some_and(|arg| arg == "--help" || arg == "-h")
    {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    let Some(command) = parse(args) else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let result = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(command)
        .wrap_err("start the planner thread")
        .and_then(|thread| {
            thread
                .join()
                .unwrap_or_else(|_| Err(eyre!("the planner panicked")))
        });
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error:#}");
            ExitCode::FAILURE
        }
    }
}
