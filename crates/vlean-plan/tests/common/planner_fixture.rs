//! Process entry for exercising library-only selection options.
use eyre::{eyre, Result};
use std::{fs, path::PathBuf};
use vlean_plan::{Budget, Manifest, Mode, Selection};

pub fn run() -> Result<()> {
    let mut args = std::env::args_os().skip(2);
    let input = PathBuf::from(args.next().ok_or_else(|| eyre!("missing fixture export"))?);
    let run = PathBuf::from(
        args.next()
            .ok_or_else(|| eyre!("missing fixture directory"))?,
    );
    let mut paths = Vec::new();
    let mut failed = Vec::new();
    let mut report = None;
    let mut base = None;
    let mut mode = Mode::Strict;
    let mut budget = Budget {
        rows: 250_000,
        memory_mib: 10_240,
    };
    let mut selection = Selection::default();
    while let Some(flag) = args.next() {
        let flag = flag
            .to_str()
            .ok_or_else(|| eyre!("invalid fixture option"))?;
        match flag {
            "--strict" => mode = Mode::Strict,
            "--assume" => mode = Mode::Assume,
            _ => {
                let value = args
                    .next()
                    .ok_or_else(|| eyre!("missing value for {flag}"))?;
                let text = || {
                    value
                        .to_str()
                        .ok_or_else(|| eyre!("invalid value for {flag}"))
                };
                match flag {
                    "--coverage" => paths.push(PathBuf::from(value)),
                    "--report" => report = Some(PathBuf::from(value)),
                    "--base" => {
                        base = Some(serde_json::from_reader::<_, Manifest>(fs::File::open(
                            value,
                        )?)?)
                    }
                    "--failed-unit" => failed.push(text()?.to_owned()),
                    "--name" => {
                        selection.names.insert(text()?.to_owned());
                    }
                    "--registry" => selection.registry = Some(PathBuf::from(value)),
                    "--rows" => budget.rows = text()?.parse()?,
                    "--first" => selection.first = Some(text()?.parse()?),
                    "--record-rows" => selection.record_rows = Some(text()?.parse()?),
                    "--prune-rows" => selection.prune_rows = Some(text()?.parse()?),
                    _ => eyre::bail!("unknown fixture option {flag}"),
                }
            }
        }
    }
    let mut coverage = vlean_plan::records(&paths)?;
    for name in failed {
        coverage.fail(&name)?;
    }
    let (plan, stats) = std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || {
            vlean_plan::plan_selected_in(
                &input,
                &run,
                &coverage,
                budget,
                mode,
                base.as_ref(),
                &selection,
            )
        })?
        .join()
        .map_err(|_| eyre!("planner thread failed"))??;
    eprintln!("{}", serde_json::json!({ "stats": stats }));
    let json = serde_json::to_string(&vlean_plan::workflow::report(&plan))?;
    if let Some(path) = report {
        fs::write(path, &json)?;
    }
    println!("{json}");
    Ok(())
}
