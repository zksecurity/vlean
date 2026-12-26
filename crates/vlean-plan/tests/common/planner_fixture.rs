//! Process entry for exercising library-only selection options on a fork supervisor.
use eyre::{eyre, Result};
use std::{fs, path::PathBuf};
use vlean_plan::{Budget, Manifest, Mode, Selection, WorkerLimit};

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
    let mut fork_workers = false;
    let mut budget = Budget {
        rows: 250_000,
        memory_mib: 10_240,
    };
    let mut selection = Selection::default();
    let mut ordinary_rows = None;
    while let Some(flag) = args.next() {
        let flag = flag
            .to_str()
            .ok_or_else(|| eyre!("invalid fixture option"))?;
        match flag {
            "--strict" => mode = Mode::Strict,
            "--assume" => mode = Mode::Assume,
            "--fork-workers" => fork_workers = true,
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
                    "--rows" => budget.rows = text()?.parse()?,
                    "--ordinary-rows" => ordinary_rows = Some(text()?.parse()?),
                    "--first" => selection.first = Some(text()?.parse()?),
                    "--record-rows" => selection.record_rows = Some(text()?.parse()?),
                    "--prune-rows" => selection.prune_rows = Some(text()?.parse()?),
                    _ => eyre::bail!("unknown fixture option {flag}"),
                }
            }
        }
    }
    if ordinary_rows.is_some() {
        selection.layout = vlean_plan::LayoutPolicy::new(budget, ordinary_rows, None)?;
    }
    let mut coverage = vlean_plan::records(&paths)?;
    for name in failed {
        coverage.fail(&name)?;
    }
    let limit = WorkerLimit::from_env()?;
    let (plan, timings) =
        if (limit.requested > 1 || fork_workers) && limit.supervisor_stack_is_usable() {
            // This fixture process has started no background threads.
            unsafe {
                vlean_plan::plan_selected_in(
                    &input,
                    &run,
                    &coverage,
                    budget,
                    mode,
                    base.as_ref(),
                    &selection,
                    Some(limit),
                )
            }?
        } else {
            std::thread::Builder::new()
                .stack_size(128 << 20)
                .spawn(move || {
                    // With no worker limit this path does not fork.
                    unsafe {
                        vlean_plan::plan_selected_in(
                            &input,
                            &run,
                            &coverage,
                            budget,
                            mode,
                            base.as_ref(),
                            &selection,
                            None,
                        )
                    }
                })?
                .join()
                .map_err(|_| eyre!("planner thread failed"))??
        };
    timings.report_to_stderr();
    let json = serde_json::to_string(&vlean_plan::workflow::report(&plan))?;
    if let Some(path) = report {
        fs::write(path, &json)?;
    }
    println!("{json}");
    Ok(())
}
