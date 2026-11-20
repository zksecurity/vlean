use eyre::{ensure, eyre, Result};
use std::{
    fs::{self, File},
    io::BufWriter,
    path::{Path, PathBuf},
};
use vlean_plan::{Budget, Manifest, Mode};
fn arg(args: &mut impl Iterator<Item = String>, what: &str) -> Result<String> {
    args.next().ok_or_else(|| eyre!("missing {what}"))
}
fn write(path: &Path, data: &impl serde::Serialize) -> Result<()> {
    let mut f = BufWriter::new(File::create(path)?);
    serde_json::to_writer(&mut f, data)?;
    std::io::Write::flush(&mut f)?;
    Ok(())
}
fn run() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let action = arg(&mut args, "command (plan, run, worker, opening)")?;
    match action.as_str() {
        "plan" => {
            let input = arg(&mut args, "export")?;
            let run = PathBuf::from(arg(&mut args, "run directory")?);
            let mut mode = None;
            let mut rows = None;
            let mut memory = None;
            let mut base = None;
            let mut paths = vec![];
            while let Some(key) = args.next() {
                match key.as_str() {
                    "--strict" => mode = Some(Mode::Strict),
                    "--assume" => mode = Some(Mode::Assume),
                    "--rows" => rows = Some(arg(&mut args, "rows")?.parse()?),
                    "--memory-mib" => memory = Some(arg(&mut args, "memory")?.parse()?),
                    "--base" => {
                        base = Some(serde_json::from_reader::<_, Manifest>(File::open(arg(
                            &mut args,
                            "base manifest",
                        )?)?)?)
                    }
                    "--coverage" => paths.push(PathBuf::from(arg(&mut args, "coverage records")?)),
                    _ => eyre::bail!("unknown argument {key}"),
                }
            }
            ensure!(!paths.is_empty(), "missing coverage records");
            let budget = Budget {
                rows: rows.ok_or_else(|| eyre!("missing --rows"))?,
                memory_mib: memory.ok_or_else(|| eyre!("missing --memory-mib"))?,
            };
            let plan = vlean_plan::plan(
                Path::new(&input),
                &vlean_plan::records(&paths)?,
                budget,
                mode.ok_or_else(|| eyre!("select --strict or --assume"))?,
                base.as_ref(),
            )?;
            fs::create_dir_all(&run)?;
            write(&run.join("manifest.json"), &plan.manifest)?;
            write(&run.join("plan.json"), &plan)?;
            println!("{}", plan.statistics()?);
        }
        "run" | "worker" => {
            let input = PathBuf::from(arg(&mut args, "export")?);
            let run = PathBuf::from(arg(&mut args, "run directory")?);
            if action == "run" {
                vlean_plan::pipeline::execute(&input, &run)?
            } else {
                let stage = arg(&mut args, "stage")?;
                let i = arg(&mut args, "index")?.parse()?;
                vlean_plan::pipeline::timed_worker(&input, &run, &stage, i)?
            }
        }
        "opening" => {
            let m: Manifest = serde_json::from_reader(File::open(arg(&mut args, "manifest")?)?)?;
            let batch: usize = arg(&mut args, "batch")?.parse()?;
            let index: usize = arg(&mut args, "entry")?.parse()?;
            let e = m
                .batches
                .get(batch)
                .and_then(|b| b.get(index))
                .ok_or_else(|| eyre!("entry position"))?;
            let w = vlean_verify::Opening {
                address: e.address,
                axioms: e.axioms.clone(),
                axiom_set: vlean_hash::to_u32s(&vlean_hash::axiom_set(
                    &e.axioms
                        .iter()
                        .copied()
                        .map(vlean_hash::from_u32s)
                        .collect::<Vec<_>>(),
                )?),
                path: m.opening(vlean_hash::to_u32s(&e.core()?))?,
            };
            println!("{}", serde_json::to_string(&w)?);
        }
        _ => eyre::bail!("unknown command {action}"),
    }
    Ok(())
}
fn main() -> Result<()> {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(run)?
        .join()
        .map_err(|_| eyre!("planner thread failed"))?
}
