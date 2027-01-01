//! The vlean command-line interface.
mod rearrange;

use clap::{ArgGroup, Parser, Subcommand};
use eyre::{Result, WrapErr};
use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};
use vlean_plan::WorkerLimit;
use vlean_verify::wire::{self, Hex, Options};

#[derive(Parser)]
#[command(
    name = "vlean",
    version,
    disable_help_subcommand = true,
    about = "Produce and verify succinct proofs of Lean kernel checking."
)]
struct Cli {
    /// Print a single JSON result on stdout.
    #[arg(long, global = true)]
    json: bool,
    #[command(subcommand)]
    command: Command,
}
#[derive(Subcommand)]
enum Command {
    /// Prove the new declarations in a Lean kernel export.
    ///
    /// Recording and proving require Linux systemd memory scopes. Exit 0 on publication, 1 on refusal or failure, 2 for bad invocation or an unavailable input.
    #[command(after_help = "Example: vlean prove PhaseA.ndjson -o phase.vlean")]
    Prove {
        #[command(flatten)]
        planning: Planning,
        /// Publish the provable subset, reporting exclusions and their dependents.
        #[arg(long)]
        partial: bool,
        /// Atomically write the publication here.
        #[arg(short = 'o', long, value_name = "PUB")]
        output: PathBuf,
    },
    /// Preview coverage, exclusions and proof batches.
    ///
    /// Planning uses Linux systemd memory scopes. Exit 0 for a completed report, 1 on failure, 2 for bad invocation or an unavailable input.
    #[command(after_help = "Example: vlean plan PhaseA.ndjson")]
    Plan(Planning),
    /// Inspect the paths, roots, sizes and declaration names of an accumulator tree.
    ///
    /// A single declaration shows its name. Larger subtrees show the first and last declarations in
    /// left-to-right order, skipping empty subtrees. Nodes without declarations show "empty".
    /// JSON includes full root hashes and first_name and last_name for each node, with null
    /// names for nodes without declarations.
    ///
    /// With --module-map, mapped names display as MODULE - NAME using the file's metadata.
    /// The map adds first_module and last_module to JSON, with null for unknown modules or
    /// nodes without declarations.
    ///
    /// Reads the expanded layout without authenticating the proof. Use --depth to limit the output for large libraries. Exit 0 on success, 1 on a layout or module map format error, 2 on bad arguments or unreadable inputs.
    #[command(
        after_help = "Example: vlean inspect accumulated.vlean --depth 3",
        after_long_help = "Examples
  vlean inspect accumulated.vlean --depth 3

To show defining modules, use the same Lean toolchain and imports as the export.
For Init, run these commands from the VLean repository root.

  lean +leanprover/lean4:v4.36.0 --run scripts/inspect-modules.lean Init > modules.json
  vlean inspect init.vlean --module-map modules.json --depth 2"
    )]
    Inspect(rearrange::Inspect),
    /// Rebuild an accumulator using subtrees from its original layout.
    ///
    /// The initial proof obligations stay unchanged. A dry run checks the layout and the item and path limits without authenticating the proof. Publishing requires Linux systemd memory scopes and at least one declaration. Exit 0 on success, 1 on failure, 2 on bad invocation or startup failure.
    #[command(after_long_help = include_str!("rearrange-help.txt"))]
    Rearrange(rearrange::Rearrange),
    /// Compose two adjacent publications into one proof.
    ///
    /// FIRST must end at the initial root of SECOND. Exit 0 on publication, 1 on incompatibility or failed checks, and 2 for bad arguments, unreadable input or unusable output (including a retained base).
    #[command(after_help = "Example: vlean aggregate base.vlean extension.vlean -o closed.vlean")]
    Aggregate {
        /// Publication ending at SECOND's initial root.
        first: PathBuf,
        /// Publication supplying the final root and layout.
        second: PathBuf,
        /// Atomically write the composed publication here.
        #[arg(short = 'o', long, value_name = "PUB")]
        output: PathBuf,
        /// Search this file for a referenced base before searching siblings. Repeatable.
        #[arg(long, value_name = "FILE")]
        base: Vec<PathBuf>,
        /// Cache verified recursive proofs here (default PUB.work).
        #[arg(long, value_name = "DIR")]
        work_dir: Option<PathBuf>,
    },
    /// Put the theorems of claims next to a library, to prove more on top of both.
    ///
    /// A theorem whose proof was replaced by a claim appears in the export without a proof. Attach the claims that prove such theorems, then use the result as the initial publication of vlean prove.
    ///
    /// Theorems of claims from vlean open become a part of the publication. Those of claims from vlean seal are assumed by it, and what is proved on top has to be sealed together with these claims.
    ///
    /// The library must be proved from the empty tree. Exit 0 on publication, 1 on failed checks or a theorem that the export proves, 2 for bad arguments, unreadable input or unusable output.
    #[command(
        after_help = "Example: vlean attach Mathlib.vlean --take helper.vclaim 0 --export new.ndjson -o base.vlean"
    )]
    Attach {
        /// Publication of the library.
        library: PathBuf,
        /// Take these theorems of a claim, by their positions in it from 0, with commas between them. Repeatable.
        #[arg(long, required = true, num_args = 2, value_names = ["CLAIM", "POSITIONS"])]
        take: Vec<std::ffi::OsString>,
        /// Kernel export that leaves out the replaced proofs.
        #[arg(long, value_name = "FILE")]
        export: PathBuf,
        /// Atomically write the publication here.
        #[arg(short = 'o', long, value_name = "PUB")]
        output: PathBuf,
        /// Search this file for a referenced base before searching siblings. Repeatable.
        #[arg(long, value_name = "FILE")]
        base: Vec<PathBuf>,
        /// Temporary files go here (default PUB.work).
        #[arg(long, value_name = "DIR")]
        work_dir: Option<PathBuf>,
    },
    /// Extract a claim for selected declarations in a publication.
    ///
    /// Select by display name, address or core. Exit 0 on success, 1 on rejection, 2 for bad invocation or unavailable inputs.
    #[command(after_help = "Example: vlean open closed.vlean useAxiom -o theorem.vclaim")]
    Open {
        /// Publication containing the proof and newest declaration layer.
        #[arg(value_name = "PUB")]
        publication: PathBuf,
        /// Display name, address=H or core=H (64 lowercase hex digits).
        #[arg(required=true,num_args=1..,value_name="SELECTOR")]
        selectors: Vec<wire::Selector>,
        /// Exact name of a selected declaration whose label does not tell it. Repeatable. Quote string components that contain dots or only digits, as in A.«b.c».«1».
        #[arg(long = "name", value_name = "NAME")]
        names: Vec<vlean_verify::ExportName>,
        /// Write the claim atomically to this file.
        #[arg(short = 'o', long, value_name = "CLAIM")]
        output: PathBuf,
        /// Search this file for a referenced base before searching siblings. Repeatable.
        #[arg(long, value_name = "FILE")]
        base: Vec<PathBuf>,
    },
    /// Make a claim that states selected theorems and the axioms they may use.
    ///
    /// Besides the statements and the permitted axioms the claim has a proof, and it depends on the build what that hides. If the publication rests on theorems of other sealed claims, these are needed too. Exit 0 on success, 1 on rejection, 2 for bad invocation or unavailable inputs.
    #[command(
        after_help = format!("{}\n\nExample: vlean seal closed.vlean mainTheorem --axioms propext,Classical.choice,Quot.sound -o theorem.vclaim", vlean_plan::seal::NOTICE)
    )]
    Seal {
        /// Publication containing the proof and newest declaration layer.
        #[arg(value_name = "PUB")]
        publication: PathBuf,
        /// Display name, address=H or core=H (64 lowercase hex digits).
        #[arg(required=true,num_args=1..,value_name="SELECTOR")]
        selectors: Vec<wire::Selector>,
        /// Exact name of a selected theorem whose label does not tell it. Repeatable.
        #[arg(long = "name", value_name = "NAME")]
        names: Vec<vlean_verify::ExportName>,
        /// Axioms that the claim permits, whether the proofs use them or not: some of propext, Classical.choice and Quot.sound with commas between them, or none.
        #[arg(long, value_name = "AXIOMS")]
        axioms: vlean_verify::bundle::AxiomSet,
        /// Sealed claim that states theorems the publication assumes, with the same permitted axioms. Together they have to state all of them. Repeatable.
        #[arg(long = "with", value_name = "CLAIM")]
        claims: Vec<PathBuf>,
        /// Write the claim atomically to this file.
        #[arg(short = 'o', long, value_name = "CLAIM")]
        output: PathBuf,
        /// Search this file for a referenced base before searching siblings. Repeatable.
        #[arg(long, value_name = "FILE")]
        base: Vec<PathBuf>,
        /// Temporary files go here (default CLAIM.work).
        #[arg(long, value_name = "DIR")]
        work_dir: Option<PathBuf>,
    },
    /// Compute a declaration address from an export or Lake module.
    ///
    /// Module input requires Lake on PATH and a project manifest. Exit 0 on success, 1 on rejection, 2 for bad invocation or unavailable inputs.
    #[command(after_help = "Example: vlean hash useAxiom --export PhaseA.ndjson")]
    #[command(group(clap::ArgGroup::new("source").required(true).args(["export", "module"])))]
    Hash {
        /// For a name starting with a dash, put options first and pass -- NAME. Dot-separated components. Decimal digits denote a numeric component. Use «a.b» or «123» for a literal string component.
        name: vlean_verify::ExportName,
        /// Read this kernel export.
        #[arg(long, value_name = "FILE")]
        export: Option<PathBuf>,
        /// Build and export this module in the project toolchain.
        #[arg(long, value_name = "MOD")]
        module: Option<vlean_verify::ExportName>,
        /// Lake project directory (default: current directory).
        #[arg(long, value_name = "DIR", requires = "module")]
        project: Option<PathBuf>,
    },
    /// Verify a claim and report its axioms and trusted declarations.
    ///
    /// Supply the full initial layout for a conditional claim. Exit 0 on acceptance (conditional with trusted initial declarations), 1 on rejection, 2 for bad invocation or unavailable inputs.
    #[command(
        after_help = "Example: vlean verify theorem.vclaim --address H --no-axioms",
        group(ArgGroup::new("axiom_policy").required(true).args(["allow_axiom", "no_axioms", "allow_any_axioms"]))
    )]
    Verify {
        /// Claim produced by vlean open.
        claim: PathBuf,
        /// Complete initial publication or list. Required for a nonempty initial root.
        #[arg(long, value_name = "FILE", conflicts_with = "strict_publication")]
        initial: Option<PathBuf>,
        /// Require a proven address. Repeat for multiple addresses.
        #[arg(long, value_name = "H", required = true)]
        address: Vec<Hex>,
        /// Permit this axiom address. Repeat to build an allowlist.
        #[arg(long, value_name = "H", conflicts_with = "no_axioms")]
        allow_axiom: Vec<Hex>,
        /// Require every opening to have an empty axiom bound.
        #[arg(long)]
        no_axioms: bool,
        /// Accept any axiom bound and report the axioms used by each opening.
        #[arg(long)]
        allow_any_axioms: bool,
        /// Audit every leaf of an empty-rooted publication against --export.
        #[arg(long, value_name = "PUB", requires = "export")]
        strict_publication: Option<PathBuf>,
        /// Consumer's Lean kernel export for requested inductive members and initial or strict interface checks.
        #[arg(long, value_name = "FILE")]
        export: Option<PathBuf>,
        /// Keep initial entries that the export does not name and list them in the verdict.
        #[arg(long, requires_all = ["initial", "export"], conflicts_with = "strict_publication")]
        allow_unresolved_initial: bool,
        /// Search this file for a referenced base before searching siblings. Repeatable.
        #[arg(long, value_name = "FILE")]
        base: Vec<PathBuf>,
    },
    /// Check a claim against a Lake comparator challenge.
    ///
    /// Verify a claim from the empty accumulator against comparator.json. The challenge builds without a sandbox. The solution source is never built or compared.
    ///
    /// Statement identity erases binder names, binder info, metadata and universe parameter names. Lake compares universe parameter names. Unquoted numeric name components are numeric in vlean and strings in Lake.
    ///
    /// Every configured theorem needs an opening. The permitted list applies to every opening in the claim, and every permitted name must resolve to an axiom. These requirements are stricter than Lake's. Definition holes and external checkers are unsupported.
    ///
    /// Exit 0 on acceptance, 1 on rejection or build failure, 2 if unable to start.
    #[command(after_help = "Example: vlean comparator --claim solution.vclaim")]
    Comparator {
        /// Claim containing an opening for each configured theorem.
        #[arg(long)]
        claim: PathBuf,
        /// Lake comparator configuration for the current project directory: challenge_module, solution_module, theorem_names and permitted_axioms.
        #[arg(long, default_value = "comparator.json", value_name = "FILE")]
        config: PathBuf,
        /// Trust this export as the challenge instead of building the project.
        #[arg(long, value_name = "FILE")]
        challenge_from_export: Option<PathBuf>,
    },
    #[command(hide = true)]
    Worker {
        #[arg(long)]
        memory_mib: Option<u64>,
        #[arg(long)]
        job: Vec<String>,
        input: PathBuf,
        run: PathBuf,
        stage: String,
        index: usize,
    },
}
#[derive(clap::Args)]
struct Planning {
    /// Lean kernel export to inventory.
    #[arg(value_name = "EXPORT")]
    export: PathBuf,
    /// Pack and assemble proofs from a derivation graph recorded from this exact export.
    #[arg(long, value_name = "FILE.vreg")]
    registry: Option<PathBuf>,
    /// Trusted initial publication or declaration list (default empty).
    #[arg(long, value_name = "FILE")]
    initial: Option<PathBuf>,
    /// Search this file for a referenced base before searching siblings. Repeatable.
    #[arg(long, value_name = "FILE")]
    base: Vec<PathBuf>,
    /// Maximum rule rows per physical K batch.
    #[arg(long,default_value_t=250000,value_parser=clap::value_parser!(u64).range(1..),value_name="N")]
    rows: u64,
    /// Optional per-unit live recording row limit. Larger units are excluded.
    #[arg(long, value_parser=clap::value_parser!(u64).range(1..),value_name="N")]
    record_rows: Option<u64>,
    /// Memory limit and plan fit for K workers in MiB.
    #[arg(long,default_value_t=10240,value_parser=clap::value_parser!(u64).range(1..),value_name="N")]
    memory_mib: u64,
    /// Locked directory created beside the export by default (EXPORT.work). A clean plan pins its target root in after.vlist.
    #[arg(long, value_name = "DIR")]
    work_dir: Option<PathBuf>,
}
impl Planning {
    fn inputs(&self) -> impl Iterator<Item = &PathBuf> + Clone {
        std::iter::once(&self.export)
            .chain(&self.registry)
            .chain(&self.initial)
            .chain(&self.base)
    }
}
fn inputs<'a>(paths: impl Iterator<Item = &'a PathBuf>) -> Result<()> {
    for p in paths {
        wire::open_input(p)?;
    }
    Ok(())
}
/// The values of `--take`, which come in pairs.
fn takes(values: &[std::ffi::OsString]) -> Result<Vec<vlean_plan::attach::Take>> {
    let pair = |[claim, positions]: &[std::ffi::OsString; 2]| {
        let position = |s: &str| {
            s.parse()
                .wrap_err_with(|| format!("expected positions from 0 in --take, found {s:?}"))
        };
        let positions = positions.to_string_lossy();
        Ok(vlean_plan::attach::Take {
            claim: claim.into(),
            positions: positions.split(',').map(position).collect::<Result<_>>()?,
        })
    };
    values.as_chunks().0.iter().map(pair).collect()
}
fn main() -> ExitCode {
    let cli = Cli::parse();
    if matches!(cli.command, Command::Plan(_) | Command::Prove { .. }) {
        if let Err(e) = WorkerLimit::from_env() {
            eprintln!("error: {e:#}");
            return 2.into();
        }
    }
    let json = cli.json;
    let comparator = matches!(cli.command, Command::Comparator { .. });
    let worker = matches!(cli.command, Command::Worker { .. });
    if worker {
        if let Err(e) = vlean_plan::pipeline::attach_worker() {
            eprintln!("error: {e:#}");
            return 2.into();
        }
        match vlean_plan::pipeline::supervise_worker() {
            Ok(Some(code)) => return code.into(),
            Ok(None) => {}
            Err(error) => {
                eprintln!("worker supervisor: {error:#}");
                return 1.into();
            }
        }
    }
    let (prereq, verify) = match &cli.command {
        Command::Inspect(args) => (args.check_inputs(), false),
        Command::Rearrange(args) => (args.check_inputs(), false),
        Command::Aggregate {
            first,
            second,
            output,
            base,
            ..
        } => {
            let paths = [first, second].into_iter().chain(base);
            (
                inputs(paths.clone())
                    .and_then(|_| wire::distinct_output(output, paths.map(PathBuf::as_path))),
                false,
            )
        }
        Command::Attach {
            library,
            take,
            export,
            output,
            base,
            ..
        } => {
            let result = takes(take).and_then(|takes| {
                let claims = takes.iter().map(|take| &take.claim);
                let paths = [library, export].into_iter().chain(claims).chain(base);
                inputs(paths.clone())?;
                wire::distinct_output(output, paths.map(PathBuf::as_path))
            });
            (result, false)
        }
        Command::Seal {
            publication,
            claims,
            base,
            output,
            ..
        } => {
            let paths = std::iter::once(publication).chain(claims).chain(base);
            (
                inputs(paths.clone())
                    .and_then(|_| wire::distinct_output(output, paths.map(PathBuf::as_path))),
                false,
            )
        }
        Command::Prove {
            planning: p,
            output,
            ..
        } => {
            let paths = p.inputs();
            (
                inputs(paths.clone())
                    .and_then(|_| wire::distinct_output(output, paths.map(PathBuf::as_path))),
                false,
            )
        }
        Command::Plan(p) => (inputs(p.inputs()), false),
        Command::Comparator {
            claim,
            config,
            challenge_from_export,
        } => (
            inputs([claim, config].into_iter().chain(challenge_from_export)),
            false,
        ),
        Command::Worker { .. } => (Ok(()), false),
        Command::Hash { .. } => (Ok(()), false),
        Command::Open {
            publication,
            base,
            output,
            ..
        } => {
            let paths = std::iter::once(publication).chain(base);
            (
                inputs(paths.clone())
                    .and_then(|_| wire::distinct_output(output, paths.map(PathBuf::as_path))),
                false,
            )
        }
        Command::Verify {
            claim,
            initial,
            strict_publication,
            export,
            base,
            ..
        } => (
            inputs(
                std::iter::once(claim)
                    .chain(initial)
                    .chain(strict_publication)
                    .chain(export)
                    .chain(base),
            ),
            true,
        ),
    };
    if let Err(e) = prereq {
        eprintln!("error: {e:#}");
        return 2.into();
    }
    // Prover and recorder code still walks kernel terms recursively.
    let workers = match &cli.command {
        Command::Worker { stage, .. } if matches!(stage.as_str(), "plan" | "recover-plan") => {
            WorkerLimit::from_env()
                .map(|limit| Some(limit).filter(|limit| limit.supervisor_stack_is_usable()))
        }
        _ => Ok(None),
    };
    let result = workers.and_then(|workers| {
        if workers.is_some() {
            // This scoped process is still on its original OS thread.
            std::panic::catch_unwind(|| run(cli, workers))
                .map_err(|_| eyre::eyre!("command thread failed"))?
        } else if matches!(
            cli.command,
            Command::Hash { .. }
                | Command::Comparator { .. }
                | Command::Verify { .. }
                | Command::Open { .. }
        ) {
            run(cli, None)
        } else {
            std::thread::Builder::new()
                .stack_size(128 << 20)
                .spawn(move || run(cli, None))
                .wrap_err(vlean_cli::StartupError)
                .and_then(|thread| {
                    thread
                        .join()
                        .map_err(|_| eyre::eyre!("command thread failed"))?
                })
        }
    });
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            let startup = e.is::<wire::OutputConflict>()
                || e.is::<vlean_cli::StartupError>()
                || e.is::<vlean_plan::pipeline::WorkerStartup>();
            if startup {
                eprintln!("error: {e:#}");
            } else {
                eprintln!("{e:#}");
            }
            if let Some(entries) = e
                .downcast_ref::<wire::UnresolvedInitial>()
                .filter(|_| verify && json)
            {
                println!(
                    "{}",
                    serde_json::json!({"result": "rejected", "initial": {"unresolved": entries.0}})
                );
            } else if verify || (comparator && !e.is::<vlean_cli::StartupError>()) {
                println!(
                    "{}",
                    if json {
                        r#"{"result":"rejected"}"#
                    } else {
                        "Result: rejected"
                    }
                )
            }
            if e.is::<vlean_plan::pipeline::KernelFailure>() && worker {
                vlean_plan::pipeline::KERNEL_FAILURE_EXIT.into()
            } else if e.is::<vlean_plan::pipeline::CertificateFailure>() && worker {
                vlean_plan::pipeline::CERTIFICATE_FAILURE_EXIT.into()
            } else if startup {
                2.into()
            } else {
                1.into()
            }
        }
    }
}
fn check_output(output: &Path) -> Result<()> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    eyre::ensure!(
        parent.is_dir()
            && output.file_name().is_some()
            && !output.as_os_str().as_encoded_bytes().ends_with(b"/")
            && !output.is_dir(),
        "expected an output file in an existing directory: {output:?}"
    );
    // Probe creation as the effective user before spending time proving.
    for seq in 0u64.. {
        let tmp = parent.join(format!(".vlean-probe-{}-{seq}", std::process::id()));
        if tmp == output {
            continue;
        }
        match std::fs::File::create_new(&tmp) {
            Ok(_file) => {
                std::fs::remove_file(tmp)?;
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e).wrap_err_with(|| format!("probe output directory {parent:?}")),
        }
    }
    Ok(())
}
fn run(cli: Cli, workers: Option<WorkerLimit>) -> Result<()> {
    if let Command::Open { output, .. }
    | Command::Seal { output, .. }
    | Command::Prove { output, .. }
    | Command::Aggregate { output, .. } = &cli.command
    {
        check_output(output).wrap_err(vlean_cli::StartupError)?;
    }
    match cli.command {
        Command::Comparator {
            claim,
            config,
            challenge_from_export,
        } => {
            let config =
                vlean_cli::comparator::Config::read(&config).wrap_err(vlean_cli::StartupError)?;
            let data = if let Some(path) = challenge_from_export {
                vlean_verify::Export::read(std::io::BufReader::new(
                    wire::open_input(&path).wrap_err(vlean_cli::StartupError)?,
                ))
                .wrap_err_with(|| format!("read {}", path.display()))?
            } else {
                eprintln!("Challenge build sandbox: disabled");
                let names = config
                    .theorem_names
                    .iter()
                    .chain(&config.permitted_axioms)
                    .map(|s| s.parse())
                    .collect::<Result<Vec<_>>>()?;
                vlean_cli::export_module(Path::new("."), &config.challenge_module.parse()?, &names)?
            };
            let lines = vlean_cli::comparator::compare(&data, &config, &claim)?;
            if cli.json {
                println!(r#"{{"result":"accepted"}}"#);
            } else {
                for line in lines {
                    println!("{line}");
                }
                println!("Result: accepted");
            }
        }
        Command::Aggregate {
            first,
            second,
            output,
            work_dir,
            base,
        } => {
            let work = work_dir.unwrap_or_else(|| {
                let mut path = output.as_os_str().to_owned();
                path.push(".work");
                path.into()
            });
            written(
                vlean_plan::publication::aggregate(&first, &second, &work, &base, &output)?,
                &output,
                cli.json,
            )?;
        }
        Command::Attach {
            library,
            take,
            export,
            output,
            base,
            work_dir,
        } => {
            let work = work_dir.unwrap_or_else(|| {
                let mut path = output.as_os_str().to_owned();
                path.push(".work");
                path.into()
            });
            written(
                vlean_plan::attach::attach(
                    &library,
                    &takes(&take)?,
                    &export,
                    &base,
                    &work,
                    &output,
                )?,
                &output,
                cli.json,
            )?;
        }
        Command::Seal {
            publication,
            selectors,
            names,
            axioms,
            claims,
            output,
            base,
            work_dir,
        } => {
            let work = work_dir.unwrap_or_else(|| {
                let mut path = output.as_os_str().to_owned();
                path.push(".work");
                path.into()
            });
            let bundle = vlean_plan::seal::seal(&vlean_plan::seal::Request {
                publication: &publication,
                selectors: &selectors,
                names: &names,
                permitted: axioms,
                claims: &claims,
                bases: &base,
                work: &work,
                output: &output,
            })?;
            let text = bundle.write();
            wire::save(&output, |mut file| {
                Ok(std::io::Write::write_all(&mut file, text.as_bytes())?)
            })?;
            if cli.json {
                println!(
                    "{}",
                    serde_json::json!({"file": output, "nodes": bundle.nodes().len()})
                );
            } else {
                println!("{}", output.display());
            }
        }
        Command::Plan(p) => planning(p, None, false, cli.json)?,
        Command::Inspect(args) => args.run(cli.json)?,
        Command::Rearrange(args) => args.run(cli.json)?,
        Command::Prove {
            planning: p,
            partial,
            output,
        } => planning(p, Some(output), partial, cli.json)?,
        Command::Worker {
            input,
            run,
            stage,
            index,
            memory_mib,
            job,
        } => {
            if matches!(stage.as_str(), "plan" | "recover-plan") {
                // SAFETY: A parallel scoped planning worker runs on its main
                // thread and has started no other threads.
                unsafe {
                    vlean_plan::workflow::prepare_worker(
                        &input,
                        &run,
                        &stage,
                        workers,
                        memory_mib.ok_or_else(|| eyre::eyre!("missing worker memory budget"))?,
                    )
                }?;
            } else {
                vlean_plan::pipeline::timed_worker(
                    &input,
                    &run,
                    &stage,
                    index,
                    memory_mib.ok_or_else(|| eyre::eyre!("missing worker memory budget"))?,
                    &job,
                )?;
            }
        }
        Command::Hash {
            name,
            export,
            module,
            project,
        } => {
            let data = if let Some(path) = export {
                let file = wire::open_input(&path).wrap_err(vlean_cli::StartupError)?;
                vlean_verify::Export::read(std::io::BufReader::new(file))
                    .wrap_err_with(|| format!("read {}", path.display()))?
            } else {
                vlean_cli::export_module(
                    project.as_deref().unwrap_or(Path::new(".")),
                    module.as_ref().unwrap(),
                    std::slice::from_ref(&name),
                )?
            };
            let hashed = vlean_verify::DeclarationIndex::new(&data).hash(&name)?;
            if cli.json {
                println!("{}", serde_json::to_string(&hashed)?);
            } else {
                println!("{}", hashed.address);
            }
        }
        Command::Open {
            publication,
            selectors,
            names,
            output,
            base,
        } => {
            let doc =
                wire::open_for_output(&publication, &selectors, &names, &base, Some(&output))?;
            written(doc, &output, cli.json)?;
        }
        Command::Verify {
            claim,
            initial,
            address,
            allow_axiom,
            no_axioms: _,
            allow_any_axioms,
            allow_unresolved_initial,
            strict_publication,
            export,
            base,
        } => {
            let policy = if allow_any_axioms {
                wire::AxiomPolicy::AllowAny
            } else {
                wire::AxiomPolicy::AllowOnly(allow_axiom)
            };
            let mut opt = Options::new(address, policy)?;
            opt.initial = initial;
            opt.strict = strict_publication.zip(export.clone());
            opt.export = export;
            opt.bases = base;
            opt.allow_unresolved_initial = allow_unresolved_initial;
            let v = wire::verify(&claim, &opt)?;
            if cli.json {
                println!("{}", serde_json::to_string(&v)?)
            } else {
                write_human(&v, std::io::stdout().lock())?;
            }
        }
    }
    Ok(())
}

fn written(doc: wire::Document, output: &Path, json: bool) -> Result<()> {
    let message = if json {
        #[derive(serde::Serialize)]
        struct Written<'a> {
            file: &'a Path,
            before: Hex,
            after: Hex,
        }
        serde_json::to_string(&Written {
            file: output,
            before: doc.before,
            after: doc.after,
        })?
    } else {
        output.display().to_string()
    };
    doc.save(output)?;
    println!("{message}");
    Ok(())
}

fn planning(p: Planning, output: Option<PathBuf>, partial: bool, json: bool) -> Result<()> {
    let work = p.work_dir.unwrap_or_else(|| {
        let mut path = p.export.as_os_str().to_owned();
        path.push(".work");
        path.into()
    });
    let budget = vlean_plan::Budget {
        rows: p.rows,
        memory_mib: p.memory_mib,
    };
    budget.validate().wrap_err(vlean_cli::StartupError)?;
    let (plan, accepted, timings) =
        vlean_plan::workflow::run_timed(vlean_plan::workflow::Request {
            input: &p.export,
            registry: p.registry.as_deref(),
            initial: p.initial.as_deref(),
            bases: &p.base,
            budget,
            record_rows: p.record_rows,
            work: &work,
            output: output.as_deref(),
            partial,
        })?;
    let report = vlean_plan::workflow::stored_report(&plan);
    if json {
        if output.is_some() {
            #[derive(serde::Serialize)]
            struct ProveReport<'a> {
                #[serde(flatten)]
                plan: vlean_plan::workflow::Report<'a>,
                timing: vlean_plan::workflow::RunTimings,
            }
            println!(
                "{}",
                serde_json::to_string(&ProveReport {
                    plan: report,
                    timing: timings
                })?
            );
        } else {
            println!("{}", serde_json::to_string(&report)?);
        }
    } else {
        println!("Before: {}\nAfter: {}", report.before, report.after);
        println!(
            "{}: {}",
            if output.is_none() {
                "To prove"
            } else {
                "Covered"
            },
            names(&plan.inventory.covered)
        );
        println!(
            "Already in the initial set: {}",
            names(&plan.inventory.skipped)
        );
        println!("Excluded: {}", plan.inventory.excluded.len());
        for unit in &plan.inventory.excluded {
            println!(
                "  {} [{}]: {}",
                unit.unit.escape_debug(),
                names(&unit.members),
                unit.reason.escape_debug()
            );
        }
        println!("Batches: {}", plan.batches.len());
        for (i, batch) in plan.batches.iter().enumerate() {
            println!(
                "  {}. {} ({} rows, {} MiB)",
                i + 1,
                names(&batch.units),
                batch.rows,
                batch.estimate_mib
            );
        }
    }
    if output.is_none() && !json {
        if plan.inventory.excluded.is_empty() {
            println!(
                "Wrote pinned plan to {}",
                work.join("after.vlist").display()
            );
            if let Some(initial) = &p.initial {
                println!(
                    "It refers to {}. Pass that file and its bases with --base when you use the plan.",
                    initial.display()
                );
            }
        } else {
            println!("Exclusions prevent writing after.vlist");
        }
        println!("Plan only. Nothing was proved.");
    }
    if !accepted {
        if plan.batches.is_empty() {
            eyre::bail!("zero new batches: nothing to publish");
        }
        eyre::bail!("some units were excluded; use --partial to publish the covered declarations");
    }
    Ok(())
}

fn names(values: &[String]) -> String {
    if values.is_empty() {
        return "none".to_owned();
    }
    values
        .iter()
        .map(|v| v.escape_debug().to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

fn addresses(items: &[Hex]) -> String {
    items
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

fn write_human(v: &wire::Verdict, mut out: impl std::io::Write) -> Result<()> {
    if !v.conditional {
        writeln!(out, "Initial: empty accumulator ({})", v.before)?
    } else {
        writeln!(
            out,
            "Initial: {} trusted declarations ({})",
            v.initial.trusted.len(),
            v.before
        )?
    }
    if !v.assumed_axioms_missing_self.is_empty() {
        writeln!(
            out,
            "Trusted axioms missing self: [{}]",
            addresses(&v.assumed_axioms_missing_self)
        )?;
    }
    if let Some(entries) = &v.initial.unresolved {
        writeln!(
            out,
            "Initial entries unresolved by export: {}",
            entries.len()
        )?;
        for entry in entries {
            writeln!(
                out,
                "  label {:?} {} (name digest {})",
                entry.label, entry.address, entry.name_digest
            )?;
        }
    }
    writeln!(out, "Proven root: {}", v.after)?;
    for p in &v.proven {
        let axioms = addresses(&p.axioms);
        let label = if p.premise == Some(true) {
            " (trusted premise)"
        } else {
            ""
        };
        writeln!(out, "Proven: {} axioms=[{axioms}]{label}", p.address)?
    }
    if v.conditional {
        writeln!(
            out,
            "Result: accepted (conditional on {} trusted declarations)",
            v.initial.trusted.len()
        )?;
    } else {
        writeln!(out, "Result: accepted")?
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn missing_self_line_names_the_premise_before_proven_entries() -> Result<()> {
        let h: Hex = "00000001".repeat(8).parse()?;
        let premise = || wire::Premise {
            address: h,
            info: h,
            axioms: Vec::new(),
            premise: Some(true),
        };
        let verdict = wire::Verdict {
            result: "accepted",
            conditional: true,
            before: h,
            after: h,
            initial: wire::Initial {
                basis: "trusted",
                trusted: vec![premise()],
                unresolved: None,
            },
            assumed_axioms_missing_self: vec![h],
            proven: vec![premise()],
        };
        let mut out = Vec::new();
        write_human(&verdict, &mut out)?;
        assert_eq!(String::from_utf8(out)?,format!("Initial: 1 trusted declarations ({h})\nTrusted axioms missing self: [{h}]\nProven root: {h}\nProven: {h} axioms=[] (trusted premise)\nResult: accepted (conditional on 1 trusted declarations)\n"));
        let mut verdict = verdict;
        verdict.initial.unresolved = Some(vec![wire::UnresolvedInitialEntry {
            label: "unlisted".into(),
            address: h,
            name_digest: h,
        }]);
        let mut out = Vec::new();
        write_human(&verdict, &mut out)?;
        assert!(String::from_utf8(out)?.contains(&format!(
            "Initial entries unresolved by export: 1\n  label \"unlisted\" {h} (name digest {h})"
        )));
        assert_eq!(
            serde_json::to_value(&verdict)?["initial"]["unresolved"],
            serde_json::json!([{"label":"unlisted","address":h,"name_digest":h}])
        );
        Ok(())
    }
}
