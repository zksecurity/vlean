use clap::Args;
use eyre::{Result, WrapErr};
use std::path::PathBuf;
use vlean_plan::rearrange::{Layout, Source};
use vlean_verify::wire;

#[derive(Args)]
pub(crate) struct Inspect {
    /// Publication or declaration list to inspect.
    input: PathBuf,
    /// Search this file for a referenced base before searching siblings. Repeatable.
    #[arg(long, value_name = "FILE")]
    base: Vec<PathBuf>,
    /// Show nodes at this depth or closer to the root. Defaults to all nodes.
    #[arg(long, value_name = "N")]
    depth: Option<usize>,
}

impl Inspect {
    pub(crate) fn check_inputs(&self) -> Result<()> {
        super::inputs(std::iter::once(&self.input).chain(&self.base))
    }

    pub(crate) fn run(self, json: bool) -> Result<()> {
        let layout = Layout::load(&self.input, &self.base, None)?;
        let nodes = layout.inspect(self.depth);
        if json {
            println!(
                "{}",
                serde_json::json!({"before": layout.before, "after": nodes[0].tree.root, "nodes": nodes})
            );
        } else {
            let width = nodes.iter().map(|n| n.path.len()).max().unwrap().max(4);
            println!(
                "{:<width$}  {:64}  {:>12}  {:>6}",
                "Path", "Root", "Declarations", "Height"
            );
            for n in nodes {
                let tree = n.tree;
                println!(
                    "{:<width$}  {}  {:>12}  {:>6}",
                    n.path, tree.root, tree.declarations, tree.height
                );
            }
        }
        Ok(())
    }
}

#[derive(Args)]
pub(crate) struct Rearrange {
    /// Publication whose final accumulator supplies the original subtrees.
    input: PathBuf,
    /// Output expression using paths (., L, R, LR), pairs (A,B), empty or balance(A,B,...). Defaults to the whole tree when no recipe is given.
    #[arg(long, value_name = "EXPR", conflicts_with = "recipe")]
    tree: Option<String>,
    /// JSON recipe with version 1, subtree names and a tree expression.
    #[arg(long, value_name = "FILE")]
    recipe: Option<PathBuf>,
    /// Search this file for a referenced base before searching siblings. Repeatable.
    #[arg(long, value_name = "FILE")]
    base: Vec<PathBuf>,
    /// Work directory for scoped proving (default OUTPUT.work).
    #[arg(long, value_name = "DIR")]
    work_dir: Option<PathBuf>,
    /// Compute the output root and metrics without proving or writing files.
    #[arg(long)]
    dry_run: bool,
    /// Output publication.
    #[arg(
        short,
        long,
        value_name = "OUTPUT",
        required_unless_present = "dry_run"
    )]
    output: Option<PathBuf>,
}

impl Rearrange {
    pub(crate) fn check_inputs(&self) -> Result<()> {
        let paths = std::iter::once(&self.input)
            .chain(&self.recipe)
            .chain(&self.base);
        super::inputs(paths.clone())?;
        if let Some(output) = &self.output {
            wire::distinct_output(output, paths.map(PathBuf::as_path))?;
        }
        Ok(())
    }

    pub(crate) fn run(self, json: bool) -> Result<()> {
        let source = match &self.recipe {
            Some(recipe) => Source::Recipe(recipe),
            None => Source::Tree(self.tree.as_deref().unwrap_or(".")),
        };
        if !self.dry_run {
            let output = self.output.as_deref().unwrap();
            super::check_output(output).wrap_err(vlean_cli::StartupError)?;
            let work = self.work_dir.unwrap_or_else(|| {
                let mut path = output.as_os_str().to_owned();
                path.push(".work");
                path.into()
            });
            let publication =
                vlean_plan::rearrange::prove(&self.input, &self.base, source, &work, output)?;
            return super::written(publication, output, json);
        }
        let layout = Layout::load(&self.input, &self.base, self.output.as_deref())?;
        let plan = layout.plan(source)?;
        let report = &plan.report;
        if json {
            println!("{}", serde_json::to_string(report)?);
        } else {
            println!("Initial root       {}", report.before);
            println!("Input root         {}", report.input.root);
            println!("Output root        {}", report.output.root);
            println!("Selected subtrees  {}", report.selected_subtrees);
            println!(
                "Tree height        {} → {}",
                report.input.height, report.output.height
            );
            println!(
                "Declarations       {} → {}",
                report.input.declarations, report.output.declarations
            );
            println!("Removed            {}", report.removed);
            println!("Duplicated         {}", report.duplicated);
            println!("Rearrange items    {}", report.rearrange_items);
            println!("Path table rows    {}", report.path_rows);
            println!("Max opening depth  {}", report.opening_depth);
            if !report.publishable {
                println!("A vlean publication requires at least one declaration.");
            }
        }
        Ok(())
    }
}
