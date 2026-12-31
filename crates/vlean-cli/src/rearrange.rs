use clap::Args;
use eyre::{Result, WrapErr};
use serde::{Serialize, Serializer};
use std::{
    collections::HashMap,
    io::{self, BufReader, Write},
    path::PathBuf,
};
use vlean_plan::rearrange::{Inspection, Layout, Source, MAX_OPENING_DEPTH};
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
    /// Show full root hashes in the table (default: 12 hex digits).
    #[arg(long)]
    full: bool,
    /// JSON object mapping exact display names to defining Lean modules for display.
    #[arg(long, value_name = "FILE")]
    module_map: Option<PathBuf>,
}

type ModuleMap = HashMap<String, String>;

fn defining_module<'a>(modules: &'a ModuleMap, name: Option<&str>) -> Option<&'a str> {
    modules
        .get(name?)
        .map(String::as_str)
        .filter(|m| !m.is_empty())
}

// Keep Lean identifiers such as congrFun' copyable while keeping each row on one line.
fn display_name(name: &str) -> impl std::fmt::Display + '_ {
    std::fmt::from_fn(move |f| {
        use std::fmt::Write;
        for ch in name.chars() {
            // Also escape Unicode line separators and bidirectional formatting controls.
            if ch.is_control()
                || matches!(ch, '\u{061c}' | '\u{200e}' | '\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}')
            {
                write!(f, "{}", ch.escape_debug())?;
            } else {
                f.write_char(ch)?;
            }
        }
        Ok(())
    })
}

fn display_endpoint<'a>(
    name: &'a str,
    modules: Option<&'a ModuleMap>,
) -> impl std::fmt::Display + 'a {
    std::fmt::from_fn(move |f| {
        if let Some(module) = modules.and_then(|m| defining_module(m, Some(name))) {
            write!(f, "{} - ", display_name(module))?;
        }
        write!(f, "{}", display_name(name))
    })
}

impl Inspect {
    pub(crate) fn check_inputs(&self) -> Result<()> {
        super::inputs(
            std::iter::once(&self.input)
                .chain(&self.base)
                .chain(&self.module_map),
        )
    }

    pub(crate) fn run(self, json: bool) -> Result<()> {
        let modules = self
            .module_map
            .as_ref()
            .map(|path| -> Result<ModuleMap> {
                let file = wire::open_input(path).wrap_err(vlean_cli::StartupError)?;
                serde_json::from_reader(BufReader::new(file))
                    .wrap_err_with(|| format!("reading module map {}", path.display()))
            })
            .transpose()?;
        let modules = modules.as_ref();
        let layout = Layout::load(&self.input, &self.base)?;
        let mut out = io::BufWriter::new(io::stdout().lock());
        if json {
            #[derive(Serialize)]
            struct Report<'a> {
                before: wire::Hex,
                after: wire::Hex,
                nodes: Rows<'a>,
            }
            struct Rows<'a> {
                layout: &'a Layout,
                depth: Option<usize>,
                modules: Option<&'a ModuleMap>,
            }
            impl Serialize for Rows<'_> {
                fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                    #[derive(Serialize)]
                    struct WithModules<'a> {
                        #[serde(flatten)]
                        node: Inspection<'a>,
                        first_module: Option<&'a str>,
                        last_module: Option<&'a str>,
                    }
                    let nodes = self.layout.inspect(self.depth);
                    match self.modules {
                        Some(modules) => serializer.collect_seq(nodes.map(|node| WithModules {
                            first_module: defining_module(modules, node.first_name),
                            last_module: defining_module(modules, node.last_name),
                            node,
                        })),
                        None => serializer.collect_seq(nodes),
                    }
                }
            }
            serde_json::to_writer(
                &mut out,
                &Report {
                    before: layout.before,
                    after: layout.tree().root,
                    nodes: Rows {
                        layout: &layout,
                        depth: self.depth,
                        modules,
                    },
                },
            )?;
            writeln!(out)?;
        } else {
            let height = layout.tree().height;
            let path_width = self.depth.unwrap_or(height).min(height).max(4);
            let root_width = if self.full { 64 } else { 12 };
            writeln!(
                out,
                "{:<path_width$}  {:root_width$}  {:>12}  {:>6}  Name",
                "Path", "Root", "Declarations", "Height",
            )?;
            let mut root = String::with_capacity(64);
            for n in layout.inspect(self.depth) {
                use std::fmt::Write as _;
                let tree = n.tree;
                root.clear();
                write!(root, "{}", tree.root)?;
                write!(
                    out,
                    "{:<path_width$}  {}  {:>12}  {:>6}  ",
                    n.path,
                    &root[..root_width],
                    tree.declarations,
                    tree.height,
                )?;
                if n.path != "." {
                    let (side, ancestors) = n.path.as_bytes().split_last().unwrap();
                    for &ancestor in ancestors {
                        out.write_all(if ancestor == b'L' {
                            "│   ".as_bytes()
                        } else {
                            b"    "
                        })?;
                    }
                    out.write_all(if *side == b'L' {
                        "├── ".as_bytes()
                    } else {
                        "└── ".as_bytes()
                    })?;
                }
                match (n.first_name, n.last_name) {
                    (Some(first), Some(last)) if tree.declarations > 1 => {
                        writeln!(
                            out,
                            "{} … {}",
                            display_endpoint(first, modules),
                            display_endpoint(last, modules),
                        )?;
                    }
                    (Some(name), _) => writeln!(out, "{}", display_endpoint(name, modules))?,
                    _ => writeln!(out, "empty")?,
                }
            }
        }
        out.flush()?;
        Ok(())
    }
}

#[derive(Args)]
pub(crate) struct Rearrange {
    #[command(flatten)]
    publication: Publication,
    /// Output tree expression. Defaults to . when no recipe is given.
    #[arg(long, value_name = "EXPR", conflicts_with = "recipe")]
    tree: Option<String>,
    /// Version 1 JSON recipe for the output tree.
    #[arg(long, value_name = "FILE")]
    recipe: Option<PathBuf>,
}

#[derive(Args)]
pub(crate) struct Prune {
    #[command(flatten)]
    publication: Publication,
    /// Display name, address=H or core=H. Repeated selectors retain repeated leaves.
    #[arg(required = true, num_args = 1.., value_name = "SELECTOR")]
    selectors: Vec<wire::Selector>,
}

#[derive(Args)]
struct Publication {
    /// Publication whose final accumulator supplies the original subtrees.
    input: PathBuf,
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
        self.publication.check_inputs(self.recipe.as_ref())
    }

    pub(crate) fn run(self, json: bool) -> Result<()> {
        let source = match &self.recipe {
            Some(recipe) => Source::Recipe(recipe),
            None => Source::Tree(self.tree.as_deref().unwrap_or(".")),
        };
        self.publication.run(source, json)
    }
}

impl Prune {
    pub(crate) fn check_inputs(&self) -> Result<()> {
        self.publication.check_inputs(None)
    }

    pub(crate) fn run(self, json: bool) -> Result<()> {
        self.publication.run(Source::Prune(&self.selectors), json)
    }
}

impl Publication {
    fn check_inputs(&self, recipe: Option<&PathBuf>) -> Result<()> {
        let paths = std::iter::once(&self.input).chain(recipe).chain(&self.base);
        super::inputs(paths.clone())?;
        if let Some(output) = &self.output {
            wire::distinct_output(output, paths.map(PathBuf::as_path))?;
            if let Some(work) = &self.work_dir {
                eyre::ensure!(
                    !std::path::absolute(work)?.starts_with(std::path::absolute(output)?),
                    "--work-dir cannot be the output file or a directory inside it"
                );
            }
        }
        Ok(())
    }

    fn run(self, source: Source<'_>, json: bool) -> Result<()> {
        if !self.dry_run {
            let private = matches!(source, Source::Prune(_));
            let output = self.output.as_deref().unwrap();
            super::check_output(output).wrap_err(vlean_cli::StartupError)?;
            let work = self.work_dir.unwrap_or_else(|| {
                let mut path = output.as_os_str().to_owned();
                path.push(".work");
                path.into()
            });
            let (publication, report) =
                vlean_plan::rearrange::prove(&self.input, &self.base, source, &work, output)?;
            let message = if json {
                #[derive(Serialize)]
                struct Written<'a> {
                    file: &'a std::path::Path,
                    before: wire::Hex,
                    after: wire::Hex,
                    removed: usize,
                    duplicated: usize,
                }
                serde_json::to_string(&Written {
                    file: output,
                    before: publication.before,
                    after: publication.after,
                    removed: report.removed,
                    duplicated: report.duplicated,
                })?
            } else {
                output.display().to_string()
            };
            if private {
                publication.save_private(output)?;
            } else {
                publication.save(output)?;
            }
            println!("{message}");
            if !json {
                eprintln!(
                    "Declaration occurrences removed {}, duplicated {}",
                    report.removed, report.duplicated
                );
            }
            return Ok(());
        }
        let (_, plan) = Layout::plan(&self.input, &self.base, self.output.as_deref(), source)?;
        let report = &plan.report;
        if json {
            println!("{}", serde_json::to_string(report)?);
        } else {
            println!("Initial root           {}", report.before);
            println!("Input root             {}", report.input.root);
            println!("Output root            {}", report.output.root);
            println!("Selected subtrees      {}", report.selected_subtrees);
            for leaf in &report.selected {
                println!("  {}  address={}", display_name(&leaf.name), leaf.address);
            }
            println!(
                "Tree height            {} → {}",
                report.input.height, report.output.height
            );
            println!(
                "Declarations           {} → {}",
                report.input.declarations, report.output.declarations
            );
            println!("Removed occurrences    {}", report.removed);
            println!("Duplicate occurrences  {}", report.duplicated);
            println!("Rearrange items        {}", report.rearrange_items);
            println!("Path table rows        {}", report.path_rows);
            println!("Max opening depth      {}", report.opening_depth);
            println!("Checked item and path limits. Full circuit fit is checked when proving.");
            if report.output.height > MAX_OPENING_DEPTH {
                println!("Some output paths exceed the {MAX_OPENING_DEPTH}-level limit for later imports.");
            }
            if !report.publishable {
                println!("A vlean publication requires at least one declaration.");
            }
        }
        Ok(())
    }
}
