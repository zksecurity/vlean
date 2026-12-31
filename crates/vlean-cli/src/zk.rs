//! Commands for publishing and checking closed Join certificates.
use clap::{Args, Subcommand};
use eyre::{ensure, OptionExt, Result, WrapErr};
use serde_json::json;
use std::{
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};
use vlean_cli::StartupError;
use vlean_verify::wire::{self, Document, Hex};
use vlean_zk_wrapper::{vzk, CIRCUIT_ID};

#[derive(Args)]
pub(crate) struct Wrap {
    /// Publication or claim with an empty initial root.
    input: PathBuf,
    /// Atomically create this certificate. The destination must be new.
    #[arg(short, long, value_name = "FILE.vzk")]
    output: PathBuf,
    #[command(flatten)]
    keys: Keys,
}

#[derive(Subcommand)]
pub(crate) enum Zk {
    /// Generate reusable keys for the pinned circuit in a new directory.
    Setup(Keys),
    /// Check a root certificate against an independently supplied output root.
    ///
    /// Checks no opening, declaration count, theorem identity or axiom policy.
    Verify {
        /// Certificate produced by vlean wrap.
        certificate: PathBuf,
        /// Expected output root as 64 lowercase hex digits.
        #[arg(long, value_name = "H")]
        root: Hex,
        #[command(flatten)]
        keys: Keys,
    },
}

#[derive(Args)]
pub(crate) struct Keys {
    /// Key directory (default: $XDG_CACHE_HOME/vlean/zk/<circuit-id> or ~/.cache/vlean/zk/<circuit-id>).
    #[arg(long, value_name = "DIR")]
    keys: Option<PathBuf>,
}

impl Keys {
    fn directory(&self) -> Result<PathBuf> {
        if let Some(keys) = &self.keys {
            return Ok(keys.clone());
        }
        let cache = env::var_os("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
            .or_else(|| {
                env::var_os("HOME")
                    .map(PathBuf::from)
                    .filter(|p| p.is_absolute())
                    .map(|p| p.join(".cache"))
            })
            .ok_or_eyre("no user cache directory, supply --keys DIR")?;
        Ok(cache.join("vlean/zk").join(CIRCUIT_ID))
    }

    fn check(&self, proving: bool) -> Result<()> {
        let dir = self.directory()?;
        wire::open_input(&dir.join("wrapper.pkv"))
            .wrap_err("missing verification key, run vlean zk setup or supply --keys DIR")?;
        if proving {
            wire::open_input(&dir.join("wrapper.nps")).wrap_err("missing proving scheme")?;
        }
        Ok(())
    }
}

fn parent(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

impl Wrap {
    pub(crate) fn check_inputs(&self, json: bool) -> Result<()> {
        ensure!(
            !json || self.output.to_str().is_some(),
            "--json requires a UTF-8 output path"
        );
        wire::open_input(&self.input)?;
        ensure!(
            !self.output.try_exists()?,
            "output already exists: {:?}",
            self.output
        );
        super::check_output(&self.output)?;
        self.keys.check(true)
    }

    pub(crate) fn run(self, json: bool) -> Result<()> {
        let doc = Document::load(&self.input)
            .map_err(|_| eyre::eyre!("could not read private publication or claim"))?;
        let (root, bytes) = vzk::wrap(&self.keys.directory()?, &doc)?;
        let root = Hex::from(root);
        let mut file =
            tempfile::NamedTempFile::new_in(parent(&self.output)).wrap_err(StartupError)?;
        file.write_all(&bytes)?;
        file.as_file().sync_all()?;
        file.persist_noclobber(&self.output)
            .wrap_err(StartupError)?;
        if json {
            println!(
                "{}",
                json!({"file": self.output, "after": root, "bytes": bytes.len()})
            );
        } else {
            println!("Output root    {root}");
            println!("Proof size     {} bytes", bytes.len());
            println!("Written        {}", self.output.display());
        }
        Ok(())
    }
}

impl Zk {
    pub(crate) fn check_inputs(&self, json: bool) -> Result<()> {
        match self {
            Self::Setup(keys) => {
                let dir = keys.directory()?;
                ensure!(
                    !json || dir.to_str().is_some(),
                    "--json requires a UTF-8 key directory"
                );
                ensure!(!dir.try_exists()?, "key directory already exists: {dir:?}");
                fs::create_dir_all(parent(&dir))?;
            }
            Self::Verify {
                certificate, keys, ..
            } => {
                wire::open_input(certificate)?;
                keys.check(false)?;
            }
        }
        Ok(())
    }

    pub(crate) fn run(self, json: bool) -> Result<()> {
        match self {
            Self::Setup(keys) => {
                let dir = keys.directory()?;
                let temp = tempfile::tempdir_in(parent(&dir)).wrap_err(StartupError)?;
                let stage = temp.path().join("keys");
                vlean_zk_wrapper::setup(&stage)?;
                fs::rename(stage, &dir).wrap_err(StartupError)?;
                if json {
                    println!("{}", json!({"keys": dir, "circuit": CIRCUIT_ID}));
                } else {
                    println!("Keys written to {}", dir.display());
                }
            }
            Self::Verify {
                certificate,
                keys,
                root,
            } => {
                let mut bytes = Vec::new();
                wire::open_input(&certificate)?
                    .take(vzk::MAX_BYTES as u64 + 1)
                    .read_to_end(&mut bytes)?;
                vzk::verify(&keys.directory()?, root.digest(), &bytes)?;
                if json {
                    println!("{}", json!({"result":"accepted", "after": root}));
                } else {
                    println!("Output root    {root}");
                    println!("Result: accepted");
                }
            }
        }
        Ok(())
    }
}
