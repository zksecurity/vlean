//! Plans for the GPU prover. A plan covers a whole export from an empty or authenticated base: contiguous
//! batches of registry units, each with a kernel certificate and its boundary openings,
//! and the tree of link and join proofs above them.
//!
//! Nothing here is trusted. A wrong plan gives proofs that do not verify, and [`publish()`]
//! accepts the final proof only through `vlean-verify`.
mod assemble;
mod files;
mod input;
mod planner;
mod publish;
mod shape;
mod source;
mod tree;

pub use input::{resolve_export, StreamArgs};
pub use planner::{plan, plan_stream, plan_stream_interruptible, AcceptedBatch, Certificates};
pub use publish::{publish, publish_during_proving, publish_during_recursion, publish_recording};
pub use shape::Budget;
pub use vlean_verify::{Step, Words};

use eyre::{ensure, Result, WrapErr};
use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
use p3_field::PrimeField32;
use serde::{Deserialize, Serialize};
use std::{
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use vlean_circuit::SC;
use vlean_gpu_witness::{Boundary, Level, Opening};
use vlean_hash as h;

/// Kernel terms are walked recursively.
pub const STACK: usize = 256 << 20;
const VERSION: u32 = 1;

pub fn digest(words: Words) -> Result<h::Digest> {
    ensure!(
        words.iter().all(|&word| word < h::F::ORDER_U32),
        "noncanonical digest"
    );
    Ok(h::from_u32s(words))
}

/// The padded size of the kernel traces.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Shape {
    pub padded_cells: u64,
    pub gkr_leaves: u64,
    /// The interaction count of each AIR times its height, raised to the skip domain.
    pub interaction_slots: u64,
}

impl Shape {
    /// The shape of traces given as (AIR index, height, main width), Poseidon2 included.
    pub fn from_dimensions(
        vk: &MultiStarkVerifyingKey<SC>,
        dims: impl IntoIterator<Item = (usize, usize, usize)>,
    ) -> Self {
        let min_height = 1u64 << vk.inner.params.l_skip;
        let (mut padded_cells, mut interaction_slots) = (0, 0);
        for (air, height, width) in dims {
            let interactions = vk.inner.per_air[air]
                .symbolic_constraints
                .interactions
                .len() as u64;
            padded_cells += (height * width) as u64;
            interaction_slots += interactions * (height as u64).max(min_height);
        }
        Self {
            padded_cells,
            // The prover reserves a leaf beyond the last interaction.
            gkr_leaves: (interaction_slots + 1).next_power_of_two().max(min_height),
            interaction_slots,
        }
    }
}

/// One kernel proof and its link.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Batch {
    /// Name of the kernel proof. SHA-256 of the certificate file, or a digest of the
    /// partition and unit range when the worker uses direct lowering.
    pub key: String,
    /// Consecutive registry units.
    pub units: Range<usize>,
    pub rows: u64,
    /// The generated traces must have exactly this shape.
    pub shape: Shape,
    /// Public values of the kernel proof at `IMPORTS_AIR` and `EXPORTS_AIR`.
    pub import_root: Words,
    pub export_root: Words,
    /// Public values of the link proof.
    pub before: Words,
    pub after: Words,
    /// SHA-256 of the boundary file.
    boundary: String,
}

#[derive(Serialize, Deserialize)]
struct StoredBoundary {
    before: Words,
    anchor: Words,
    anchor_path: Vec<Step>,
    append: bool,
    imports: Vec<(Words, Vec<Step>)>,
    export_payloads: Vec<[Words; 3]>,
}

fn levels(path: &[Step]) -> Result<Vec<Level>> {
    path.iter()
        .map(|step| {
            Ok(Level {
                sibling: digest(step.sibling)?,
                current_on_right: step.current_on_right,
            })
        })
        .collect()
}

impl Batch {
    /// Read the certificate and check its checksum.
    pub fn certificate(&self, dir: &Path) -> Result<vlean_cert::Certificate> {
        files::load_certificate(dir, &self.key)
    }

    /// Read the boundary, check its checksum and lend it to `f` as a link witness.
    pub fn with_boundary<T>(
        &self,
        dir: &Path,
        f: impl FnOnce(&Boundary<'_>) -> Result<T>,
    ) -> Result<T> {
        let stored: StoredBoundary = files::load_boundary(dir, &self.boundary)?;
        ensure!(
            stored.before == self.before,
            "boundary differs from the plan"
        );
        let imports = stored
            .imports
            .iter()
            .map(|(core, path)| {
                Ok(Opening {
                    core: digest(*core)?,
                    path: levels(path)?,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let export_payloads = stored
            .export_payloads
            .iter()
            .map(|&[address, info, axioms]| Ok([digest(address)?, digest(info)?, digest(axioms)?]))
            .collect::<Result<Vec<_>>>()?;
        f(&Boundary {
            before: digest(stored.before)?,
            anchor: digest(stored.anchor)?,
            anchor_path: &levels(&stored.anchor_path)?,
            append: stored.append,
            imports: &imports,
            export_payloads: &export_payloads,
        })
    }
}

/// A link (layer 0) or a join. Layer 1 uses the first join key and layer 2 the recursive one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Node {
    pub layer: u8,
    /// The batch of a link.
    pub batch: Option<usize>,
    /// Earlier nodes, all of one layer. A single child is lifted.
    pub children: Vec<usize>,
    pub before: Words,
    pub after: Words,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Plan {
    version: u32,
    export_sha256: String,
    registry_sha256: String,
    /// Pre-hash of the kernel verifying key that the shapes were measured with.
    pub kernel_key: Words,
    pub budget: Budget,
    /// An extension must start at this root. Omission retains the original empty-base format.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    initial: Option<Words>,
    /// In export order, starting from the initial root.
    pub batches: Vec<Batch>,
    /// The links in batch order, then the joins with children first. The last is the final proof.
    pub nodes: Vec<Node>,
    /// SHA-256 of the published entries.
    layout: String,
}

impl Plan {
    /// Read a finished plan and check its structure. Certificates and boundaries are checked
    /// when they are read.
    pub fn load(dir: &Path) -> Result<Self> {
        let path = dir.join("plan.sha256");
        let checksum = fs::read_to_string(&path)
            .wrap_err_with(|| format!("no finished plan in {}", dir.display()))?;
        let plan: Self = files::load_json(&dir.join("plan.json"), checksum.trim_end())?;
        plan.validate()?;
        Ok(plan)
    }

    fn validate(&self) -> Result<()> {
        ensure!(
            self.version == VERSION,
            "plan version {} is not {VERSION}",
            self.version
        );
        ensure!(!self.batches.is_empty(), "plan has no batches");
        let _ = digest(self.kernel_key)?;
        files::check_name(&self.layout)?;
        let mut unit = 0;
        let mut root = self.initial.unwrap_or_else(|| h::to_u32s(&h::empty()));
        let _ = digest(root)?;
        for (i, batch) in self.batches.iter().enumerate() {
            files::check_name(&batch.key)?;
            files::check_name(&batch.boundary)?;
            for words in [batch.import_root, batch.export_root, batch.after] {
                let _ = digest(words)?;
            }
            ensure!(
                batch.units.start == unit && !batch.units.is_empty() && batch.before == root,
                "batch {i} does not continue the plan"
            );
            unit = batch.units.end;
            root = batch.after;
        }
        ensure!(
            self.nodes == tree::proof_tree(&self.roots()),
            "invalid proof tree"
        );
        Ok(())
    }

    fn roots(&self) -> Vec<(Words, Words)> {
        self.batches.iter().map(|b| (b.before, b.after)).collect()
    }

    pub fn kernel_proof(dir: &Path, batch: &Batch) -> PathBuf {
        dir.join("kernel").join(format!("{}.proof", batch.key))
    }

    /// A link can be cached as soon as its batch has been proved.
    pub fn link_proof(dir: &Path, batch: usize) -> PathBuf {
        dir.join("links").join(format!("{batch}.proof"))
    }

    /// The proof file of a link or a join.
    pub fn node_proof(&self, dir: &Path, node: usize) -> PathBuf {
        match self.nodes[node].batch {
            Some(batch) => Self::link_proof(dir, batch),
            None => dir.join("joins").join(format!("{node}.proof")),
        }
    }
}

/// Entries by batch, in the order of the leaves.
type Layout = Vec<Vec<Entry>>;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    name: String,
    address: Words,
    info: Words,
    /// Addresses in increasing order.
    axioms: Vec<Words>,
}

impl Entry {
    fn core(&self) -> Result<h::Digest> {
        let axioms = self
            .axioms
            .iter()
            .copied()
            .map(digest)
            .collect::<Result<Vec<_>>>()?;
        Ok(h::core(
            &digest(self.address)?,
            &digest(self.info)?,
            &h::axiom_set(&axioms)?,
        ))
    }
}
