//! The import and export commitments of a batch and the declarations that they open to.
use crate::Words;
use eyre::{ensure, OptionExt, Result};
use vlean_circuit::{EXPORTS_AIR, IMPORTS_AIR};
use vlean_gpu_witness::kernel::witness::compact::KernelInputs;
use vlean_hash as h;
use vlean_refcheck::{CheckedBatch, Core};

/// Address, info and axiom set of a declaration.
type Opening = [Words; 3];

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Commitments {
    pub imports: Vec<Opening>,
    pub exports: Vec<Opening>,
    /// Public values of the kernel proof.
    pub import_root: Words,
    pub export_root: Words,
}

pub(super) fn core([address, info, axioms]: Opening) -> Result<h::Digest> {
    Ok(h::core(
        &crate::digest(address)?,
        &crate::digest(info)?,
        &crate::digest(axioms)?,
    ))
}

impl From<CheckedBatch> for Commitments {
    fn from(checked: CheckedBatch) -> Self {
        let openings = |cores: Vec<Core>| {
            cores
                .into_iter()
                .map(|core| [core.address, core.info, core.axioms])
                .collect()
        };
        Self {
            imports: openings(checked.imports),
            exports: openings(checked.exports),
            import_root: checked.import_chain,
            export_root: checked.export_root,
        }
    }
}

impl Commitments {
    /// The public values that a kernel proof of `witness` has. The openings are folded again and
    /// must give the same roots. This does not show that the certificate is valid.
    pub fn of_witness(witness: &KernelInputs) -> Result<Self> {
        let declarations = witness
            .declarations
            .as_ref()
            .ok_or_eyre("the batch imports or exports a judgment")?;
        let cores = |openings: &[[h::Digest; 3]]| -> Vec<_> {
            openings.iter().map(|[a, i, x]| h::core(a, i, x)).collect()
        };
        let import_root = h::import_fold(&cores(&declarations.imports))?;
        let export_root = h::export_tree(&cores(&declarations.exports));
        for (air, root) in [(IMPORTS_AIR, import_root), (EXPORTS_AIR, export_root)] {
            let table = witness.tables.iter().find(|table| table.air == air);
            ensure!(
                table.is_some_and(|table| table.public_values == root),
                "the declarations do not open the commitment of kernel AIR {air}"
            );
        }
        let words = |openings: &[[h::Digest; 3]]| {
            openings
                .iter()
                .map(|opening| opening.each_ref().map(h::to_u32s))
                .collect()
        };
        Ok(Self {
            imports: words(&declarations.imports),
            exports: words(&declarations.exports),
            import_root: h::to_u32s(&import_root),
            export_root: h::to_u32s(&export_root),
        })
    }
}
