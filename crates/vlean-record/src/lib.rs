//! Untrusted recording of whole admission units. The resulting certificates
//! still require replay and a check of their public boundary.
use eyre::{ensure, Result};
use std::{
    collections::HashSet,
    io::Read,
    sync::{atomic::AtomicUsize, Arc},
};
pub mod assemble;
pub mod registry;
pub use registry::Registry;
use sha2::Digest;
use vlean_cert::Certificate;
pub use vlean_dag as dag;
use vlean_import::Import;
use vlean_trace::{
    certificate::{self, BatchEmissionFailure, Boundary, DerivationCache},
    env::{self, ConstInfo, Declaration, Env},
    inductive,
    tc::{Options, TypeChecker},
};

pub fn members(d: &Declaration) -> Vec<&ConstInfo> {
    match d {
        Declaration::Simple(c) => vec![c],
        Declaration::Inductive { types, ctors, recs } => {
            types.iter().chain(ctors).chain(recs).collect()
        }
    }
}

pub fn check_native(
    env: &mut Env,
    d: &Declaration,
    unfold_theorems: bool,
) -> vlean_trace::tc::R<()> {
    let cp = env.store.checkpoint();
    let opts = Options { unfold_theorems };
    let result = match d {
        Declaration::Simple(c) => TypeChecker::new(env, opts).check_simple(c),
        Declaration::Inductive { types, ctors, recs } => {
            inductive::add_inductive(env, opts, types.clone(), ctors.clone(), recs.clone())
                .map(|_| ())
        }
    };
    if matches!(d, Declaration::Inductive { .. }) {
        for c in members(d) {
            env.consts.remove(&c.name);
        }
    }
    env.store.rollback(cp);
    result
}

/// Planner metadata.
pub struct Metadata {
    pub import: Import,
    pub cores: Vec<[u32; 8]>,
}

pub struct Recorder {
    input_sha256: [u8; 32],
    env: Env,
    next: usize,
    decls: Arc<[Declaration]>,
    boundary: Boundary,
    reuse: DerivationCache,
}

impl Recorder {
    pub fn load(reader: impl Read) -> Result<(Self, Metadata)> {
        let mut input = sha2::Sha256::new();
        let (mut env, mut decls, mut import) =
            env::load_observed(reader, |bytes| input.update(bytes)).map_err(eyre::Report::msg)?;
        let cores = import.cores().iter().map(vlean_hash::to_u32s).collect();
        decls.retain(|d| {
            members(d)
                .iter()
                .all(|c| import.by_name.contains_key(&c.name))
        });
        let boundary = Boundary::from_export(&env, &decls, &mut import)?;
        env.store.separate_input_index();
        ensure!(
            env.consts.is_empty(),
            "expected export with empty initial environment"
        );
        Ok((
            Self {
                input_sha256: input.finalize().into(),
                env,
                next: 0,
                decls: decls.into(),
                boundary,
                reuse: DerivationCache::default(),
            },
            Metadata { import, cores },
        ))
    }

    /// SHA-256 of the exact input bytes read by [`Self::load`].
    pub fn input_sha256(&self) -> [u8; 32] {
        self.input_sha256
    }

    pub fn declarations(&self) -> &[Declaration] {
        &self.decls
    }

    pub fn name(&self, c: &ConstInfo) -> String {
        self.env.name_string(c.name)
    }

    pub fn release_scratch(&mut self) {
        self.reuse = DerivationCache::default();
        self.env.store.release_empty_scratch_indices();
    }

    pub fn native(&mut self, index: usize, unfold: bool) -> Result<()> {
        ensure!(index < self.decls.len(), "unit index outside export");
        self.prefix(index);
        Ok(check_native(&mut self.env, &self.decls[index], unfold)?)
    }

    fn prefix(&mut self, index: usize) {
        if self.next > index {
            for d in &self.decls[index..self.next] {
                for c in members(d) {
                    self.env.consts.remove(&c.name);
                }
            }
        } else {
            for d in &self.decls[self.next..index] {
                for c in members(d) {
                    self.env.add(c.clone());
                }
            }
        }
        self.env.quot_initialized = self.env.quot_package_present();
        self.next = index;
    }

    /// Record the supplied units in order, without a row budget. Use a
    /// large stack for recursive terms. All scratch state is rolled back.
    pub fn emit(&mut self, indices: &[usize]) -> vlean_trace::tc::R<Certificate> {
        self.try_plan(indices, None, None).map_err(|f| f.error)
    }

    /// The planner can probe a prospective proof against its own budget.
    /// Keep diagnostic information so it can attribute and split a failed probe.
    pub fn try_plan(
        &mut self,
        indices: &[usize],
        max_rows: Option<usize>,
        progress: Option<&AtomicUsize>,
    ) -> Result<Certificate, BatchEmissionFailure> {
        let invalid = |msg: &str| BatchEmissionFailure {
            error: vlean_trace::tc::KernelError::operational(msg.into()),
            row_limit_hit: false,
            unit_usage: None,
        };
        let last = *indices
            .iter()
            .max()
            .ok_or_else(|| invalid("empty admission batch"))?;
        if last >= self.decls.len() {
            return Err(invalid("unit index outside export"));
        }
        if indices.iter().collect::<HashSet<_>>().len() != indices.len() {
            return Err(invalid("duplicate unit index"));
        }
        // Install the external interfaces once. Withhold every selected unit,
        // including those earlier in export order, until its admission succeeds.
        self.prefix(last + 1);
        let units: Vec<_> = indices.iter().map(|&i| &self.decls[i]).collect();
        for d in &units {
            for c in members(d) {
                self.env.consts.remove(&c.name);
            }
        }
        self.env.quot_initialized = self.env.quot_package_present();
        let result = certificate::emit_batch_cached(
            &mut self.env,
            &mut self.boundary,
            units.iter().copied(),
            max_rows,
            progress,
            &mut self.reuse,
        );
        for d in units {
            for c in members(d) {
                self.env.add(c.clone());
            }
        }
        result
    }
}

mod memory;
pub use memory::memory_headroom_mib;

mod workers;
pub use workers::{Job, Recorded};
